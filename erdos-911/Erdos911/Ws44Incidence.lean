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
public import Erdos911.Defs
public import Erdos911.Ws44GraphBase
public import Erdos911.Ws44ProbBase

/-!
# WS44 Section 8: Incidence Targets of Exact Right Degree (Theorem 8.1)

Formalizes Section 8 (Theorem 8.1) of Howe, Huffman, Kohlmeyer, and Kruer,
*Size Ramsey Numbers at High Average Degree*: for bipartite graphs `G` with exact
right degree `d`, left minimum degree at least `d (log d)^τ`, maximum degree at
most `d^A`, and small-set sparsity `e_G(U) ≤ B log d |U|` for `|U| ≤ d`, we have
`R̂(G) > M d e(G)` for all sufficiently large `d`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open SimpleGraph Finset Erdos911

namespace Erdos911Ws44

/- ### Section 1: Analytic and Elementary Combinatorial Helpers -/

private lemma choose_le_exp_log_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ Real.exp ((r : ℝ) * Real.log ((n : ℝ) / (r : ℝ)) + (r : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc (n.choose r : ℝ)
      ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := choose_le_exp_pow n r hr
    _ = Real.exp ((r : ℝ) * Real.log ((n : ℝ) / (r : ℝ)) + (r : ℝ)) := by
        rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, Real.exp_add, mul_comm]
        congr 1
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hnpos hrpos), mul_comm]

/-- Two-pool binomial bound used in Strip 1 (orientation-bad copies). -/
private lemma two_pool_choose_le_exp {D a k f g : ℕ}
    (hD : 0 < D) (ha : 0 < a) (hk : 0 < k) (hf : 0 < f) (hg : 0 < g) (hgf : g ≤ f) :
    ((D * a).choose g : ℝ) * ((D * k).choose (f - g) : ℝ) ≤
      Real.exp ((f : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        (g : ℝ) * Real.log ((k : ℝ) / (a : ℝ))) := by
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hf_r : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hg_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hDa : 0 < D * a := Nat.mul_pos hD ha
  have hDk : 0 < D * k := Nat.mul_pos hD hk
  have h1 := choose_le_exp_log_pos hDa hg
  by_cases hgf_eq : g = f
  · subst hgf_eq
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hlog : Real.log (((D * g : ℕ) : ℝ) / (g : ℝ)) = Real.log (D : ℝ) := by
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ hg_r.ne']
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_div (mul_pos hD_r ha_r).ne' hg_r.ne',
      Real.log_div (mul_pos hD_r hk_r).ne' hg_r.ne',
      Real.log_mul hD_r.ne' ha_r.ne',
      Real.log_mul hD_r.ne' hk_r.ne',
      Real.log_div hk_r.ne' ha_r.ne']
    linarith
  · have hfg : 0 < f - g := by omega
    have hfg_r : (0 : ℝ) < ((f - g : ℕ) : ℝ) := Nat.cast_pos.mpr hfg
    have hsum_r : (g : ℝ) + ((f - g : ℕ) : ℝ) = (f : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hgf)
    have h2 := choose_le_exp_log_pos hDk hfg
    calc ((D * a).choose g : ℝ) * ((D * k).choose (f - g) : ℝ)
        ≤ Real.exp ((g : ℝ) * Real.log (((D * a : ℕ) : ℝ) / (g : ℝ)) + (g : ℝ)) *
            Real.exp (((f - g : ℕ) : ℝ) * Real.log (((D * k : ℕ) : ℝ) / ((f - g : ℕ) : ℝ)) +
              ((f - g : ℕ) : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((g : ℝ) * Real.log (((D * a : ℕ) : ℝ) / (g : ℝ)) + (g : ℝ)) +
            (((f - g : ℕ) : ℝ) * Real.log (((D * k : ℕ) : ℝ) / ((f - g : ℕ) : ℝ)) +
              ((f - g : ℕ) : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((f : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            (g : ℝ) * Real.log ((k : ℝ) / (a : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have he1 : (g : ℝ) * Real.log ((f : ℝ) / (g : ℝ)) ≤ (f : ℝ) - (g : ℝ) := by
            have h := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hf_r hg_r)) hg_r.le
            have heq : (g : ℝ) * ((f : ℝ) / (g : ℝ) - 1) = (f : ℝ) - (g : ℝ) := by
              field_simp [hg_r.ne']
            linarith
          have he2 : ((f - g : ℕ) : ℝ) * Real.log ((f : ℝ) / ((f - g : ℕ) : ℝ)) ≤
              (f : ℝ) - ((f - g : ℕ) : ℝ) := by
            have h := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hf_r hfg_r)) hfg_r.le
            have heq : ((f - g : ℕ) : ℝ) * ((f : ℝ) / ((f - g : ℕ) : ℝ) - 1) =
                (f : ℝ) - ((f - g : ℕ) : ℝ) := by
              field_simp [hfg_r.ne']
            linarith
          have hlog1 : Real.log (((D * a : ℕ) : ℝ) / (g : ℝ)) =
              Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) - Real.log ((k : ℝ) / (a : ℝ)) +
                Real.log ((f : ℝ) / (g : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_mul,
              Real.log_div (mul_pos hD_r ha_r).ne' hg_r.ne',
              Real.log_div (mul_pos hD_r hk_r).ne' hf_r.ne',
              Real.log_mul hD_r.ne' ha_r.ne',
              Real.log_mul hD_r.ne' hk_r.ne',
              Real.log_div hk_r.ne' ha_r.ne',
              Real.log_div hf_r.ne' hg_r.ne']
            ring
          have hlog2 : Real.log (((D * k : ℕ) : ℝ) / ((f - g : ℕ) : ℝ)) =
              Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) +
                Real.log ((f : ℝ) / ((f - g : ℕ) : ℝ)) := by
            rw [Nat.cast_mul,
              Real.log_div (mul_pos hD_r hk_r).ne' hfg_r.ne',
              Real.log_div (mul_pos hD_r hk_r).ne' hf_r.ne',
              Real.log_div hf_r.ne' hfg_r.ne']
            ring
          rw [hlog1, hlog2]
          have hlin : (g : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) +
              ((f - g : ℕ) : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) =
              (f : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (f : ℝ)) := by
            rw [← add_mul, hsum_r]
          linarith

/-- Pair-and-single binomial bound used in Strip 2 (repeat-bad copies). -/
private lemma pair_pool_choose_le_exp {M L2 f j : ℕ}
    (hM : 0 < M) (hL2 : 0 < L2) (hf : 0 < f) (hj : 0 < j) (h2j : 2 * j < f) :
    ((M * L2).choose j : ℝ) * (M.choose (f - 2 * j) : ℝ) ≤
      Real.exp ((f : ℝ) * Real.log ((M : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        (j : ℝ) * Real.log ((M : ℝ) / ((f : ℝ) * (L2 : ℝ)))) := by
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hL2_r : (0 : ℝ) < (L2 : ℝ) := Nat.cast_pos.mpr hL2
  have hf_r : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hj_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hrem : 0 < f - 2 * j := by omega
  have hrem_r : (0 : ℝ) < ((f - 2 * j : ℕ) : ℝ) := Nat.cast_pos.mpr hrem
  have hsum_r : 2 * (j : ℝ) + ((f - 2 * j : ℕ) : ℝ) = (f : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le (le_of_lt h2j))
  have h1 := choose_le_exp_log_pos (Nat.mul_pos hM hL2) hj
  have h2 := choose_le_exp_log_pos hM hrem
  calc ((M * L2).choose j : ℝ) * (M.choose (f - 2 * j) : ℝ)
      ≤ Real.exp ((j : ℝ) * Real.log (((M * L2 : ℕ) : ℝ) / (j : ℝ)) + (j : ℝ)) *
          Real.exp (((f - 2 * j : ℕ) : ℝ) * Real.log ((M : ℝ) / ((f - 2 * j : ℕ) : ℝ)) +
            ((f - 2 * j : ℕ) : ℝ)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (((j : ℝ) * Real.log (((M * L2 : ℕ) : ℝ) / (j : ℝ)) + (j : ℝ)) +
          (((f - 2 * j : ℕ) : ℝ) * Real.log ((M : ℝ) / ((f - 2 * j : ℕ) : ℝ)) +
            ((f - 2 * j : ℕ) : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((f : ℝ) * Real.log ((M : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          (j : ℝ) * Real.log ((M : ℝ) / ((f : ℝ) * (L2 : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        have he1 : (j : ℝ) * Real.log ((f : ℝ) / (j : ℝ)) ≤ (f : ℝ) - (j : ℝ) := by
          have h := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hf_r hj_r)) hj_r.le
          have heq : (j : ℝ) * ((f : ℝ) / (j : ℝ) - 1) = (f : ℝ) - (j : ℝ) := by
            field_simp [hj_r.ne']
          linarith
        have he2 : ((f - 2 * j : ℕ) : ℝ) * Real.log ((f : ℝ) / ((f - 2 * j : ℕ) : ℝ)) ≤
            2 * (j : ℝ) := by
          have h := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hf_r hrem_r)) hrem_r.le
          have heq : ((f - 2 * j : ℕ) : ℝ) * ((f : ℝ) / ((f - 2 * j : ℕ) : ℝ) - 1) =
              (f : ℝ) - ((f - 2 * j : ℕ) : ℝ) := by
            field_simp [hrem_r.ne']
          linarith
        have hlog1 : Real.log (((M * L2 : ℕ) : ℝ) / (j : ℝ)) =
            2 * Real.log ((M : ℝ) / (f : ℝ)) - Real.log ((M : ℝ) / ((f : ℝ) * (L2 : ℝ))) +
              Real.log ((f : ℝ) / (j : ℝ)) := by
          rw [Nat.cast_mul,
            Real.log_div (mul_pos hM_r hL2_r).ne' hj_r.ne',
            Real.log_mul hM_r.ne' hL2_r.ne',
            Real.log_div hM_r.ne' hf_r.ne',
            Real.log_div hM_r.ne' (mul_pos hf_r hL2_r).ne',
            Real.log_mul hf_r.ne' hL2_r.ne',
            Real.log_div hf_r.ne' hj_r.ne']
          ring
        have hlog2 : Real.log ((M : ℝ) / ((f - 2 * j : ℕ) : ℝ)) =
            Real.log ((M : ℝ) / (f : ℝ)) + Real.log ((f : ℝ) / ((f - 2 * j : ℕ) : ℝ)) := by
          rw [Real.log_div hM_r.ne' hrem_r.ne',
            Real.log_div hM_r.ne' hf_r.ne',
            Real.log_div hf_r.ne' hrem_r.ne']
          ring
        rw [hlog1, hlog2]
        have hlin : 2 * (j : ℝ) * Real.log ((M : ℝ) / (f : ℝ)) +
            ((f - 2 * j : ℕ) : ℝ) * Real.log ((M : ℝ) / (f : ℝ)) =
            (f : ℝ) * Real.log ((M : ℝ) / (f : ℝ)) := by
          rw [← add_mul, hsum_r]
        linarith

/-- Elementary bound `log b ≤ (b / d) * log d` for `3 ≤ d ≤ b`. -/
private lemma log_le_ratio_mul_log {d b : ℝ} (hd : Real.exp 1 ≤ d) (hdb : d ≤ b) :
    Real.log b ≤ (b / d) * Real.log d := by
  have hd_pos : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd
  have hb_pos : 0 < b := lt_of_lt_of_le hd_pos hdb
  have hld : 1 ≤ Real.log d := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hd
  have h1 : Real.log (b / d) ≤ b / d - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hd_pos)
  have h2 : Real.log b = Real.log d + Real.log (b / d) := by
    rw [Real.log_div hb_pos.ne' hd_pos.ne']; ring
  have h3 : 1 ≤ b / d := (one_le_div hd_pos).mpr hdb
  nlinarith

/-- Elementary lower bound `min (1/2) (x/2) ≤ 1 - exp (-x)` for `x ≥ 0`. -/
private lemma min_half_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    min ((1 : ℝ) / 2) (x / 2) ≤ 1 - Real.exp (-x) := by
  by_cases hx1 : x ≤ 1
  · have h1 : 0 ≤ 1 - x := by linarith
    have hsum : (1 - x) + x = 1 := by ring
    have hconv : Real.exp (-x) ≤ (1 - x) * Real.exp 0 + x * Real.exp (-1) := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) h1 hx hsum
      simpa [smul_eq_mul, mul_zero, zero_add] using h
    have hexp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
      linarith
    rw [Real.exp_zero, mul_one] at hconv
    have hle : x / 2 ≤ 1 - Real.exp (-x) := by nlinarith
    exact (min_le_right _ _).trans hle
  · push Not at hx1
    have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
      linarith
    exact (min_le_left _ _).trans (by linarith)

/- ### Section 2: Greedy Rectangle Extraction and Host Graph Pruning -/

/-- A bipartite rectangle block extracted from a cross graph `J_×`. -/
private structure RectBlock (N : ℕ) where
  A : Finset (Fin N)
  B : Finset (Fin N)
  edges : Finset (Sym2 (Fin N))

/-- Cross edges of `G` between vertex sets `A` and `B`. -/
private def crossEdges {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A B : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))

private lemma card_crossEdges_eq_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hd : Disjoint A B) :
    (crossEdges G A B).card = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  classical
  have hbij : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card = (crossEdges G A B).card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
      rcases Finset.mem_product.mp hpAB with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, ha, p.2, hb, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨ha₂, hb₂⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact Finset.disjoint_left.mp hd ha₁ (h1 ▸ hb₂)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, a, ha, b, hb, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, heG⟩, rfl⟩
  rw [← hbij]
  have hprod : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product_right]
  rw [hprod]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

/-- Delete a set of edges `E` from a simple graph `G`. -/
private def deleteEdges {N : ℕ} (G : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ s(x, y) ∉ E
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private instance instDecidableRelDeleteEdges {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (E : Finset (Sym2 (Fin N))) :
    DecidableRel (deleteEdges G E).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ s(x, y) ∉ E))

private lemma deleteEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    deleteEdges G E ≤ G := fun _ _ h => h.1

private lemma deleteEdges_edgeFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (E : Finset (Sym2 (Fin N))) :
    (deleteEdges G E).edgeFinset = G.edgeFinset \ E := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    rfl

/-- Greedy extraction of dense `(ℓ, ℓ)` rectangles from a bipartite graph on `(High, Low)`. -/
private lemma greedy_extract_blocks {N : ℕ} (High Low : Finset (Fin N))
    (hdisj : Disjoint High Low) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ m (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      ∃ (blocks : List (RectBlock N)) (Grem : SimpleGraph (Fin N)) (_ : DecidableRel Grem.Adj),
        Grem ≤ G ∧
        (∀ b ∈ blocks, b.A ⊆ High ∧ b.B ⊆ Low ∧ b.A.card = ℓ ∧ b.B.card = ℓ ∧
          b.edges ⊆ G.edgeFinset ∧
          (∀ e ∈ b.edges, ∃ a ∈ b.A, ∃ c ∈ b.B, e = s(a, c)) ∧
          ρ * (ℓ : ℝ) ^ 2 ≤ (b.edges.card : ℝ)) ∧
        (blocks.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) ∧
        (∀ x y, G.Adj x y ↔ Grem.Adj x y ∨ ∃ b ∈ blocks, s(x, y) ∈ b.edges) ∧
        (∀ x y, Grem.Adj x y → ∀ b ∈ blocks, s(x, y) ∉ b.edges) ∧
        (∀ A ⊆ High, A.card = ℓ → ∀ B ⊆ Low, B.card = ℓ →
          ((∑ b ∈ B, (A.filter (fun a => Grem.Adj a b)).card : ℕ) : ℝ) < ρ * (ℓ : ℝ) ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm
    classical
    by_cases hex : ∃ A ⊆ High, A.card = ℓ ∧ ∃ B ⊆ Low, B.card = ℓ ∧
        ρ * (ℓ : ℝ) ^ 2 ≤ ((∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card : ℕ) : ℝ)
    · rcases hex with ⟨A, hAH, hAc, B, hBL, hBc, hdens⟩
      have hdisjAB : Disjoint A B := hdisj.mono hAH hBL
      let E : Finset (Sym2 (Fin N)) := crossEdges G A B
      have hEcard : E.card = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card :=
        card_crossEdges_eq_sum G hdisjAB
      have hEpos : 0 < E.card := by
        have hpos_r : (0 : ℝ) < (E.card : ℝ) := by
          rw [hEcard]
          exact lt_of_lt_of_le (by positivity) hdens
        exact_mod_cast hpos_r
      have hEsub : E ⊆ G.edgeFinset := Finset.filter_subset _ _
      let G' : SimpleGraph (Fin N) := deleteEdges G E
      have hlt : G'.edgeFinset.card < m := by
        rw [← hm, deleteEdges_edgeFinset, Finset.card_sdiff_of_subset hEsub]
        have hle : E.card ≤ G.edgeFinset.card := Finset.card_le_card hEsub
        omega
      rcases ih G'.edgeFinset.card hlt G' rfl with
        ⟨blocks, Grem, hdec, hle', hblks, hpw, hpart, hdisjG, hnodense⟩
      let b₀ : RectBlock N := ⟨A, B, E⟩
      refine ⟨b₀ :: blocks, Grem, hdec, hle'.trans (deleteEdges_le G E), ?_, ?_, ?_, ?_, hnodense⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · refine ⟨hAH, hBL, hAc, hBc, hEsub, ?_, ?_⟩
          · intro e he; exact (Finset.mem_filter.mp he).2
          · rwa [hEcard]
        · rcases hblks b hb' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          refine ⟨h1, h2, h3, h4, h5.trans ?_, h6, h7⟩
          rw [deleteEdges_edgeFinset]
          exact Finset.sdiff_subset
      · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
        intro b hb
        rw [Finset.disjoint_left]
        intro e he₀ heb
        have hmem := (hblks b hb).2.2.2.2.1 heb
        rw [deleteEdges_edgeFinset] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 he₀
      · intro x y
        constructor
        · intro hadj
          by_cases he : s(x, y) ∈ E
          · exact Or.inr ⟨b₀, List.mem_cons_self, he⟩
          · have hG' : G'.Adj x y := ⟨hadj, he⟩
            rcases (hpart x y).mp hG' with hGr | ⟨b, hb, heb⟩
            · exact Or.inl hGr
            · exact Or.inr ⟨b, List.mem_cons_of_mem b₀ hb, heb⟩
        · rintro (hGr | ⟨b, hb, heb⟩)
          · exact deleteEdges_le G E (hle' hGr)
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact SimpleGraph.mem_edgeFinset.mp (hEsub heb)
            · exact deleteEdges_le G E (SimpleGraph.mem_edgeFinset.mp ((hblks b hb').2.2.2.2.1 heb))
      · intro x y hGr b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hle' hGr).2
        · exact hdisjG x y hGr b hb'
    · push Not at hex
      refine ⟨[], G, inferInstance, le_rfl, by simp, List.Pairwise.nil, ?_, ?_, ?_⟩
      · intro x y; simp
      · intro x y _ b hb; simp at hb
      · intro A hAH hAc B hBL hBc
        exact hex A hAH hAc B hBL hBc

/- ### Section 3: Entropy Strip Helpers and Good Component Selection -/

/-- Number of subsets of `U` of cardinality at most `s` is at most `(U.card + 1) ^ s`. -/
private lemma card_subsets_le_card {α : Type*} [DecidableEq α] (U : Finset α) (s : ℕ) :
    (U.powerset.filter (fun S => S.card ≤ s)).card ≤ (U.card + 1) ^ s := by
  classical
  let dec : (Fin s → Option U) → Finset α := fun f =>
    (Finset.univ : Finset (Fin s)).biUnion fun i =>
      match f i with
      | none => ∅
      | some x => {x.1}
  have hsub : U.powerset.filter (fun S => S.card ≤ s) ⊆ Finset.univ.image dec := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
    have hSU : S ⊆ U := Finset.mem_powerset.mp hSp
    let f : Fin s → Option U := fun i =>
      if h : i.1 < S.card then
        some ⟨S.equivFin.symm ⟨i.1, h⟩, hSU (S.equivFin.symm ⟨i.1, h⟩).2⟩
      else none
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    ext x
    simp only [dec, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [f] at hi
      split_ifs at hi with h
      · rw [Finset.mem_singleton] at hi
        rw [hi]
        exact (S.equivFin.symm ⟨i.1, h⟩).2
      · simp at hi
    · intro hxS
      let j : Fin S.card := S.equivFin ⟨x, hxS⟩
      have hj : j.1 < s := lt_of_lt_of_le j.2 hSc
      refine ⟨⟨j.1, hj⟩, ?_⟩
      dsimp only [f]
      rw [dite_eq_left j.2, Finset.mem_singleton]
      have hsym : S.equivFin.symm j = ⟨x, hxS⟩ := S.equivFin.symm_apply_apply ⟨x, hxS⟩
      exact congrArg Subtype.val hsym.symm
  calc (U.powerset.filter (fun S => S.card ≤ s)).card
      ≤ (Finset.univ.image dec).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin s → Option U)).card := Finset.card_image_le
    _ = Fintype.card (Fin s → Option U) := Finset.card_univ
    _ = (U.card + 1) ^ s := by
        simp [Fintype.card_option, Fintype.card_coe]

/-- Any finset `S` contains `S.card / 2` pairwise disjoint 2-element subsets. -/
private lemma exists_disjoint_pairs_of_finset {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ P : Finset (Finset α),
      (∀ p ∈ P, p ⊆ S ∧ p.card = 2) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.card = S.card / 2 := by
  suffices h : ∀ m (T : Finset α), T.card = m →
      ∃ P : Finset (Finset α),
        (∀ p ∈ P, p ⊆ T ∧ p.card = 2) ∧
        (P : Set (Finset α)).PairwiseDisjoint id ∧
        P.card = T.card / 2 from h S.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hT
    by_cases hlt : T.card < 2
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp [Nat.div_eq_of_lt hlt]
    · push Not at hlt
      obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hpos' : 0 < (T.erase x).card := by rw [Finset.card_erase_of_mem hxT]; omega
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp hpos'
      have hxy : y ≠ x := (Finset.mem_erase.mp hyT).1
      have hyT' : y ∈ T := (Finset.mem_erase.mp hyT).2
      let T' := (T.erase x).erase y
      have hT'card : T'.card = T.card - 2 := by
        rw [Finset.card_erase_of_mem hyT, Finset.card_erase_of_mem hxT]; omega
      have hlt' : T'.card < m := by omega
      rcases ih T'.card hlt' T' rfl with ⟨P', hP'sub, hP'disj, hP'card⟩
      let p₀ : Finset α := {x, y}
      have hp₀_card : p₀.card = 2 := Finset.card_pair hxy.symm
      have hp₀_sub : p₀ ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxT
        · rw [Finset.mem_singleton.mp hz']; exact hyT'
      have hp₀_disj : ∀ p ∈ P', Disjoint p₀ p := by
        intro p hp
        rw [Finset.disjoint_left]
        intro z hzp₀ hzp
        have hzT' : z ∈ T' := (hP'sub p hp).1 hzp
        rcases Finset.mem_insert.mp hzp₀ with rfl | hz'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzT').2).1 rfl
        · rw [Finset.mem_singleton.mp hz'] at hzT'
          exact (Finset.mem_erase.mp hzT').1 rfl
      have hp₀_not : p₀ ∉ P' := by
        intro hmem
        have hd := hp₀_disj p₀ hmem
        exact Finset.disjoint_left.mp hd (Finset.mem_insert_self x {y})
          (Finset.mem_insert_self x {y})
      refine ⟨insert p₀ P', ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨hp₀_sub, hp₀_card⟩
        · exact ⟨(hP'sub p hp').1.trans ((Finset.erase_subset _ _).trans
            (Finset.erase_subset _ _)), (hP'sub p hp').2⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hP'disj, fun p hp _ => hp₀_disj p hp⟩
      · rw [Finset.card_insert_of_notMem hp₀_not, hP'card, hT'card]
        omega

/-- Extract `j` pairwise disjoint 2-edge subsets inside individual blocks from a repeat-bad set. -/
private lemma exists_disjoint_block_pairs {N : ℕ} (blocks : List (RectBlock N))
    (hpw : blocks.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges)
    (E : Finset (Sym2 (Fin N))) (j : ℕ)
    (hrep : 3 * j ≤ (E.filter (fun e => ∃ b ∈ blocks, e ∈ b.edges ∧
      2 ≤ (E ∩ b.edges).card)).card) :
    ∃ P : Finset (Finset (Sym2 (Fin N))),
      P.card = j ∧
      (∀ p ∈ P, p.card = 2 ∧ p ⊆ E ∧ ∃ b ∈ blocks, p ⊆ b.edges) ∧
      (P : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id := by
  classical
  have hbuild : ∀ (l : List (RectBlock N)),
      (l.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) →
      ∃ P : Finset (Finset (Sym2 (Fin N))),
        (∀ p ∈ P, p.card = 2 ∧ p ⊆ E ∧ ∃ b ∈ l, p ⊆ b.edges) ∧
        (P : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id ∧
        (E.filter (fun e => ∃ b ∈ l, e ∈ b.edges ∧ 2 ≤ (E ∩ b.edges).card)).card ≤ 3 * P.card := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨∅, by simp, by simp, by simp⟩
    | cons b bs ih =>
      intro hpw'
      rcases List.pairwise_cons.mp hpw' with ⟨hhead, htail⟩
      rcases ih htail with ⟨Pbs, hPbs_prop, hPbs_disj, hPbs_card⟩
      rcases exists_disjoint_pairs_of_finset (E ∩ b.edges) with ⟨Pb, hPb_prop, hPb_disj, hPb_card⟩
      have hdisj_sets : ∀ p₁ ∈ Pb, ∀ p₂ ∈ Pbs, Disjoint p₁ p₂ := by
        intro p₁ hp₁ p₂ hp₂
        rcases (hPbs_prop p₂ hp₂).2.2 with ⟨b₂, hb₂, hp₂b₂⟩
        have hp₁b : p₁ ⊆ b.edges := (hPb_prop p₁ hp₁).1.trans Finset.inter_subset_right
        exact (hhead b₂ hb₂).mono hp₁b hp₂b₂
      have hdisj_fin : Disjoint Pb Pbs := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hd := hdisj_sets p hp1 p hp2
        have hne : p.Nonempty := Finset.card_pos.mp (by rw [(hPb_prop p hp1).2]; omega)
        rcases hne with ⟨e, he⟩
        exact Finset.disjoint_left.mp hd he he
      refine ⟨Pb ∪ Pbs, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact ⟨(hPb_prop p hp1).2, (hPb_prop p hp1).1.trans Finset.inter_subset_left,
            b, List.mem_cons_self, (hPb_prop p hp1).1.trans Finset.inter_subset_right⟩
        · rcases hPbs_prop p hp2 with ⟨h1, h2, b₂, hb₂, h3⟩
          exact ⟨h1, h2, b₂, List.mem_cons_of_mem b hb₂, h3⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        simp only [Finset.mem_coe, Finset.mem_union] at hp₁ hp₂
        rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2
        · exact hPb_disj h1 h2 hne
        · exact hdisj_sets p₁ h1 p₂ h2
        · exact (hdisj_sets p₂ h2 p₁ h1).symm
        · exact hPbs_disj h1 h2 hne
      · rw [Finset.card_union_of_disjoint hdisj_fin]
        have hsub : E.filter (fun e => ∃ c ∈ b :: bs, e ∈ c.edges ∧ 2 ≤ (E ∩ c.edges).card) ⊆
            (if 2 ≤ (E ∩ b.edges).card then E ∩ b.edges else ∅) ∪
            E.filter (fun e => ∃ c ∈ bs, e ∈ c.edges ∧ 2 ≤ (E ∩ c.edges).card) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, c, hc, hec, hc2⟩
          rw [Finset.mem_union]
          rcases List.mem_cons.mp hc with rfl | hc'
          · left; rw [ite_eq_left hc2]; exact Finset.mem_inter.mpr ⟨heE, hec⟩
          · right; exact Finset.mem_filter.mpr ⟨heE, c, hc', hec, hc2⟩
        have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases h2 : 2 ≤ (E ∩ b.edges).card
        · rw [ite_eq_left h2] at hcard_le
          omega
        · rw [ite_eq_right h2, Finset.card_empty] at hcard_le
          omega
  rcases hbuild blocks hpw with ⟨Pall, hprop, hdisj, hcard⟩
  have hjle : j ≤ Pall.card := by omega
  rcases Finset.exists_subset_card_eq hjle with ⟨P, hPsub, hPcard⟩
  exact ⟨P, hPcard, fun p hp => hprop p (hPsub hp), hdisj.subset hPsub⟩

/-- Vertex image of a graph copy `φ`. -/
private def copyVerts {k N : ℕ} {F : SimpleGraph (Fin k)} {J : SimpleGraph (Fin N)}
    (φ : F.Copy J) : Finset (Fin N) :=
  Finset.univ.image φ

/-- Edge image of a graph copy `φ` in `Sym2 (Fin N)`. -/
private def copyEdges {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} (φ : F.Copy J) : Finset (Sym2 (Fin N)) :=
  F.edgeFinset.image (Sym2.map φ)

/-- Host edges of `J` with both endpoints in `W`. -/
private def edgesIn {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (W : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ W)

private lemma copyVerts_card {k N : ℕ} {F : SimpleGraph (Fin k)} {J : SimpleGraph (Fin N)}
    (φ : F.Copy J) : (copyVerts φ).card = k := by
  have hinj : Function.Injective (⇑φ : Fin k → Fin N) := fun _ _ h => φ.injective h
  rw [copyVerts, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

private lemma copyEdges_card {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} (φ : F.Copy J) :
    (copyEdges φ).card = F.edgeSet.ncard := by
  have hinj : Function.Injective (⇑φ : Fin k → Fin N) := fun _ _ h => φ.injective h
  rw [copyEdges,
    Finset.card_image_of_injective _ (Sym2.map.injective hinj),
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma copyEdges_subset_edgesIn {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} [DecidableRel J.Adj] (φ : F.Copy J) :
    copyEdges φ ⊆ edgesIn J (copyVerts φ) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rw [SimpleGraph.mem_edgeFinset] at he'
  induction e' using Sym2.ind with
  | _ u v =>
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (φ.toHom.map_rel he'), ?_⟩
    intro w hw
    rw [Sym2.map_mk, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

private lemma copyVerts_connected {k N : ℕ} {F : SimpleGraph (Fin k)}
    {J : SimpleGraph (Fin N)} (φ : F.Copy J) (hconn : F.Connected) :
    (inducedFin J (copyVerts φ)).Connected := by
  have hne : Nonempty (Fin (copyVerts φ).card) := by
    rw [copyVerts_card]
    exact hconn.nonempty
  refine SimpleGraph.Connected.mk fun a b => ?_
  have ha : (copyVerts φ).orderEmbOfFin rfl a ∈ copyVerts φ :=
    Finset.orderEmbOfFin_mem _ rfl a
  have hb : (copyVerts φ).orderEmbOfFin rfl b ∈ copyVerts φ :=
    Finset.orderEmbOfFin_mem _ rfl b
  rcases Finset.mem_image.mp ha with ⟨ua, _, hua⟩
  rcases Finset.mem_image.mp hb with ⟨ub, _, hub⟩
  rcases hconn ua ub with ⟨p⟩
  suffices hw : ∀ {x y : Fin k} (q : F.Walk x y) (a' b' : Fin (copyVerts φ).card),
      (copyVerts φ).orderEmbOfFin rfl a' = φ x →
      (copyVerts φ).orderEmbOfFin rfl b' = φ y →
      (inducedFin J (copyVerts φ)).Reachable a' b' from
    hw p a b hua.symm hub.symm
  intro x y q
  induction q with
  | nil =>
    intro a' b' ha' hb'
    have heq : a' = b' := ((copyVerts φ).orderEmbOfFin rfl).injective (ha'.trans hb'.symm)
    subst heq
    exact SimpleGraph.Reachable.refl a'
  | @cons x z y hxz q' ihq =>
    intro a' b' ha' hb'
    have hz_mem : φ z ∈ Set.range ((copyVerts φ).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    rcases hz_mem with ⟨z', hz'⟩
    have hadj : (inducedFin J (copyVerts φ)).Adj a' z' := by
      change J.Adj ((copyVerts φ).orderEmbOfFin rfl a') ((copyVerts φ).orderEmbOfFin rfl z')
      rw [ha', hz']
      exact φ.toHom.map_rel hxz
    exact (SimpleGraph.Adj.reachable hadj).trans (ihq z' b' hz' hb')

/-- Copies of two graphs with the same vertex and edge images yield a graph isomorphism. -/
private lemma iso_of_copyVerts_copyEdges_eq {k₁ k₂ N : ℕ}
    {F₁ : SimpleGraph (Fin k₁)} [DecidableRel F₁.Adj]
    {F₂ : SimpleGraph (Fin k₂)} [DecidableRel F₂.Adj]
    {J : SimpleGraph (Fin N)}
    (φ₁ : F₁.Copy J) (φ₂ : F₂.Copy J)
    (hv : copyVerts φ₁ = copyVerts φ₂) (he : copyEdges φ₁ = copyEdges φ₂) :
    Nonempty (F₁ ≃g F₂) := by
  classical
  have hex : ∀ u : Fin k₁, ∃ v : Fin k₂, φ₂ v = φ₁ u := by
    intro u
    have hmem : φ₁ u ∈ copyVerts φ₂ := by
      rw [← hv]
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv'⟩
    exact ⟨v, hv'⟩
  choose f hf using hex
  have hfinj : Function.Injective f := fun u₁ u₂ h =>
    φ₁.injective ((hf u₁).symm.trans ((congrArg φ₂ h).trans (hf u₂)))
  have hfsurj : Function.Surjective f := by
    intro v
    have hmem : φ₂ v ∈ copyVerts φ₁ := by
      rw [hv]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    exact ⟨u, φ₂.injective ((hf u).trans hu)⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_⟩⟩
  intro u₁ u₂
  change F₂.Adj (f u₁) (f u₂) ↔ F₁.Adj u₁ u₂
  have h1 : F₁.Adj u₁ u₂ ↔ s(φ₁ u₁, φ₁ u₂) ∈ copyEdges φ₁ := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨s(u₁, u₂), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩
    · intro h
      rcases Finset.mem_image.mp h with ⟨e', he', hmap⟩
      have heq : e' = s(u₁, u₂) := Sym2.map.injective φ₁.injective hmap
      rw [heq] at he'
      exact SimpleGraph.mem_edgeFinset.mp he'
  have h2 : F₂.Adj (f u₁) (f u₂) ↔ s(φ₂ (f u₁), φ₂ (f u₂)) ∈ copyEdges φ₂ := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨s(f u₁, f u₂), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩
    · intro h
      rcases Finset.mem_image.mp h with ⟨e', he', hmap⟩
      have heq : e' = s(f u₁, f u₂) := Sym2.map.injective φ₂.injective hmap
      rw [heq] at he'
      exact SimpleGraph.mem_edgeFinset.mp he'
  rw [h1, h2, hf u₁, hf u₂, he]

/-- If every edge of `J` has an endpoint of degree at most `D_R`, then
`|edgesIn J W| ≤ D_R * |W|`. -/
private lemma card_edgesIn_le_of_low_endpoint {N D_R : ℕ}
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hlow : ∀ x y, J.Adj x y → J.degree x ≤ D_R ∨ J.degree y ≤ D_R)
    (W : Finset (Fin N)) :
    (edgesIn J W).card ≤ D_R * W.card := by
  let Wlow := W.filter (fun w => J.degree w ≤ D_R)
  have hsub : edgesIn J W ⊆ Wlow.biUnion (fun w => J.incidenceFinset w) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heJ, hW⟩
    rw [SimpleGraph.mem_edgeFinset] at heJ
    induction e using Sym2.ind with
    | _ x y =>
      rcases hlow x y heJ with hx | hy
      · refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hW x (Sym2.mem_mk_left x y), hx⟩,
          ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨heJ, Sym2.mem_mk_left x y⟩
      · refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hW y (Sym2.mem_mk_right x y), hy⟩,
          ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨heJ, Sym2.mem_mk_right x y⟩
  calc (edgesIn J W).card
      ≤ (Wlow.biUnion (fun w => J.incidenceFinset w)).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ Wlow, (J.incidenceFinset w).card := Finset.card_biUnion_le
    _ = ∑ w ∈ Wlow, J.degree w := Finset.sum_congr rfl fun w _ =>
        SimpleGraph.card_incidenceFinset_eq_degree J w
    _ ≤ ∑ _w ∈ Wlow, D_R := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    _ = Wlow.card * D_R := by simp
    _ ≤ W.card * D_R := Nat.mul_le_mul_right D_R (Finset.card_filter_le _ _)
    _ = D_R * W.card := mul_comm _ _

/-- Distance-2 neighborhood in `J` (all vertices reachable by a 2-step walk from `w`). -/
private def ball2 {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (w : Fin N) :
    Finset (Fin N) :=
  (J.neighborFinset w).biUnion (fun x => J.neighborFinset x)

private lemma mem_ball2 {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (w y : Fin N) :
    y ∈ ball2 J w ↔ ∃ x, J.Adj w x ∧ J.Adj x y := by
  simp [ball2, SimpleGraph.mem_neighborFinset]

private lemma card_ball2_le {N D : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (hD : ∀ x, J.degree x ≤ D) (w : Fin N) :
    (ball2 J w).card ≤ D ^ 2 := by
  calc (ball2 J w).card
      ≤ ∑ x ∈ J.neighborFinset w, (J.neighborFinset x).card := Finset.card_biUnion_le
    _ = ∑ x ∈ J.neighborFinset w, J.degree x := rfl
    _ ≤ ∑ _x ∈ J.neighborFinset w, D := Finset.sum_le_sum fun x _ => hD x
    _ = J.degree w * D := by
        rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ D * D := Nat.mul_le_mul_right D (hD w)
    _ = D ^ 2 := (sq D).symm

/-- Common `J₀`-neighborhood in `High` of a vertex set `Q`. -/
private def commonNbr {N : ℕ} (High : Finset (Fin N)) (J₀ : SimpleGraph (Fin N))
    [DecidableRel J₀.Adj] (Q : Finset (Fin N)) : Finset (Fin N) :=
  High.filter (fun x => ∀ y ∈ Q, J₀.Adj x y)

/-- Left/right vertex counts and degree identities for a connected component of bipartite `G`. -/
private lemma bipartite_comp_stats {d n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L R : Finset (Fin n)} (hdisj : Disjoint L R) (hLR : L ∪ R = Finset.univ)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    {τ : ℝ} (hLdeg : ∀ l ∈ L, (d : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (G.degree l : ℝ))
    (hd : 16 ≤ d) (hLpow : 1 ≤ (Real.log (d : ℝ)) ^ τ)
    {C : Finset (Fin n)} (hCne : C.Nonempty)
    (hCclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) :
    let F := inducedFin G C
    let FL := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ L)
    let FR := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ R)
    Disjoint FL FR ∧ FL ∪ FR = Finset.univ ∧
    (∀ u v, F.Adj u v → (u ∈ FL ∧ v ∈ FR) ∨ (u ∈ FR ∧ v ∈ FL)) ∧
    (∀ u : Fin C.card, F.degree u = G.degree (C.orderEmbOfFin rfl u)) ∧
    F.edgeSet.ncard = FR.card * d ∧
    (FL.card : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (FR.card : ℝ) ∧
    1 ≤ FL.card ∧ d ≤ FR.card ∧ FL.card ≤ FR.card ∧ C.card ≤ 2 * FR.card := by
  intro F FL FR
  have hdisjF : Disjoint FL FR := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  have hunionF : FL ∪ FR = Finset.univ := by
    ext u
    simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hm : C.orderEmbOfFin rfl u ∈ L ∪ R := by rw [hLR]; exact Finset.mem_univ _
    exact Finset.mem_union.mp hm
  have hbipF : ∀ u v, F.Adj u v → (u ∈ FL ∧ v ∈ FR) ∨ (u ∈ FR ∧ v ∈ FL) := by
    intro u v huv
    simp only [FL, FR, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbip _ _ huv
  have hdegF : ∀ u : Fin C.card, F.degree u = G.degree (C.orderEmbOfFin rfl u) := by
    intro u
    rw [inducedFin_degree_eq, SimpleGraph.degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨hCclosed _ (Finset.orderEmbOfFin_mem C rfl u) v h, h⟩⟩
  have hsum_eq : ∑ u ∈ FL, F.degree u = ∑ u ∈ FR, F.degree u := by
    have h1 : ∑ u ∈ FL, F.degree u = ∑ u ∈ FL, (FR.filter (F.Adj u)).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [SimpleGraph.degree]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hadj
        rcases hbipF u v hadj with ⟨_, hvR⟩ | ⟨huR, _⟩
        · exact ⟨hvR, hadj⟩
        · exact absurd huR (Finset.disjoint_left.mp hdisjF hu)
      · exact fun h => h.2
    have h2 : ∑ u ∈ FR, F.degree u = ∑ u ∈ FR, (FL.filter (F.Adj u)).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [SimpleGraph.degree]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hadj
        rcases hbipF u v hadj with ⟨huL, _⟩ | ⟨_, hvL⟩
        · exact absurd hu (Finset.disjoint_left.mp hdisjF huL)
        · exact ⟨hvL, hadj⟩
      · exact fun h => h.2
    rw [h1, h2]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [F.adj_comm]
  have h2e : 2 * F.edgeSet.ncard = ∑ u ∈ FL, F.degree u + ∑ u ∈ FR, F.degree u := by
    rw [two_mul_edgeSet_ncard_eq_sum_degree, ← hunionF, Finset.sum_union hdisjF]
  have hsumR : ∑ u ∈ FR, F.degree u = FR.card * d := by
    calc ∑ u ∈ FR, F.degree u
        = ∑ _u ∈ FR, d := Finset.sum_congr rfl fun u hu => by
          rw [hdegF u, hRdeg _ (Finset.mem_filter.mp hu).2]
      _ = FR.card * d := by simp
  have hf_eq : F.edgeSet.ncard = FR.card * d := by omega
  have hLbound : (FL.card : ℝ) * ((d : ℝ) * (Real.log (d : ℝ)) ^ τ) ≤
      (FR.card : ℝ) * (d : ℝ) := by
    have hsumL : (FL.card : ℝ) * ((d : ℝ) * (Real.log (d : ℝ)) ^ τ) ≤
        ∑ u ∈ FL, (F.degree u : ℝ) := by
      calc (FL.card : ℝ) * ((d : ℝ) * (Real.log (d : ℝ)) ^ τ)
          = ∑ _u ∈ FL, ((d : ℝ) * (Real.log (d : ℝ)) ^ τ) := by simp
        _ ≤ ∑ u ∈ FL, (F.degree u : ℝ) := Finset.sum_le_sum fun u hu => by
            rw [hdegF u]; exact hLdeg _ (Finset.mem_filter.mp hu).2
    have hsr : ∑ u ∈ FL, (F.degree u : ℝ) = (FR.card : ℝ) * (d : ℝ) := by
      rw [← Nat.cast_sum, hsum_eq, hsumR, Nat.cast_mul]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hratio : (FL.card : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (FR.card : ℝ) := by
    nlinarith
  have hFL_le_FR : FL.card ≤ FR.card := by
    have h1 : (FL.card : ℝ) ≤ (FR.card : ℝ) := by
      calc (FL.card : ℝ) = (FL.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (FL.card : ℝ) * (Real.log (d : ℝ)) ^ τ :=
            mul_le_mul_of_nonneg_left hLpow (Nat.cast_nonneg _)
        _ ≤ (FR.card : ℝ) := hratio
    exact_mod_cast h1
  have hcard_sum : FL.card + FR.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisjF, hunionF, Finset.card_univ, Fintype.card_fin]
  have h1L : 1 ≤ FL.card := by
    rcases hCne with ⟨x, hxC⟩
    have hx_range : x ∈ Set.range (C.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hxC
    rcases hx_range with ⟨u, hu⟩
    have huLR : u ∈ FL ∪ FR := by rw [hunionF]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp huLR with huL | huR
    · exact Finset.card_pos.mpr ⟨u, huL⟩
    · have hpos : 0 < F.degree u := by
        rw [hdegF u, hRdeg _ (Finset.mem_filter.mp huR).2]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hbipF u v hv with ⟨huL, _⟩ | ⟨_, hvL⟩
      · exact Finset.card_pos.mpr ⟨u, huL⟩
      · exact Finset.card_pos.mpr ⟨v, hvL⟩
  have hdR : d ≤ FR.card := by
    obtain ⟨u, huL⟩ := Finset.card_pos.mp (by omega : 0 < FL.card)
    have hdeg_ge : d ≤ F.degree u := by
      have h1 : (d : ℝ) ≤ (G.degree (C.orderEmbOfFin rfl u) : ℝ) := by
        calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
          _ ≤ (d : ℝ) * (Real.log (d : ℝ)) ^ τ := mul_le_mul_of_nonneg_left hLpow hd_pos.le
          _ ≤ (G.degree (C.orderEmbOfFin rfl u) : ℝ) := hLdeg _ (Finset.mem_filter.mp huL).2
      rw [hdegF u]; exact_mod_cast h1
    have hsub : F.neighborFinset u ⊆ FR := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hbipF u v hv with ⟨_, hvR⟩ | ⟨huR, _⟩
      · exact hvR
      · exact absurd huR (Finset.disjoint_left.mp hdisjF huL)
    exact hdeg_ge.trans (Finset.card_le_card hsub)
  exact ⟨hdisjF, hunionF, hbipF, hdegF, hf_eq, hratio, h1L, hdR, hFL_le_FR, by omega⟩

/-- Strip 1 bound: count of edge sets `E = copyEdges φ` on fixed `W` from orientation-bad copies. -/
private lemma strip1_edge_count_le {N D_R a k f : ℕ}
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (Low : Finset (Fin N))
    (hlow_deg : ∀ w ∈ Low, J.degree w ≤ D_R)
    (hD_R : 0 < D_R) (ha : 0 < a) (hk : 0 < k) (hf : 0 < f) (hak : a ≤ k)
    (W : Finset (Fin N)) (hWk : W.card = k) (hWedges : (edgesIn J W).card ≤ D_R * k)
    (Eset : Finset (Finset (Sym2 (Fin N))))
    (hEset : ∀ E ∈ Eset, E ⊆ edgesIn J W ∧ E.card = f ∧
      ∃ WL ⊆ W, WL.card = a ∧
        (f : ℝ) / 64 ≤ ((E.filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).card : ℝ)) :
    (Eset.card : ℝ) ≤ (2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
      Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) := by
  classical
  let gMin : ℕ := Nat.ceil ((f : ℝ) / 64)
  have hgMin_pos : 0 < gMin := Nat.ceil_pos.mpr (by positivity)
  have hsub : Eset ⊆
      (W.powerset.filter (fun WL => WL.card = a)).biUnion fun WL =>
        (Finset.Icc gMin f).biUnion fun g =>
          let P1 := (edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)
          (P1.powersetCard g ×ˢ (edgesIn J W).powersetCard (f - g)).image fun p => p.1 ∪ p.2 := by
    intro E hE
    rcases hEset E hE with ⟨hEW, hEf, WL, hWLW, hWLa, hg⟩
    let P1 := (edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)
    let E1 := E.filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)
    let E2 := E \ E1
    have hE1_sub : E1 ⊆ P1 := fun e he => by
      rcases Finset.mem_filter.mp he with ⟨heE, hprop⟩
      exact Finset.mem_filter.mpr ⟨hEW heE, hprop⟩
    have hE1_le : E1.card ≤ f := by rw [← hEf]; exact Finset.card_filter_le _ _
    have hE1_ge : gMin ≤ E1.card := Nat.ceil_le.mpr hg
    have hE2_sub : E2 ⊆ edgesIn J W := Finset.sdiff_subset.trans hEW
    have hE2_card : E2.card = f - E1.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hEf]
    refine Finset.mem_biUnion.mpr ⟨WL, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWLW, hWLa⟩,
      Finset.mem_biUnion.mpr ⟨E1.card, Finset.mem_Icc.mpr ⟨hE1_ge, hE1_le⟩,
        Finset.mem_image.mpr ⟨(E1, E2), Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hE1_sub, rfl⟩,
           Finset.mem_powersetCard.mpr ⟨hE2_sub, hE2_card⟩⟩, ?_⟩⟩⟩
    exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hP1_le : ∀ WL ⊆ W, WL.card = a →
      ((edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).card ≤ D_R * a := by
    intro WL _ hWLa
    have hsub1 : (edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e) ⊆
        (WL ∩ Low).biUnion (fun w => J.incidenceFinset w) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heW, w, hw, hwe⟩
      have heJ : e ∈ J.edgeFinset := (Finset.mem_filter.mp heW).1
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨SimpleGraph.mem_edgeFinset.mp heJ, hwe⟩
    calc _ ≤ ((WL ∩ Low).biUnion (fun w => J.incidenceFinset w)).card := Finset.card_le_card hsub1
      _ ≤ ∑ w ∈ WL ∩ Low, (J.incidenceFinset w).card := Finset.card_biUnion_le
      _ = ∑ w ∈ WL ∩ Low, J.degree w := Finset.sum_congr rfl fun w _ =>
          SimpleGraph.card_incidenceFinset_eq_degree J w
      _ ≤ ∑ _w ∈ WL ∩ Low, D_R := Finset.sum_le_sum fun w hw =>
          hlow_deg w (Finset.mem_inter.mp hw).2
      _ = (WL ∩ Low).card * D_R := by simp
      _ ≤ WL.card * D_R := Nat.mul_le_mul_right D_R (Finset.card_le_card Finset.inter_subset_left)
      _ = D_R * a := by rw [hWLa, mul_comm]
  have hlog_ka_nn : 0 ≤ Real.log ((k : ℝ) / (a : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div (Nat.cast_pos.mpr ha)]
    exact_mod_cast hak
  have hcard_nat : (Eset.card : ℝ) ≤
      ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
        ∑ g ∈ Finset.Icc gMin f,
          (((D_R * a).choose g : ℝ) * ((D_R * k).choose (f - g) : ℝ)) := by
    have h1 : Eset.card ≤ ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
        ∑ g ∈ Finset.Icc gMin f,
          ((D_R * a).choose g * (D_R * k).choose (f - g)) := by
      calc Eset.card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
              ((Finset.Icc gMin f).biUnion fun g =>
                (((edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).powersetCard g ×ˢ
                  (edgesIn J W).powersetCard (f - g)).image fun p => p.1 ∪ p.2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
              ∑ g ∈ Finset.Icc gMin f,
                ((((edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).powersetCard g ×ˢ
                  (edgesIn J W).powersetCard (f - g)).image fun p => p.1 ∪ p.2).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
              ∑ g ∈ Finset.Icc gMin f, ((D_R * a).choose g * (D_R * k).choose (f - g)) := by
            refine Finset.sum_le_sum fun WL hWL => Finset.sum_le_sum fun g _ => ?_
            rcases Finset.mem_filter.mp hWL with ⟨hWLp, hWLa⟩
            calc _ ≤ (((edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).powersetCard g ×ˢ
                    (edgesIn J W).powersetCard (f - g)).card := Finset.card_image_le
              _ = (((edgesIn J W).filter (fun e => ∃ w ∈ WL ∩ Low, w ∈ e)).card.choose g) *
                    ((edgesIn J W).card.choose (f - g)) := by
                  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
              _ ≤ (D_R * a).choose g * (D_R * k).choose (f - g) :=
                  Nat.mul_le_mul
                    (Nat.choose_le_choose g (hP1_le WL (Finset.mem_powerset.mp hWLp) hWLa))
                    (Nat.choose_le_choose (f - g) hWedges)
    exact_mod_cast h1
  let Bnd := Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
    ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ)))
  have hterm : ∀ WL ∈ W.powerset.filter (fun WL => WL.card = a),
      ∀ g ∈ Finset.Icc gMin f,
        ((D_R * a).choose g : ℝ) * ((D_R * k).choose (f - g) : ℝ) ≤ Bnd := by
    intro _ _ g hg
    rcases Finset.mem_Icc.mp hg with ⟨hg1, hg2⟩
    have hg_pos : 0 < g := lt_of_lt_of_le hgMin_pos hg1
    have hg_ge : (f : ℝ) / 64 ≤ (g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hg1)
    refine (two_pool_choose_le_exp hD_R ha hk hf hg_pos hg2).trans (Real.exp_le_exp.mpr ?_)
    have hmul : ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ)) ≤
        (g : ℝ) * Real.log ((k : ℝ) / (a : ℝ)) :=
      mul_le_mul_of_nonneg_right hg_ge hlog_ka_nn
    linarith
  have hWLcard : ((W.powerset.filter (fun WL => WL.card = a)).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : (W.powerset.filter (fun WL => WL.card = a)).card ≤ 2 ^ k := by
      calc _ ≤ W.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ W.card := Finset.card_powerset W
        _ = 2 ^ k := by rw [hWk]
    exact_mod_cast hnat
  have hIcc : ((Finset.Icc gMin f).card : ℝ) ≤ ((f + 1 : ℕ) : ℝ) := by
    have hnat : (Finset.Icc gMin f).card ≤ f + 1 := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  calc (Eset.card : ℝ)
      ≤ ∑ WL ∈ W.powerset.filter (fun WL => WL.card = a),
          ∑ _g ∈ Finset.Icc gMin f, Bnd :=
        hcard_nat.trans
          (Finset.sum_le_sum fun WL hWL => Finset.sum_le_sum fun g hg => hterm WL hWL g hg)
    _ = ((W.powerset.filter (fun WL => WL.card = a)).card : ℝ) *
          (((Finset.Icc gMin f).card : ℝ) * Bnd) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (((f + 1 : ℕ) : ℝ) * Bnd) := by
        refine mul_le_mul hWLcard (mul_le_mul_of_nonneg_right hIcc (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) * Bnd := by ring

/-- Strip 2 bound: count of edge sets `E` on fixed `W` from repeat-bad copies. -/
private lemma strip2_edge_count_le {N D_R k f j ℓ₂ : ℕ}
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (blocks : List (RectBlock N))
    (hpw : blocks.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges)
    (hblk_sz : ∀ b ∈ blocks, b.edges.card ≤ ℓ₂ ^ 2)
    (hD_R : 0 < D_R) (hk : 0 < k) (hf : 0 < f) (hj : 0 < j) (h2j : 2 * j < f) (hℓ₂ : 0 < ℓ₂)
    (W : Finset (Fin N)) (hWedges : (edgesIn J W).card ≤ D_R * k)
    (Eset : Finset (Finset (Sym2 (Fin N))))
    (hEset : ∀ E ∈ Eset, E ⊆ edgesIn J W ∧ E.card = f ∧
      3 * j ≤ (E.filter (fun e => ∃ b ∈ blocks, e ∈ b.edges ∧ 2 ≤ (E ∩ b.edges).card)).card) :
    (Eset.card : ℝ) ≤ Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
      (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) := by
  classical
  let PairPool := ((edgesIn J W).powersetCard 2).filter (fun p => ∃ b ∈ blocks, p ⊆ b.edges)
  have hPairPool_le : PairPool.card ≤ (D_R * k) * (ℓ₂ ^ 2) := by
    let cover : Sym2 (Fin N) → Finset (Finset (Sym2 (Fin N))) := fun e₁ =>
      match blocks.find? (fun b => decide (e₁ ∈ b.edges)) with
      | none => ∅
      | some b => b.edges.image (fun e₂ => {e₁, e₂})
    have hsubP : PairPool ⊆ (edgesIn J W).biUnion cover := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpp, b, hb, hpb⟩
      rcases Finset.mem_powersetCard.mp hpp with ⟨hpW, hp2⟩
      rcases Finset.card_eq_two.mp hp2 with ⟨e₁, e₂, _, rfl⟩
      have he₁W : e₁ ∈ edgesIn J W := hpW (Finset.mem_insert_self _ _)
      have he₁b : e₁ ∈ b.edges := hpb (Finset.mem_insert_self _ _)
      have he₂b : e₂ ∈ b.edges := hpb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hfind : blocks.find? (fun c => decide (e₁ ∈ c.edges)) = some b := by
        have huniq : ∀ c ∈ blocks, e₁ ∈ c.edges → c = b := by
          intro c hc he₁c
          by_contra hne
          have hdisj : Disjoint c.edges b.edges := by
            have hpw_forall := List.pairwise_iff_getElem.mp hpw
            rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
            rcases List.getElem_of_mem hb with ⟨m, hm, rfl⟩
            rcases lt_trichotomy i m with hlt | rfl | hgt
            · exact hpw_forall i m hi hm hlt
            · exact absurd rfl hne
            · exact (hpw_forall m i hm hi hgt).symm
          exact Finset.disjoint_left.mp hdisj he₁c he₁b
        cases hf_eq : blocks.find? (fun c => decide (e₁ ∈ c.edges)) with
        | none =>
          have hnone := List.find?_eq_none.mp hf_eq b hb
          simp [he₁b] at hnone
        | some c =>
          have hc_mem := List.mem_of_find?_eq_some hf_eq
          have hc_pred := List.find?_some hf_eq
          simp only [decide_eq_true_eq] at hc_pred
          rw [huniq c hc_mem hc_pred]
      refine Finset.mem_biUnion.mpr ⟨e₁, he₁W, ?_⟩
      simp only [cover, hfind]
      exact Finset.mem_image.mpr ⟨e₂, he₂b, rfl⟩
    have hcov_card : ∀ e₁ ∈ edgesIn J W, (cover e₁).card ≤ ℓ₂ ^ 2 := by
      intro e₁ _
      dsimp only [cover]
      cases hf_eq : blocks.find? (fun c => decide (e₁ ∈ c.edges)) with
      | none => simp
      | some b =>
        have hb := List.mem_of_find?_eq_some hf_eq
        exact Finset.card_image_le.trans (hblk_sz b hb)
    calc PairPool.card
        ≤ ((edgesIn J W).biUnion cover).card := Finset.card_le_card hsubP
      _ ≤ ∑ e₁ ∈ edgesIn J W, (cover e₁).card := Finset.card_biUnion_le
      _ ≤ ∑ _e₁ ∈ edgesIn J W, ℓ₂ ^ 2 := Finset.sum_le_sum hcov_card
      _ = (edgesIn J W).card * (ℓ₂ ^ 2) := by simp
      _ ≤ (D_R * k) * (ℓ₂ ^ 2) := Nat.mul_le_mul_right _ hWedges
  have hsubE : Eset ⊆
      (PairPool.powersetCard j ×ˢ (edgesIn J W).powersetCard (f - 2 * j)).image
        (fun x => x.1.biUnion id ∪ x.2) := by
    intro E hE
    rcases hEset E hE with ⟨hEW, hEf, hrep⟩
    rcases exists_disjoint_block_pairs blocks hpw E j hrep with ⟨P, hPcard, hPprop, hPdisj⟩
    have hPsub : P ⊆ PairPool := by
      intro p hp
      rcases hPprop p hp with ⟨hp2, hpE, b, hb, hpb⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hpE.trans hEW, hp2⟩, b, hb, hpb⟩
    let U := P.biUnion id
    have hUsub : U ⊆ E := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨p, hp, hep⟩
      exact (hPprop p hp).2.1 hep
    have hUcard : U.card = 2 * j := by
      rw [Finset.card_biUnion hPdisj]
      calc ∑ p ∈ P, p.card = ∑ _p ∈ P, 2 := Finset.sum_congr rfl fun p hp => (hPprop p hp).1
        _ = P.card * 2 := by simp
        _ = 2 * j := by rw [hPcard, mul_comm]
    let Erem := E \ U
    have hErem_card : Erem.card = f - 2 * j := by
      rw [Finset.card_sdiff_of_subset hUsub, hEf, hUcard]
    refine Finset.mem_image.mpr ⟨(P, Erem), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hPsub, hPcard⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hEW, hErem_card⟩⟩, ?_⟩
    exact Finset.union_sdiff_of_subset hUsub
  have hcard_nat : Eset.card ≤ ((D_R * k) * (ℓ₂ ^ 2)).choose j * (D_R * k).choose (f - 2 * j) := by
    calc Eset.card
        ≤ ((PairPool.powersetCard j ×ˢ (edgesIn J W).powersetCard (f - 2 * j)).image
            (fun x => x.1.biUnion id ∪ x.2)).card := Finset.card_le_card hsubE
      _ ≤ (PairPool.powersetCard j ×ˢ (edgesIn J W).powersetCard (f - 2 * j)).card :=
          Finset.card_image_le
      _ = PairPool.card.choose j * (edgesIn J W).card.choose (f - 2 * j) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      _ ≤ ((D_R * k) * (ℓ₂ ^ 2)).choose j * (D_R * k).choose (f - 2 * j) :=
          Nat.mul_le_mul (Nat.choose_le_choose j hPairPool_le) (Nat.choose_le_choose _ hWedges)
  have hcard_r : (Eset.card : ℝ) ≤
      (((D_R * k) * (ℓ₂ ^ 2)).choose j : ℝ) * ((D_R * k).choose (f - 2 * j) : ℝ) := by
    exact_mod_cast hcard_nat
  exact hcard_r.trans (pair_pool_choose_le_exp (Nat.mul_pos hD_R hk) (pow_pos hℓ₂ 2) hf hj h2j)

/-- Strip 3 bound: count of edge sets `E` on fixed `W` from tuple-bad copies. -/
private lemma strip3_edge_count_le {N D D_R d k f s : ℕ} {T : ℝ}
    (J J₀ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (hdisjHL : Disjoint High Low)
    (hD : ∀ x, J.degree x ≤ D) (hD_R : 0 < D_R) (hk : 0 < k) (hf : 0 < f)
    (hT_pos : 0 < T) (hT_le : T ≤ (D_R : ℝ))
    (W : Finset (Fin N)) (hWk : W.card = k) (hWedges : (edgesIn J W).card ≤ D_R * k)
    (Eset : Finset (Finset (Sym2 (Fin N))))
    (hEset : ∀ E ∈ Eset, E ⊆ edgesIn J W ∧ E.card = f ∧
      ∃ (Qfn : Fin W.card → Finset (Fin N)) (tfn : Fin W.card → ℕ),
        (∀ i, tfn i ≤ d) ∧
        (∀ i, Qfn i ⊆ ball2 J (W.orderEmbOfFin rfl i) ∧ (Qfn i).card ≤ s) ∧
        (∀ i, 0 < tfn i → W.orderEmbOfFin rfl i ∈ Low ∧ (Qfn i).Nonempty ∧
          ((commonNbr High J₀ (Qfn i)).card : ℝ) ≤ T ∧
          ((commonNbr High J₀ (Qfn i)).filter
            (fun x => s(W.orderEmbOfFin rfl i, x) ∈ E)).card = tfn i) ∧
        (∑ i, tfn i ≤ f) ∧ ((f : ℝ) / 64 ≤ (∑ i, tfn i : ℝ))) :
    (Eset.card : ℝ) ≤ ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
      Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := by
  classical
  let Qspace (i : Fin W.card) : Finset (Finset (Fin N)) :=
    (ball2 J (W.orderEmbOfFin rfl i)).powerset.filter (fun Q => Q.card ≤ s)
  let Spec := (∀ i : Fin W.card, Qspace i) × (Fin W.card → Fin (d + 1))
  let validSpec : Finset Spec := Finset.univ.filter fun sp =>
    (∀ i, 0 < (sp.2 i).1 → W.orderEmbOfFin rfl i ∈ Low ∧ (sp.1 i).1.Nonempty ∧
      ((commonNbr High J₀ (sp.1 i).1).card : ℝ) ≤ T) ∧
    (∑ i, (sp.2 i).1 ≤ f) ∧ ((f : ℝ) / 64 ≤ (∑ i, (sp.2 i).1 : ℝ))
  let fiber (sp : Spec) : Finset (Finset (Sym2 (Fin N))) :=
    Eset.filter fun E =>
      ∀ i, 0 < (sp.2 i).1 →
        ((commonNbr High J₀ (sp.1 i).1).filter
          (fun x => s(W.orderEmbOfFin rfl i, x) ∈ E)).card = (sp.2 i).1
  have hEsub : Eset ⊆ validSpec.biUnion fiber := by
    intro E hE
    rcases hEset E hE with ⟨_, _, Qfn, tfn, htd, hQb, hQprop, hsum_le, hsum_ge⟩
    let sp : Spec :=
      (fun i => ⟨Qfn i, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hQb i).1, (hQb i).2⟩⟩,
       fun i => ⟨tfn i, Nat.lt_succ_of_le (htd i)⟩)
    refine Finset.mem_biUnion.mpr ⟨sp, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsum_le, hsum_ge⟩
      intro i hi
      rcases hQprop i hi with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
    · refine Finset.mem_filter.mpr ⟨hE, fun i hi => (hQprop i hi).2.2.2⟩
  have hfiber_bound : ∀ sp ∈ validSpec,
      ((fiber sp).card : ℝ) ≤
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := by
    intro sp hsp
    rcases (Finset.mem_filter.mp hsp).2 with ⟨hsp_prop, hsum_le, hsum_ge⟩
    let Cfn : Fin W.card → ℕ := fun i => (commonNbr High J₀ (sp.1 i).1).card
    let tfn : Fin W.card → ℕ := fun i => (sp.2 i).1
    let StarSpace := (∀ i : Fin W.card, (commonNbr High J₀ (sp.1 i).1).powersetCard (tfn i)) ×
      (edgesIn J W).powersetCard (f - ∑ i, tfn i)
    let recon : StarSpace → Finset (Sym2 (Fin N)) := fun p =>
      (Finset.univ.biUnion fun i : Fin W.card =>
        (p.1 i).1.image (fun x => s(W.orderEmbOfFin rfl i, x))) ∪ p.2.1
    have hfib_sub : fiber sp ⊆ Finset.univ.image recon := by
      intro E hEf
      rcases Finset.mem_filter.mp hEf with ⟨hE, hmatch⟩
      rcases hEset E hE with ⟨hEW, hEcard, _⟩
      let Sfn : ∀ i : Fin W.card, (commonNbr High J₀ (sp.1 i).1).powersetCard (tfn i) := fun i =>
        if h : 0 < tfn i then
          ⟨(commonNbr High J₀ (sp.1 i).1).filter (fun x => s(W.orderEmbOfFin rfl i, x) ∈ E),
            Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hmatch i h⟩⟩
        else
          ⟨∅, Finset.mem_powersetCard.mpr
            ⟨Finset.empty_subset _, by simp [show tfn i = 0 by omega]⟩⟩
      let U : Finset (Sym2 (Fin N)) :=
        Finset.univ.biUnion fun i : Fin W.card =>
          (Sfn i).1.image (fun x => s(W.orderEmbOfFin rfl i, x))
      have hUsub : U ⊆ E := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        rcases Finset.mem_image.mp hei with ⟨x, hx, rfl⟩
        dsimp only [Sfn] at hx
        split_ifs at hx with h
        · exact (Finset.mem_filter.mp hx).2
        · simp at hx
      have hUdisj : (↑(Finset.univ : Finset (Fin W.card)) : Set (Fin W.card)).PairwiseDisjoint
          (fun i => (Sfn i).1.image (fun x => s(W.orderEmbOfFin rfl i, x))) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro e hei hej
        rcases Finset.mem_image.mp hei with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hej with ⟨x₂, hx₂, heq⟩
        have hti : 0 < tfn i := by
          by_contra h0
          dsimp only [Sfn] at hx₁; rw [dite_eq_right h0] at hx₁; simp at hx₁
        have htj : 0 < tfn j := by
          by_contra h0
          dsimp only [Sfn] at hx₂; rw [dite_eq_right h0] at hx₂; simp at hx₂
        have hw₁_low : W.orderEmbOfFin rfl i ∈ Low := (hsp_prop i hti).1
        have hw₂_low : W.orderEmbOfFin rfl j ∈ Low := (hsp_prop j htj).1
        have hx₁_hi : x₁ ∈ High := (Finset.mem_filter.mp
          ((Finset.mem_powersetCard.mp (Sfn i).2).1 hx₁)).1
        rcases Sym2.eq_iff.mp heq with ⟨hw, _⟩ | ⟨h1, _⟩
        · exact hij ((W.orderEmbOfFin rfl).injective hw.symm)
        · exact Finset.disjoint_left.mp hdisjHL hx₁_hi (h1 ▸ hw₂_low)
      have hUcard : U.card = ∑ i : Fin W.card, tfn i := by
        rw [Finset.card_biUnion hUdisj]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨_, hx⟩ | ⟨h1, h2⟩
          · exact hx
          · exact h2.trans h1)]
        exact (Finset.mem_powersetCard.mp (Sfn i).2).2
      let Erem := E \ U
      have hErem_mem : Erem ∈ (edgesIn J W).powersetCard (f - ∑ i, tfn i) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hEW, ?_⟩
        rw [Finset.card_sdiff_of_subset hUsub, hEcard, hUcard]
      refine Finset.mem_image.mpr ⟨(Sfn, ⟨Erem, hErem_mem⟩), Finset.mem_univ _, ?_⟩
      exact Finset.union_sdiff_of_subset hUsub
    have hfib_nat : (fiber sp).card ≤
        (∏ i : Fin W.card, (Cfn i).choose (tfn i)) * (D_R * k).choose (f - ∑ i, tfn i) := by
      calc (fiber sp).card
          ≤ (Finset.univ.image recon).card := Finset.card_le_card hfib_sub
        _ ≤ (Finset.univ : Finset StarSpace).card := Finset.card_image_le
        _ = Fintype.card StarSpace := Finset.card_univ
        _ = (∏ i : Fin W.card, (Cfn i).choose (tfn i)) *
              (edgesIn J W).card.choose (f - ∑ i, tfn i) := by
            simp only [StarSpace, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe,
              Finset.card_powersetCard, Cfn]
        _ ≤ (∏ i : Fin W.card, (Cfn i).choose (tfn i)) * (D_R * k).choose (f - ∑ i, tfn i) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hWedges)
    have hfib_r : ((fiber sp).card : ℝ) ≤
        ((∏ i : Fin W.card, (Cfn i).choose (tfn i) : ℕ) : ℝ) *
          (((D_R * k).choose (f - ∑ i, tfn i) : ℕ) : ℝ) := by
      exact_mod_cast hfib_nat
    let eW : Fin k ≃ Fin W.card := finCongr hWk.symm
    have hprod_eq : (∏ i : Fin W.card, (Cfn i).choose (tfn i)) =
        ∏ i : Fin k, (Cfn (eW i)).choose (tfn (eW i)) :=
      (Equiv.prod_comp eW (fun i => (Cfn i).choose (tfn i))).symm
    have hsum_eq : ∑ i : Fin W.card, tfn i = ∑ i : Fin k, tfn (eW i) :=
      (Equiv.sum_comp eW tfn).symm
    rw [hprod_eq, hsum_eq] at hfib_r
    by_cases hzero : ∃ i : Fin k, 0 < tfn (eW i) ∧ Cfn (eW i) = 0
    · rcases hzero with ⟨i₀, hti₀, hCi₀⟩
      have hch0 : (Cfn (eW i₀)).choose (tfn (eW i₀)) = 0 := by
        rw [hCi₀]; exact Nat.choose_eq_zero_of_lt hti₀
      have hprod0 : ∏ i : Fin k, (Cfn (eW i)).choose (tfn (eW i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hch0
      rw [hprod0, Nat.cast_zero, zero_mul] at hfib_r
      exact hfib_r.trans (Real.exp_pos _).le
    · push Not at hzero
      have hstar := restricted_star_count_le_exp hk hD_R hf (fun i => Cfn (eW i))
        (fun i => tfn (eW i)) (hsum_eq ▸ hsum_le)
      refine hfib_r.trans (hstar.trans (Real.exp_le_exp.mpr ?_))
      have hlog_nn : 0 ≤ Real.log ((D_R : ℝ) / T) := by
        apply Real.log_nonneg
        rw [one_le_div hT_pos]
        exact hT_le
      have hpen : ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T) ≤
          ∑ i : Fin k, (tfn (eW i) : ℝ) * Real.log ((D_R : ℝ) / (Cfn (eW i) : ℝ)) := by
        calc ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)
            ≤ (∑ i : Fin W.card, (tfn i : ℝ)) * Real.log ((D_R : ℝ) / T) := by
              refine mul_le_mul_of_nonneg_right ?_ hlog_nn
              exact_mod_cast hsum_ge
          _ = (∑ i : Fin k, (tfn (eW i) : ℝ)) * Real.log ((D_R : ℝ) / T) := by
              rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_eq]
          _ = ∑ i : Fin k, (tfn (eW i) : ℝ) * Real.log ((D_R : ℝ) / T) := Finset.sum_mul _ _ _
          _ ≤ ∑ i : Fin k, (tfn (eW i) : ℝ) * Real.log ((D_R : ℝ) / (Cfn (eW i) : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases ht0 : tfn (eW i) = 0
              · simp [ht0]
              · have hti : 0 < tfn (eW i) := Nat.pos_of_ne_zero ht0
                have hCi_pos : (0 : ℝ) < (Cfn (eW i) : ℝ) :=
                  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hzero i hti))
                have hCi_le : (Cfn (eW i) : ℝ) ≤ T := (hsp_prop (eW i) hti).2.2
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                apply Real.log_le_log (div_pos (Nat.cast_pos.mpr hD_R) hT_pos)
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg D_R) hCi_pos hCi_le
      linarith
  have hSpec_card : (validSpec.card : ℝ) ≤ ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) := by
    have hnat : validSpec.card ≤ ((D ^ 2 + 1) ^ s * (d + 1)) ^ k := by
      calc validSpec.card
          ≤ (Finset.univ : Finset Spec).card := Finset.card_le_univ _
        _ = Fintype.card Spec := Finset.card_univ
        _ = (∏ i : Fin W.card, (Qspace i).card) * (d + 1) ^ W.card := by
            simp [Spec, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe]
        _ ≤ (∏ _i : Fin W.card, (D ^ 2 + 1) ^ s) * (d + 1) ^ W.card := by
            refine Nat.mul_le_mul_right _ (Finset.prod_le_prod fun i _ => ?_)
            calc (Qspace i).card ≤ ((ball2 J (W.orderEmbOfFin rfl i)).card + 1) ^ s :=
                  card_subsets_le_card _ s
              _ ≤ (D ^ 2 + 1) ^ s :=
                  Nat.pow_le_pow_left (Nat.add_le_add_right (card_ball2_le J hD _) 1) s
        _ = ((D ^ 2 + 1) ^ s * (d + 1)) ^ W.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        _ = ((D ^ 2 + 1) ^ s * (d + 1)) ^ k := by rw [hWk]
    exact_mod_cast hnat
  have hsum_card : (Eset.card : ℝ) ≤ ∑ sp ∈ validSpec, ((fiber sp).card : ℝ) := by
    have hnat : Eset.card ≤ ∑ sp ∈ validSpec, (fiber sp).card :=
      (Finset.card_le_card hEsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc (Eset.card : ℝ)
      ≤ ∑ sp ∈ validSpec, ((fiber sp).card : ℝ) := hsum_card
    _ ≤ ∑ _sp ∈ validSpec,
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := Finset.sum_le_sum hfiber_bound
    _ = (validSpec.card : ℝ) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := by simp [nsmul_eq_mul]
    _ ≤ ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) :=
        mul_le_mul_of_nonneg_right hSpec_card (Real.exp_pos _).le

/-- Orientation-bad copy: at least `f / 64` edges have a left endpoint mapped into `Low`. -/
private def IsOrientationBad {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (J : SimpleGraph (Fin N)) (Low : Finset (Fin N))
    (C : Finset (Fin n)) (f : ℕ) (φ : (inducedFin G C).Copy J) : Prop :=
  let FL := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ L)
  (f : ℝ) / 64 ≤
    (((copyEdges φ).filter (fun e => ∃ w ∈ (FL.image φ) ∩ Low, w ∈ e)).card : ℝ)

/-- Repeat-bad copy: at least `θ * f / 2` edges lie in blocks containing `≥ 2` copy edges. -/
private def IsRepeatBad {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (J : SimpleGraph (Fin N)) (blocks : List (RectBlock N)) (θ : ℝ)
    (C : Finset (Fin n)) (f : ℕ) (φ : (inducedFin G C).Copy J) : Prop :=
  θ * (f : ℝ) / 2 ≤
    (((copyEdges φ).filter (fun e =>
      ∃ b ∈ blocks, e ∈ b.edges ∧ 2 ≤ ((copyEdges φ) ∩ b.edges).card)).card : ℝ)

/-- Defective right role: some tuple of `1..s` low vertices has common `J₀`-neighborhood
of size `≤ T` containing at least `d / 8` actual left image neighbors of `r`. -/
private def IsDefectiveRole {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (J J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d s : ℕ) (T : ℝ)
    (C : Finset (Fin n)) (φ : (inducedFin G C).Copy J) (r : Fin C.card) : Prop :=
  let FL := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ L)
  ∃ Q : Finset (Fin N), Q ⊆ Low ∧ 1 ≤ Q.card ∧ Q.card ≤ s ∧
    ((commonNbr High J₀ Q).card : ℝ) ≤ T ∧
    (d : ℝ) / 8 ≤
      ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ commonNbr High J₀ Q)).card : ℝ)

open Classical in
/-- Tuple-bad copy: at least `b / 8` right roles are defective. -/
private noncomputable def IsTupleBad {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n)) (J J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d b s : ℕ) (T : ℝ)
    (C : Finset (Fin n)) (φ : (inducedFin G C).Copy J) : Prop :=
  let FR := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ R)
  (b : ℝ) / 8 ≤ ((FR.filter (fun r => IsDefectiveRole G L J J₀ High Low d s T C φ r)).card : ℝ)

/-- Combined bad-copy predicate for the three entropy strips. -/
private def IsAnyStripBad {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n)) (J J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (blocks : List (RectBlock N)) (d b f s : ℕ) (θ T : ℝ)
    (C : Finset (Fin n)) (φ : (inducedFin G C).Copy J) : Prop :=
  IsOrientationBad G L J Low C f φ ∨
    IsRepeatBad G J blocks θ C f φ ∨
    IsTupleBad G L R J J₀ High Low d b s T C φ

/-- Orientation-goodness implies fewer than `b / 32` right roles have `< d / 2` high left
image neighbors. -/
private lemma orientation_good_high_left_nbrs {d n N : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {L R : Finset (Fin n)} (hdisjLR : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    {J : SimpleGraph (Fin N)} {High Low : Finset (Fin N)}
    (hHL : High ∪ Low = Finset.univ)
    {C : Finset (Fin n)} (hCclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C)
    {b f : ℕ} (hf_eq : f = b * d) (hd : 0 < d)
    (φ : (inducedFin G C).Copy J)
    (hgood : ¬IsOrientationBad G L J Low C f φ) :
    let FL := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ L)
    let FR := Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ R)
    (((FR.filter (fun r =>
      ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ High)).card : ℝ) <
        (d : ℝ) / 2)).card : ℝ) < (b : ℝ) / 32) := by
  classical
  intro FL FR
  let lowEdges := (copyEdges φ).filter (fun e => ∃ w ∈ (FL.image φ) ∩ Low, w ∈ e)
  have hlt : (lowEdges.card : ℝ) < (f : ℝ) / 64 := lt_of_not_ge hgood
  let BadR := FR.filter (fun r =>
    ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ High)).card : ℝ) < (d : ℝ) / 2)
  have hdisjF : Disjoint FL FR := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Finset.disjoint_left.mp hdisjLR (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  have hdeg_r : ∀ r ∈ FR, (FL.filter (fun l => (inducedFin G C).Adj l r)).card = d := by
    intro r hr
    have h1 : (inducedFin G C).degree r = d := by
      rw [inducedFin_degree_eq]
      have hfilt : C.filter (G.Adj (C.orderEmbOfFin rfl r)) =
          G.neighborFinset (C.orderEmbOfFin rfl r) := by
        ext v
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hCclosed _ (Finset.orderEmbOfFin_mem C rfl r) v h, h⟩⟩
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
      exact hRdeg _ (Finset.mem_filter.mp hr).2
    rw [← h1, SimpleGraph.degree]
    congr 1
    ext l
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.2.symm
    · intro hadj
      have hlr : (inducedFin G C).Adj l r := hadj.symm
      rcases hbip _ _ hlr with ⟨hlL, _⟩ | ⟨hlR, _⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlL⟩, hlr⟩
      · exfalso
        have hrR : C.orderEmbOfFin rfl r ∈ R := (Finset.mem_filter.mp hr).2
        rcases hbip _ _ hadj with ⟨hrL, _⟩ | ⟨_, hlL⟩
        · exact Finset.disjoint_left.mp hdisjLR hrL hrR
        · exact Finset.disjoint_left.mp hdisjLR hlL hlR
  have hlow_per_r : ∀ r ∈ BadR,
      (d : ℝ) / 2 < ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card : ℝ) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrFR, hhi_lt⟩
    have hcov : FL.filter (fun l => (inducedFin G C).Adj l r) ⊆
        FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ High) ∪
        FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low) := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlFL, hadj⟩
      have hm : φ l ∈ High ∪ Low := by rw [hHL]; exact Finset.mem_univ _
      rw [Finset.mem_union]
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hlFL, hadj, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hlFL, hadj, h2⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hdeg_r r hrFR] at hle
    have hle_r : (d : ℝ) ≤
        ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ High)).card : ℝ) +
        ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card : ℝ) := by
      exact_mod_cast hle
    linarith
  let edgeAt (r : Fin C.card) : Finset (Sym2 (Fin N)) :=
    (FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).image (fun l => s(φ l, φ r))
  have hdisj_e : (↑BadR : Set (Fin C.card)).PairwiseDisjoint edgeAt := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨l₁, hl₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨l₂, hl₂, heq⟩
    have hl₂FL : l₂ ∈ FL := (Finset.mem_filter.mp hl₂).1
    have hr₁FR : r₁ ∈ FR := (Finset.mem_filter.mp hr₁).1
    rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨h1, _⟩
    · exact hne (φ.injective hr.symm)
    · have : l₂ = r₁ := φ.injective h1
      exact Finset.disjoint_left.mp hdisjF hl₂FL (this ▸ hr₁FR)
  have hsub_low : BadR.biUnion edgeAt ⊆ lowEdges := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨r, _, her⟩
    rcases Finset.mem_image.mp her with ⟨l, hl, rfl⟩
    rcases Finset.mem_filter.mp hl with ⟨hlFL, hadj, hlow⟩
    refine Finset.mem_filter.mpr ⟨?_, φ l,
      Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, hlFL, rfl⟩, hlow⟩,
      Sym2.mem_mk_left _ _⟩
    exact Finset.mem_image.mpr ⟨s(l, r), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  have hsum_le : ∑ r ∈ BadR, (FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card ≤
      lowEdges.card := by
    have hcard_e : ∀ r ∈ BadR, (edgeAt r).card =
        (FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card := by
      intro r _
      exact Finset.card_image_of_injective _ (fun l₁ l₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨hl, _⟩ | ⟨h1, h2⟩
        · exact φ.injective hl
        · exact φ.injective (h1.trans h2))
    calc ∑ r ∈ BadR, (FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card
        = ∑ r ∈ BadR, (edgeAt r).card := Finset.sum_congr rfl fun r hr => (hcard_e r hr).symm
      _ = (BadR.biUnion edgeAt).card := (Finset.card_biUnion hdisj_e).symm
      _ ≤ lowEdges.card := Finset.card_le_card hsub_low
  have hsum_r : (BadR.card : ℝ) * ((d : ℝ) / 2) ≤ (lowEdges.card : ℝ) := by
    calc (BadR.card : ℝ) * ((d : ℝ) / 2)
        = ∑ _r ∈ BadR, ((d : ℝ) / 2) := by simp
      _ ≤ ∑ r ∈ BadR, ((FL.filter (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ Low)).card : ℝ) :=
          Finset.sum_le_sum fun r hr => (hlow_per_r r hr).le
      _ ≤ (lowEdges.card : ℝ) := by exact_mod_cast hsum_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hf_r : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_eq
  nlinarith

open Classical in
/-- Averaging over the component class `𝒞` produces a fixed component `C* ∈ 𝒞` whose bad support
in `J` has size at most `e(G) / 16`. -/
private lemma exists_good_component_and_badSupp {d n N D D_R k f a b j ℓ₂ s : ℕ}
    {M τ θ T : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n)) (hdisjLR : Disjoint L R) (hLR : L ∪ R = Finset.univ)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    (hLdeg : ∀ l ∈ L, (d : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (G.degree l : ℝ))
    (hd : 16 ≤ d) (hLpow : 1 ≤ (Real.log (d : ℝ)) ^ τ)
    (H J J₀ : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hJH : J ≤ H) (hJ₀J : J₀ ≤ J)
    (High Low : Finset (Fin N)) (hdisjHL : Disjoint High Low)
    (hJ_deg : ∀ x, J.degree x ≤ D) (hlow_deg : ∀ x ∈ Low, J.degree x ≤ D_R)
    (hJ_low_end : ∀ x y, J.Adj x y → x ∈ Low ∨ y ∈ Low)
    (blocks : List (RectBlock N))
    (hpw : blocks.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges)
    (hblk_sz : ∀ blk ∈ blocks, blk.edges.card ≤ ℓ₂ ^ 2)
    (hM : 0 < M) (hD_R : 0 < D_R) (ha : 0 < a) (hk : 0 < k) (hf : 0 < f)
    (hj : 0 < j) (h2j : 2 * j < f) (hℓ₂ : 0 < ℓ₂) (hak : a ≤ k)
    (hf_bd : f = b * d) (hka : a + b = k)
    (h3j_le : (3 * j : ℝ) ≤ θ * (f : ℝ) / 2)
    (hT_pos : 0 < T) (hT_le : T ≤ (D_R : ℝ))
    (hm_le : (H.edgeSet.ncard : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ))
    (𝒞 : Finset (Finset (Fin n))) (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
      (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) ∧
      C.card = k ∧ (inducedFin G C).edgeSet.ncard = f)
    (h𝒞_noniso : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂))
    (hstrip_num :
      (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
        ((2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) +
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) +
        ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T))) ≤
        (𝒞.card : ℝ) / (16 * M * (d : ℝ))) :
    ∃ C ∈ 𝒞,
      ((J.edgeFinset.filter (fun e₀ =>
        ∃ φ : (inducedFin G C).Copy J,
          IsAnyStripBad G L R J J₀ High Low blocks d b f s θ T C φ ∧
          e₀ ∈ copyEdges φ)).card : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 16 := by
  classical
  have hJ_low_deg : ∀ x y, J.Adj x y → J.degree x ≤ D_R ∨ J.degree y ≤ D_R := fun x y h =>
    (hJ_low_end x y h).imp (hlow_deg x) (hlow_deg y)
  let badSupp (C : Finset (Fin n)) : Finset (Sym2 (Fin N)) :=
    J.edgeFinset.filter (fun e₀ =>
      ∃ φ : (inducedFin G C).Copy J,
        IsAnyStripBad G L R J J₀ High Low blocks d b f s θ T C φ ∧
        e₀ ∈ copyEdges φ)
  let badTypes (e₀ : Sym2 (Fin N)) : Finset (Finset (Fin n)) :=
    𝒞.filter (fun C =>
      ∃ φ : (inducedFin G C).Copy J,
        IsAnyStripBad G L R J J₀ High Low blocks d b f s θ T C φ ∧
        e₀ ∈ copyEdges φ)
  have hper_edge : ∀ e₀ ∈ J.edgeFinset,
      ((badTypes e₀).card : ℝ) ≤ (𝒞.card : ℝ) / (16 * M * (d : ℝ)) := by
    intro e₀ he₀
    have hex_end : ∃ x₀ : Fin N, x₀ ∈ e₀ := by
      induction e₀ using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    rcases hex_end with ⟨x₀, hx₀⟩
    let Wset : Finset (Finset (Fin N)) :=
      Finset.univ.filter (fun W => W.card = k ∧ x₀ ∈ W ∧ (inducedFin J W).Connected)
    have hWset_card : (Wset.card : ℝ) ≤ (((4 * D) ^ (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast card_connected_finsets_containing_le J D hJ_deg x₀ k hk
    -- Choose one witness bad copy for each C ∈ badTypes e₀
    have hchoose : ∀ C : Finset (Fin n), C ∈ badTypes e₀ →
        ∃ φ : (inducedFin G C).Copy J,
          IsAnyStripBad G L R J J₀ High Low blocks d b f s θ T C φ ∧
          e₀ ∈ copyEdges φ := fun C hC => (Finset.mem_filter.mp hC).2
    let witness (C : Finset (Fin n)) (hC : C ∈ badTypes e₀) : (inducedFin G C).Copy J :=
      Classical.choose (hchoose C hC)
    have hwit_spec : ∀ C (hC : C ∈ badTypes e₀),
        IsAnyStripBad G L R J J₀ High Low blocks d b f s θ T C (witness C hC) ∧
        e₀ ∈ copyEdges (witness C hC) :=
      fun C hC => Classical.choose_spec (hchoose C hC)
    -- Map C ∈ badTypes e₀ injectively to (copyVerts (witness C), copyEdges (witness C))
    let fiberW (W : Finset (Fin N)) : Finset (Finset (Fin n)) :=
      (badTypes e₀).attach.filter (fun C => copyVerts (witness C.1 C.2) = W) |>.image Subtype.val
    have hcover_W : badTypes e₀ ⊆ Wset.biUnion fiberW := by
      intro C hC
      have hC𝒞 : C ∈ 𝒞 := (Finset.mem_filter.mp hC).1
      rcases h𝒞 C hC𝒞 with ⟨_, hCconn, _, hCk, _⟩
      let φ := witness C hC
      have hWmem : copyVerts φ ∈ Wset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, copyVerts_connected φ hCconn⟩
        · rw [copyVerts_card, hCk]
        · have he₀_in := copyEdges_subset_edgesIn φ (hwit_spec C hC).2
          exact (Finset.mem_filter.mp he₀_in).2 x₀ hx₀
      refine Finset.mem_biUnion.mpr ⟨copyVerts φ, hWmem, ?_⟩
      exact Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
    have hfiber_le : ∀ W ∈ Wset,
        ((fiberW W).card : ℝ) ≤
          (2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
            Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
              ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) +
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) +
          ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
            Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
              ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := by
      intro W hW
      have hWk : W.card = k := (Finset.mem_filter.mp hW).2.1
      have hWedges : (edgesIn J W).card ≤ D_R * k := by
        rw [← hWk]; exact card_edgesIn_le_of_low_endpoint J hJ_low_deg W
      let S_att := (badTypes e₀).attach.filter (fun C => copyVerts (witness C.1 C.2) = W)
      have hfib_eq : (fiberW W).card = S_att.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      let Eall : Finset (Finset (Sym2 (Fin N))) :=
        S_att.image (fun C => copyEdges (witness C.1 C.2))
      have hinj_E : Set.InjOn (fun C : {C // C ∈ badTypes e₀} => copyEdges (witness C.1 C.2))
          (S_att : Set {C // C ∈ badTypes e₀}) := by
        intro C₁ hC₁ C₂ hC₂ heq
        have hv₁ : copyVerts (witness C₁.1 C₁.2) = W := (Finset.mem_filter.mp hC₁).2
        have hv₂ : copyVerts (witness C₂.1 C₂.2) = W := (Finset.mem_filter.mp hC₂).2
        by_contra hne
        have hval_ne : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
        have hiso := iso_of_copyVerts_copyEdges_eq (witness C₁.1 C₁.2) (witness C₂.1 C₂.2)
          (hv₁.trans hv₂.symm) heq
        have h1𝒞 : C₁.1 ∈ 𝒞 := (Finset.mem_filter.mp C₁.2).1
        have h2𝒞 : C₂.1 ∈ 𝒞 := (Finset.mem_filter.mp C₂.2).1
        exact (h𝒞_noniso C₁.1 h1𝒞 C₂.1 h2𝒞 hval_ne).false (Classical.choice hiso)
      have hS_eq_E : S_att.card = Eall.card := (Finset.card_image_of_injOn hinj_E).symm
      let E1 := (@Finset.filter _ (fun C : {C // C ∈ badTypes e₀} =>
        IsOrientationBad G L J Low C.1 f (witness C.1 C.2)) (Classical.decPred _) S_att).image
          (fun C => copyEdges (witness C.1 C.2))
      let E2 := (@Finset.filter _ (fun C : {C // C ∈ badTypes e₀} =>
        IsRepeatBad G J blocks θ C.1 f (witness C.1 C.2)) (Classical.decPred _) S_att).image
          (fun C => copyEdges (witness C.1 C.2))
      let E3 := (@Finset.filter _ (fun C : {C // C ∈ badTypes e₀} =>
        IsTupleBad G L R J J₀ High Low d b s T C.1 (witness C.1 C.2))
          (Classical.decPred _) S_att).image
          (fun C => copyEdges (witness C.1 C.2))
      have hEsub123 : Eall ⊆ E1 ∪ (E2 ∪ E3) := by
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨C, hCS, rfl⟩
        rcases (hwit_spec C.1 C.2).1 with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hCS, h1⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hCS, h2⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hCS, h3⟩, rfl⟩))
      have hEcard_le : (Eall.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
        have hnat : Eall.card ≤ E1.card + (E2.card + E3.card) :=
          (Finset.card_le_card hEsub123).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have hr : (Eall.card : ℝ) ≤ (E1.card : ℝ) + ((E2.card : ℝ) + (E3.card : ℝ)) := by
          exact_mod_cast hnat
        linarith
      have hE1_le : (E1.card : ℝ) ≤ (2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) := by
        refine strip1_edge_count_le J Low hlow_deg hD_R ha hk hf hak W hWk hWedges E1 ?_
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨C, hCmem, rfl⟩
        rcases Finset.mem_filter.mp hCmem with ⟨hCS, hori⟩
        have hW_eq : copyVerts (witness C.1 C.2) = W := (Finset.mem_filter.mp hCS).2
        have hC𝒞 : C.1 ∈ 𝒞 := (Finset.mem_filter.mp C.2).1
        rcases h𝒞 C.1 hC𝒞 with ⟨hCne, _, hCclosed, hCk, hCf⟩
        have hstats := bipartite_comp_stats hdisjLR hLR hbip hRdeg hLdeg hd hLpow hCne hCclosed
        rcases hstats with ⟨hdisjF, hunionF, _, _, hfC, _, _, _, _, _⟩
        let FL := Finset.univ.filter (fun u : Fin C.1.card => C.1.orderEmbOfFin rfl u ∈ L)
        let FR := Finset.univ.filter (fun u : Fin C.1.card => C.1.orderEmbOfFin rfl u ∈ R)
        have hFR_eq : FR.card = b := by
          have h1 : FR.card * d = b * d := by rw [← hfC, hCf, hf_bd]
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h1
        have hFL_eq : FL.card = a := by
          have hsum : FL.card + FR.card = C.1.card := by
            rw [← Finset.card_union_of_disjoint hdisjF, hunionF, Finset.card_univ, Fintype.card_fin]
          omega
        refine ⟨hW_eq ▸ copyEdges_subset_edgesIn (witness C.1 C.2),
          (copyEdges_card _).trans hCf, FL.image (witness C.1 C.2), ?_, ?_, hori⟩
        · rw [← hW_eq, copyVerts]
          exact Finset.image_subset_image (Finset.subset_univ _)
        · have hinj : Function.Injective (⇑(witness C.1 C.2) : Fin C.1.card → Fin N) :=
            fun x y h => (witness C.1 C.2).injective h
          rw [Finset.card_image_of_injective _ hinj, hFL_eq]
      have hE2_le : (E2.card : ℝ) ≤
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) := by
        refine strip2_edge_count_le J blocks hpw hblk_sz hD_R hk hf hj h2j hℓ₂ W hWedges E2 ?_
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨C, hCmem, rfl⟩
        rcases Finset.mem_filter.mp hCmem with ⟨hCS, hrep⟩
        have hW_eq : copyVerts (witness C.1 C.2) = W := (Finset.mem_filter.mp hCS).2
        have hC𝒞 : C.1 ∈ 𝒞 := (Finset.mem_filter.mp C.2).1
        rcases h𝒞 C.1 hC𝒞 with ⟨_, _, _, _, hCf⟩
        refine ⟨hW_eq ▸ copyEdges_subset_edgesIn (witness C.1 C.2),
          (copyEdges_card _).trans hCf, ?_⟩
        have hr : (3 * j : ℝ) ≤ (((copyEdges (witness C.1 C.2)).filter
            (fun e => ∃ blk ∈ blocks, e ∈ blk.edges ∧
              2 ≤ ((copyEdges (witness C.1 C.2)) ∩ blk.edges).card)).card : ℝ) :=
          h3j_le.trans hrep
        exact_mod_cast hr
      have hE3_le : (E3.card : ℝ) ≤ ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
          Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
            ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) := by
        refine strip3_edge_count_le J J₀ High Low hdisjHL hJ_deg hD_R hk hf hT_pos hT_le
          W hWk hWedges E3 ?_
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨C, hCmem, rfl⟩
        rcases Finset.mem_filter.mp hCmem with ⟨hCS, htup⟩
        have hW_eq : copyVerts (witness C.1 C.2) = W := (Finset.mem_filter.mp hCS).2
        have hC𝒞 : C.1 ∈ 𝒞 := (Finset.mem_filter.mp C.2).1
        rcases h𝒞 C.1 hC𝒞 with ⟨hCne, _, hCclosed, _, hCf⟩
        have hstats := bipartite_comp_stats hdisjLR hLR hbip hRdeg hLdeg hd hLpow hCne hCclosed
        rcases hstats with ⟨_, _, _, hdegF, _, _, _, _, _, _⟩
        let φ := witness C.1 C.2
        let FL := Finset.univ.filter (fun u : Fin C.1.card => C.1.orderEmbOfFin rfl u ∈ L)
        let FR := Finset.univ.filter (fun u : Fin C.1.card => C.1.orderEmbOfFin rfl u ∈ R)
        let DefR := FR.filter (fun r => IsDefectiveRole G L J J₀ High Low d s T C.1 φ r)
        -- Invert φ on W: each i : Fin W.card has unique preimage u(i) : Fin C.1.card
        have hpre : ∀ i : Fin W.card, ∃ u : Fin C.1.card, φ u = W.orderEmbOfFin rfl i := by
          intro i
          have hm : W.orderEmbOfFin rfl i ∈ copyVerts φ := by
            rw [hW_eq]; exact Finset.orderEmbOfFin_mem W rfl i
          rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
          exact ⟨u, hu⟩
        choose pre hpre_eq using hpre
        let Qfn : Fin W.card → Finset (Fin N) := fun i =>
          if h : pre i ∈ DefR then
            Classical.choose (Finset.mem_filter.mp h).2
          else ∅
        let tfn : Fin W.card → ℕ := fun i =>
          if pre i ∈ DefR then
            ((commonNbr High J₀ (Qfn i)).filter
              (fun x => s(W.orderEmbOfFin rfl i, x) ∈ copyEdges φ)).card
          else 0
        have hQspec : ∀ i, ∀ h : pre i ∈ DefR,
            Qfn i ⊆ Low ∧ 1 ≤ (Qfn i).card ∧ (Qfn i).card ≤ s ∧
            ((commonNbr High J₀ (Qfn i)).card : ℝ) ≤ T ∧
            (d : ℝ) / 8 ≤ ((FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
              φ l ∈ commonNbr High J₀ (Qfn i))).card : ℝ) := by
          intro i h
          have hq : Qfn i = Classical.choose (Finset.mem_filter.mp h).2 := dite_eq_left h
          rw [hq]
          exact Classical.choose_spec (Finset.mem_filter.mp h).2
        have hti_ge : ∀ i, pre i ∈ DefR → (d : ℝ) / 8 ≤ (tfn i : ℝ) := by
          intro i hi
          have hs := hQspec i hi
          have hsub_t : (FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
              φ l ∈ commonNbr High J₀ (Qfn i))).image φ ⊆
              (commonNbr High J₀ (Qfn i)).filter
                (fun x => s(W.orderEmbOfFin rfl i, x) ∈ copyEdges φ) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            rcases Finset.mem_filter.mp hl with ⟨_, hadj, hcn⟩
            refine Finset.mem_filter.mpr ⟨hcn, ?_⟩
            rw [← hpre_eq i]
            exact Finset.mem_image.mpr ⟨s(pre i, l), SimpleGraph.mem_edgeFinset.mpr hadj.symm, rfl⟩
          have hcard_le : (FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
              φ l ∈ commonNbr High J₀ (Qfn i))).card ≤ tfn i := by
            dsimp only [tfn]; rw [ite_eq_left hi]
            calc _ = ((FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
                    φ l ∈ commonNbr High J₀ (Qfn i))).image φ).card :=
                  (Finset.card_image_of_injective _ (fun x y h => φ.injective h)).symm
              _ ≤ _ := Finset.card_le_card hsub_t
          exact hs.2.2.2.2.trans (Nat.cast_le.mpr hcard_le)
        have hti_le_d : ∀ i, tfn i ≤ d := by
          intro i
          dsimp only [tfn]
          split_ifs with hi
          · have hsub_nb : ((commonNbr High J₀ (Qfn i)).filter
                (fun x => s(W.orderEmbOfFin rfl i, x) ∈ copyEdges φ)) ⊆
                ((inducedFin G C.1).neighborFinset (pre i)).image φ := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨_, he⟩
              rcases Finset.mem_image.mp he with ⟨e', he', hmap⟩
              rw [SimpleGraph.mem_edgeFinset] at he'
              induction e' using Sym2.ind with
              | _ u v =>
                rw [Sym2.map_mk, ← hpre_eq i] at hmap
                rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hu : u = pre i := φ.injective h1
                  subst hu
                  exact Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr he', h2⟩
                · have hv : v = pre i := φ.injective h2
                  subst hv
                  exact Finset.mem_image.mpr
                    ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr he'.symm, h1⟩
            calc _ ≤ (((inducedFin G C.1).neighborFinset (pre i)).image φ).card :=
                  Finset.card_le_card hsub_nb
              _ ≤ ((inducedFin G C.1).neighborFinset (pre i)).card := Finset.card_image_le
              _ = (inducedFin G C.1).degree (pre i) := rfl
              _ = G.degree (C.1.orderEmbOfFin rfl (pre i)) := hdegF (pre i)
              _ = d := hRdeg _ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          · exact Nat.zero_le d
        have hlow_and_ball : ∀ i, pre i ∈ DefR →
            W.orderEmbOfFin rfl i ∈ Low ∧ Qfn i ⊆ ball2 J (W.orderEmbOfFin rfl i) := by
          intro i hi
          have hs := hQspec i hi
          have hpos : 0 < (FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
              φ l ∈ commonNbr High J₀ (Qfn i))).card := by
            have : (0 : ℝ) < ((FL.filter (fun l => (inducedFin G C.1).Adj l (pre i) ∧
                φ l ∈ commonNbr High J₀ (Qfn i))).card : ℝ) :=
              lt_of_lt_of_le (by positivity) hs.2.2.2.2
            exact_mod_cast this
          obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_filter.mp hl₀ with ⟨_, hadj, hcn⟩
          rcases Finset.mem_filter.mp hcn with ⟨hl₀_hi, hl₀_Q⟩
          have hJadj : J.Adj (φ l₀) (W.orderEmbOfFin rfl i) := by
            rw [← hpre_eq i]; exact φ.toHom.map_rel hadj
          have hw_low : W.orderEmbOfFin rfl i ∈ Low := by
            rcases hJ_low_end _ _ hJadj with h1 | h2
            · exact absurd h1 (Finset.disjoint_left.mp hdisjHL hl₀_hi)
            · exact h2
          refine ⟨hw_low, fun y hy => ?_⟩
          rw [mem_ball2]
          exact ⟨φ l₀, hJadj.symm, hJ₀J (hl₀_Q y hy)⟩
        refine ⟨hW_eq ▸ copyEdges_subset_edgesIn φ, (copyEdges_card φ).trans hCf,
          Qfn, tfn, hti_le_d, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : pre i ∈ DefR
          · exact ⟨(hlow_and_ball i hi).2, (hQspec i hi).2.2.1⟩
          · dsimp only [Qfn]; rw [dite_eq_right hi]; simp
        · intro i hti
          have hi : pre i ∈ DefR := by
            by_contra hno
            dsimp only [tfn] at hti; rw [ite_eq_right hno] at hti; omega
          have hs := hQspec i hi
          refine ⟨(hlow_and_ball i hi).1, Finset.card_pos.mp (by omega), hs.2.2.2.1, ?_⟩
          dsimp only [tfn]; rw [ite_eq_left hi]
        · -- ∑ i, tfn i ≤ f via disjoint stars inside copyEdges φ
          let star (i : Fin W.card) : Finset (Sym2 (Fin N)) :=
            if pre i ∈ DefR then
              ((commonNbr High J₀ (Qfn i)).filter
                (fun x => s(W.orderEmbOfFin rfl i, x) ∈ copyEdges φ)).image
                  (fun x => s(W.orderEmbOfFin rfl i, x))
            else ∅
          have hdisj_s : (↑(Finset.univ : Finset (Fin W.card)) : Set (Fin W.card)).PairwiseDisjoint
              star := by
            intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro e hei hej
            dsimp only [star] at hei hej
            split_ifs at hei with hi
            · split_ifs at hej with hj'
              · rcases Finset.mem_image.mp hei with ⟨x₁, hx₁, rfl⟩
                rcases Finset.mem_image.mp hej with ⟨x₂, hx₂, heq⟩
                have hx₁_hi : x₁ ∈ High := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
                have hw₂_low : W.orderEmbOfFin rfl j ∈ Low := (hlow_and_ball j hj').1
                rcases Sym2.eq_iff.mp heq with ⟨hw, _⟩ | ⟨h1, _⟩
                · exact hij ((W.orderEmbOfFin rfl).injective hw.symm)
                · exact Finset.disjoint_left.mp hdisjHL hx₁_hi (h1 ▸ hw₂_low)
              · simp at hej
            · simp at hei
          have hsub_s : Finset.univ.biUnion star ⊆ copyEdges φ := by
            intro e he
            rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
            dsimp only [star] at hei
            split_ifs at hei with hi
            · rcases Finset.mem_image.mp hei with ⟨x, hx, rfl⟩
              exact (Finset.mem_filter.mp hx).2
            · simp at hei
          have hcard_s : ∀ i : Fin W.card, (star i).card = tfn i := by
            intro i
            dsimp only [star, tfn]
            split_ifs with hi
            · exact Finset.card_image_of_injective _ (fun x₁ x₂ h => by
                rcases Sym2.eq_iff.mp h with ⟨_, hx⟩ | ⟨h1, h2⟩
                · exact hx
                · exact h2.trans h1)
            · simp
          calc ∑ i : Fin W.card, tfn i
              = ∑ i : Fin W.card, (star i).card := Finset.sum_congr rfl fun i _ => (hcard_s i).symm
            _ = (Finset.univ.biUnion star).card := (Finset.card_biUnion hdisj_s).symm
            _ ≤ (copyEdges φ).card := Finset.card_le_card hsub_s
            _ = f := (copyEdges_card φ).trans hCf
        · -- (f : ℝ) / 64 ≤ ∑ i, tfn i
          let defIdx := (Finset.univ : Finset (Fin W.card)).filter (fun i => pre i ∈ DefR)
          have hdef_card : defIdx.card = DefR.card := by
            refine Finset.card_bij (fun i _ => pre i) ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h
              exact (W.orderEmbOfFin rfl).injective ((hpre_eq i₁).symm.trans ((congrArg φ h).trans
                (hpre_eq i₂)))
            · intro r hr
              have hmemW : φ r ∈ W := by
                rw [← hW_eq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
              have hrange : φ r ∈ Set.range (W.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hmemW
              rcases hrange with ⟨i, hi⟩
              have hpre_i : pre i = r := φ.injective ((hpre_eq i).trans hi)
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre_i ▸ hr⟩, hpre_i⟩
          have hf_r : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_bd
          calc (f : ℝ) / 64
              = ((b : ℝ) / 8) * ((d : ℝ) / 8) := by rw [hf_r]; ring
            _ ≤ (DefR.card : ℝ) * ((d : ℝ) / 8) :=
                mul_le_mul_of_nonneg_right htup (by positivity)
            _ = (defIdx.card : ℝ) * ((d : ℝ) / 8) := by rw [hdef_card]
            _ = ∑ _i ∈ defIdx, ((d : ℝ) / 8) := by simp
            _ ≤ ∑ i ∈ defIdx, (tfn i : ℝ) :=
                Finset.sum_le_sum fun i hi => hti_ge i (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i : Fin W.card, (tfn i : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      rw [hfib_eq, hS_eq_E]
      linarith
    have hsum_bt : ((badTypes e₀).card : ℝ) ≤ ∑ W ∈ Wset, ((fiberW W).card : ℝ) := by
      have hnat : (badTypes e₀).card ≤ ∑ W ∈ Wset, (fiberW W).card :=
        (Finset.card_le_card hcover_W).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    calc ((badTypes e₀).card : ℝ)
        ≤ ∑ W ∈ Wset, ((fiberW W).card : ℝ) := hsum_bt
      _ ≤ ∑ _W ∈ Wset, _ := Finset.sum_le_sum hfiber_le
      _ = (Wset.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((4 * D) ^ (k - 1) : ℕ) : ℝ) * _ :=
          mul_le_mul_of_nonneg_right hWset_card (by positivity)
      _ ≤ (𝒞.card : ℝ) / (16 * M * (d : ℝ)) := hstrip_num
  -- Double counting over C ∈ 𝒞 and e₀ ∈ J.edgeFinset
  have hdouble : ∑ C ∈ 𝒞, (badSupp C).card = ∑ e₀ ∈ J.edgeFinset, (badTypes e₀).card := by
    simp only [badSupp, badTypes, Finset.card_filter]
    exact Finset.sum_comm
  have hJedge_le : (J.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
    have h1 : J.edgeFinset.card ≤ H.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hJH)
    exact (Nat.cast_le.mpr h1).trans hm_le
  have hsum_le : ∑ C ∈ 𝒞, ((badSupp C).card : ℝ) ≤
      (𝒞.card : ℝ) * ((G.edgeSet.ncard : ℝ) / 16) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    calc ∑ C ∈ 𝒞, ((badSupp C).card : ℝ)
        = ∑ e₀ ∈ J.edgeFinset, ((badTypes e₀).card : ℝ) := by exact_mod_cast hdouble
      _ ≤ ∑ _e₀ ∈ J.edgeFinset, ((𝒞.card : ℝ) / (16 * M * (d : ℝ))) :=
          Finset.sum_le_sum hper_edge
      _ = (J.edgeFinset.card : ℝ) * ((𝒞.card : ℝ) / (16 * M * (d : ℝ))) := by
          simp [nsmul_eq_mul]
      _ ≤ (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) * ((𝒞.card : ℝ) / (16 * M * (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hJedge_le (by positivity)
      _ = (𝒞.card : ℝ) * ((G.edgeSet.ncard : ℝ) / 16) := by
          field_simp [hM.ne', hd_pos.ne']
  by_contra hnone
  push Not at hnone
  have hgt : (𝒞.card : ℝ) * ((G.edgeSet.ncard : ℝ) / 16) < ∑ C ∈ 𝒞, ((badSupp C).card : ℝ) := by
    calc (𝒞.card : ℝ) * ((G.edgeSet.ncard : ℝ) / 16)
        = ∑ _C ∈ 𝒞, ((G.edgeSet.ncard : ℝ) / 16) := by simp [nsmul_eq_mul]
      _ < ∑ C ∈ 𝒞, ((badSupp C).card : ℝ) := Finset.sum_lt_sum_of_nonempty h𝒞ne hnone
  linarith

/- ### Section 4: Excluding Block-Rich Copies via First LLL (`ω₁`) -/

/-- Block-rich LLL avoidance: marks a subset of blocks `blocks₁ ⊕ blocks₂` so that every
repeat-good copy of `F` in `J₁` using at least `θ * f` edges of `K` hits a marked block,
while the total target capacity of marked blocks is at most `e_G / 16`. -/
private lemma block_rich_lll_avoidance {k N d b f D ℓ₁ ℓ₂ e_G : ℕ}
    {B M L_val θ ρ₁ ρ₂ p_blk : ℝ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (hFconn : F.Connected)
    (hFedges : F.edgeSet.ncard = f)
    (J₁ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj] (hJ₁D : ∀ x, J₁.degree x ≤ D)
    (blocks₁ blocks₂ : List (RectBlock N))
    (hblk1_sz : ∀ blk ∈ blocks₁, blk.edges.card ≤ ℓ₂ ^ 2)
    (hblk2_sz : ∀ blk ∈ blocks₂, blk.edges.card ≤ ℓ₂ ^ 2)
    (hdisj_all :
      let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
      let blkOf : ι → RectBlock N := fun i =>
        match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
      ∀ i₁ i₂ : ι, i₁ ≠ i₂ → Disjoint (blkOf i₁).edges (blkOf i₂).edges)
    (hblocks1_card : (blocks₁.length : ℝ) * (2 * B * L_val * (ℓ₁ : ℝ)) ≤
      2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)))
    (hblocks2_card : (blocks₂.length : ℝ) * (2 * B * L_val * (ℓ₂ : ℝ)) ≤
      2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₂ * (ℓ₂ : ℝ)))
    (hp0 : 0 ≤ p_blk) (hp1 : p_blk ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L_val)
    (hcap_bound :
      2 * p_blk *
        (2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)) +
         2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₂ * (ℓ₂ : ℝ))) ≤
        (e_G : ℝ) / 16)
    (hprob_exp : 16 * (b : ℝ) * Real.log (D : ℝ) ≤ p_blk * (θ * (f : ℝ) / 2))
    (hcount_blk : ((f * ℓ₂ ^ 2 * (2 * D ^ (k - 2)) : ℕ) : ℝ) ≤
      Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)))
    (hq_half : Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ)) ≤ 1 / 4)
    (hdep_exp : 2 * (f : ℝ) * Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ)) ≤ 1)
    (h8b : 1 ≤ 8 * (b : ℝ) * Real.log (D : ℝ)) :
    let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
    let blkOf : ι → RectBlock N := fun i =>
      match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
    let capOf : ι → ℝ := fun i =>
      match i with | Sum.inl _ => 2 * B * L_val * (ℓ₁ : ℝ) | Sum.inr _ => 2 * B * L_val * (ℓ₂ : ℝ)
    ∃ ω : ι → Bool,
      (∀ φ : F.Copy J₁,
        θ * (f : ℝ) ≤ (((copyEdges φ).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges)).card : ℝ) →
        (((copyEdges φ).filter (fun e =>
          ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card)).card : ℝ) <
          θ * (f : ℝ) / 2 →
        ∃ i : ι, ω i = true ∧ ∃ e ∈ copyEdges φ, e ∈ (blkOf i).edges) ∧
      (∑ i : ι, if ω i = true then capOf i else 0) ≤ (e_G : ℝ) / 16 := by
  classical
  intro ι blkOf capOf
  let P : ProdDist ι (fun _ => Bool) := bernoulliDist (fun _ => p_blk) (fun _ => hp0) (fun _ => hp1)
  let isRich (φ : F.Copy J₁) : Prop :=
    θ * (f : ℝ) ≤ (((copyEdges φ).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges)).card : ℝ) ∧
    (((copyEdges φ).filter (fun e =>
      ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card)).card : ℝ) <
      θ * (f : ℝ) / 2
  let κ := { φ : F.Copy J₁ // isRich φ }
  have hfin_copy : Finite (F.Copy J₁) :=
    Finite.of_injective (fun φ : F.Copy J₁ => (φ : Fin k → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let _ : Fintype κ := Fintype.ofFinite κ
  let S : κ → Finset ι := fun φ =>
    Finset.univ.filter (fun i => ∃ e ∈ copyEdges φ.1, e ∈ (blkOf i).edges)
  let A : κ → (ι → Bool) → Prop := fun φ ω => ∀ i ∈ S φ, ω i = false
  have hdep : ∀ φ : κ, DependsOn (S φ) (A φ) := by
    intro φ ω₁ ω₂ h
    apply propext
    exact ⟨fun ha i hi => by rw [← h i hi]; exact ha i hi,
           fun ha i hi => by rw [h i hi]; exact ha i hi⟩
  -- Lower bound on |S φ| ≥ θ * f / 2 for every rich repeat-good copy φ
  have hS_ge : ∀ φ : κ, θ * (f : ℝ) / 2 ≤ ((S φ).card : ℝ) := by
    intro φ
    let K_e := (copyEdges φ.1).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges)
    let R_e := (copyEdges φ.1).filter (fun e =>
      ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ.1) ∩ (blkOf i).edges).card)
    let U_e := K_e \ R_e
    have hU_ge : θ * (f : ℝ) / 2 ≤ (U_e.card : ℝ) := by
      have h1 : K_e.card ≤ U_e.card + R_e.card := by
        have hsub : K_e ⊆ U_e ∪ R_e := fun e he => by
          by_cases hR : e ∈ R_e
          · exact Finset.mem_union_right _ hR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hR⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1r : (K_e.card : ℝ) ≤ (U_e.card : ℝ) + (R_e.card : ℝ) := by exact_mod_cast h1
      linarith [φ.2.1, φ.2.2]
    have hU_le_S : U_e.card ≤ (S φ).card := by
      by_cases hUemp : U_e = ∅
      · rw [hUemp, Finset.card_empty]; exact Nat.zero_le _
      · rcases Finset.nonempty_iff_ne_empty.mpr hUemp with ⟨e_def, he_def⟩
        have hex : ∀ e ∈ U_e, ∃ i ∈ S φ, e ∈ (blkOf i).edges := by
          intro e he
          rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1 with ⟨heC, i, hei⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heC, hei⟩, hei⟩
        choose fi hfi_S hfi_mem using hex
        let i_def : ι := fi e_def he_def
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ U_e then fi e h else i_def)
          (fun e he => by
            simp only [Finset.mem_coe] at he ⊢
            rw [dite_eq_left he]; exact hfi_S e he) ?_
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe] at he₁ he₂
        dsimp only at heq
        rw [dite_eq_left he₁, dite_eq_left he₂] at heq
        by_contra hne
        have he₁C : e₁ ∈ copyEdges φ.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₁).1).1
        have he₂C : e₂ ∈ copyEdges φ.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₂).1).1
        have hsub2 : ({e₁, e₂} : Finset (Sym2 (Fin N))) ⊆
            (copyEdges φ.1) ∩ (blkOf (fi e₁ he₁)).edges := by
          intro e he
          rcases Finset.mem_insert.mp he with he1 | he2
          · rw [he1]; exact Finset.mem_inter.mpr ⟨he₁C, hfi_mem e₁ he₁⟩
          · rw [Finset.mem_singleton.mp he2]
            exact Finset.mem_inter.mpr ⟨he₂C, heq ▸ hfi_mem e₂ he₂⟩
        have hcard2 : 2 ≤ ((copyEdges φ.1) ∩ (blkOf (fi e₁ he₁)).edges).card := by
          calc 2 = ({e₁, e₂} : Finset (Sym2 (Fin N))).card := (Finset.card_pair hne).symm
            _ ≤ ((copyEdges φ.1) ∩ (blkOf (fi e₁ he₁)).edges).card := Finset.card_le_card hsub2
        have he₁R : e₁ ∈ R_e := Finset.mem_filter.mpr ⟨he₁C, fi e₁ he₁, hfi_mem e₁ he₁, hcard2⟩
        exact (Finset.mem_sdiff.mp he₁).2 he₁R
    exact hU_ge.trans (Nat.cast_le.mpr hU_le_S)
  -- Upper bound on |S φ| ≤ f using pairwise edge-disjointness of blocks
  have hS_le : ∀ φ : κ, (S φ).card ≤ f := by
    intro φ
    by_cases hSemp : S φ = ∅
    · rw [hSemp, Finset.card_empty]; exact Nat.zero_le _
    · rcases Finset.nonempty_iff_ne_empty.mpr hSemp with ⟨i_def, hi_def⟩
      have hex : ∀ i ∈ S φ, ∃ e ∈ copyEdges φ.1, e ∈ (blkOf i).edges := fun i hi =>
        (Finset.mem_filter.mp hi).2
      choose fe hfe_C hfe_blk using hex
      let e_def : Sym2 (Fin N) := fe i_def hi_def
      have hle_ce : (S φ).card ≤ (copyEdges φ.1).card := by
        refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ S φ then fe i h else e_def)
          (fun i hi => by
            simp only [Finset.mem_coe] at hi ⊢
            rw [dite_eq_left hi]; exact hfe_C i hi) ?_
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe] at hi₁ hi₂
        dsimp only at heq
        rw [dite_eq_left hi₁, dite_eq_left hi₂] at heq
        by_contra hne
        have hdisj := hdisj_all i₁ i₂ hne
        exact Finset.disjoint_left.mp hdisj (hfe_blk i₁ hi₁) (heq ▸ hfe_blk i₂ hi₂)
      have hce : (copyEdges φ.1).card = f := (copyEdges_card φ.1).trans hFedges
      omega
  -- Probability bound for A φ
  have hprobA : ∀ φ : κ, prob P (A φ) ≤ Real.exp (-16 * (b : ℝ) * Real.log (D : ℝ)) := by
    intro φ
    have hbf : prob P (A φ) = (1 - p_blk) ^ (S φ).card := by
      have h := prob_bernoulli_all_false (fun _ : ι => p_blk) (fun _ => hp0) (fun _ => hp1) (S φ)
      simpa [P, A] using h
    rw [hbf]
    calc (1 - p_blk) ^ (S φ).card
        ≤ (Real.exp (-p_blk)) ^ (S φ).card :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p_blk) _
      _ = Real.exp (-p_blk * ((S φ).card : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-p_blk * (θ * (f : ℝ) / 2)) := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_left (hS_ge φ) hp0
          linarith
      _ ≤ Real.exp (-16 * (b : ℝ) * Real.log (D : ℝ)) := by
          apply Real.exp_le_exp.mpr; linarith
  -- Per-block count of copies φ with i₀ ∈ S φ
  have hdeg_i : ∀ i₀ : ι,
      (Finset.univ.filter (fun φ : κ => i₀ ∈ S φ)).card ≤ f * ℓ₂ ^ 2 * (2 * D ^ (k - 2)) := by
    intro i₀
    let blk := blkOf i₀
    have hblk_card : blk.edges.card ≤ ℓ₂ ^ 2 := by
      cases i₀ with
      | inl j => exact hblk1_sz _ (List.getElem_mem j.2)
      | inr j => exact hblk2_sz _ (List.getElem_mem j.2)
    have hcover : Finset.univ.filter (fun φ : κ => i₀ ∈ S φ) ⊆
        F.edgeFinset.biUnion (fun eF =>
          blk.edges.biUnion (fun eH =>
            Finset.univ.filter (fun φ : κ => Sym2.map φ.1 eF = eH))) := by
      intro φ hφ
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).2).2 with ⟨eH, heH_copy, heH_blk⟩
      rcases Finset.mem_image.mp heH_copy with ⟨eF, heF, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨eF, heF,
        Finset.mem_biUnion.mpr ⟨Sym2.map φ.1 eF, heH_blk,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hpair_le : ∀ eF ∈ F.edgeFinset, ∀ eH ∈ blk.edges,
        (Finset.univ.filter (fun φ : κ => Sym2.map φ.1 eF = eH)).card ≤ 2 * D ^ (k - 2) := by
      intro eF heF eH _
      induction eF using Sym2.ind with
      | _ u₀ v₀ =>
        induction eH using Sym2.ind with
        | _ x₀ y₀ =>
          have huv : F.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp heF
          let T := { φ : F.Copy J₁ // s(φ u₀, φ v₀) = s(x₀, y₀) }
          have hfinT : Finite T := Subtype.finite
          let _ : Fintype T := Fintype.ofFinite T
          have hinj : Function.Injective
              (fun φ : { φ : κ // Sym2.map φ.1 s(u₀, v₀) = s(x₀, y₀) } =>
                (⟨φ.1.1, by simpa using φ.2⟩ : T)) := by
            intro a b h
            have h1 : a.1.1 = b.1.1 := Subtype.mk.inj h
            exact Subtype.ext (Subtype.ext h1)
          have h1 : (Finset.univ.filter (fun φ : κ => Sym2.map φ.1 s(u₀, v₀) = s(x₀, y₀))).card ≤
              Nat.card T := by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
            exact Fintype.card_le_of_injective _ hinj
          exact h1.trans (card_copy_fixing_sym2_edge_le F J₁ hFconn D hJ₁D u₀ v₀ huv x₀ y₀)
    calc (Finset.univ.filter (fun φ : κ => i₀ ∈ S φ)).card
        ≤ (F.edgeFinset.biUnion (fun eF =>
            blk.edges.biUnion (fun eH =>
              Finset.univ.filter (fun φ : κ => Sym2.map φ.1 eF = eH)))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ eF ∈ F.edgeFinset, (blk.edges.biUnion (fun eH =>
            Finset.univ.filter (fun φ : κ => Sym2.map φ.1 eF = eH))).card := Finset.card_biUnion_le
      _ ≤ ∑ eF ∈ F.edgeFinset, ∑ eH ∈ blk.edges,
            (Finset.univ.filter (fun φ : κ => Sym2.map φ.1 eF = eH)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _eF ∈ F.edgeFinset, ∑ _eH ∈ blk.edges, (2 * D ^ (k - 2)) :=
          Finset.sum_le_sum fun eF heF => Finset.sum_le_sum fun eH heH => hpair_le eF heF eH heH
      _ = F.edgeFinset.card * (blk.edges.card * (2 * D ^ (k - 2))) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ f * (ℓ₂ ^ 2 * (2 * D ^ (k - 2))) := by
          have hFe : F.edgeFinset.card = f := by
            rw [← hFedges, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          rw [hFe]
          exact Nat.mul_le_mul_left f (Nat.mul_le_mul_right _ hblk_card)
      _ = f * ℓ₂ ^ 2 * (2 * D ^ (k - 2)) := by ring
  -- LLL weights x_φ = exp(-8 * b * log D)
  let xval : ℝ := Real.exp (-8 * (b : ℝ) * Real.log (D : ℝ))
  let qval : ℝ := Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ))
  have hx0 : 0 < xval := Real.exp_pos _
  have hx1 : xval < 1 := by
    dsimp [xval]
    rw [Real.exp_lt_one_iff]
    linarith
  have hvar : ∀ i₀ : ι, ∑ _φ ∈ Finset.univ.filter (fun φ : κ => i₀ ∈ S φ), xval ≤ qval := by
    intro i₀
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdeg_r : ((Finset.univ.filter (fun φ : κ => i₀ ∈ S φ)).card : ℝ) ≤
        Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)) :=
      (Nat.cast_le.mpr (hdeg_i i₀)).trans hcount_blk
    calc ((Finset.univ.filter (fun φ : κ => i₀ ∈ S φ)).card : ℝ) * xval
        ≤ Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)) *
            Real.exp (-8 * (b : ℝ) * Real.log (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hdeg_r hx0.le
      _ = qval := by
          dsimp [qval]; rw [← Real.exp_add]; congr 1; ring
  have hlll : ∀ φ : κ, prob P (A φ) ≤
      xval * ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval) := by
    intro φ
    have hfac := cond_lll_exp_factor S (fun _ => xval) (fun _ => hx0.le) (S φ)
      (by linarith : qval ≤ 1 / 2) (fun i _ => hvar i)
    have hsub_prod :
        ∏ _ψ ∈ Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval)⁻¹ ≤
        ∏ _ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint (S φ) (S ψ)), (1 - xval)⁻¹ := by
      rw [Finset.prod_const, Finset.prod_const]
      have hge1 : 1 ≤ (1 - xval)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
      refine pow_le_pow_right₀ hge1 (Finset.card_le_card fun ψ hψ => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.2⟩
    have hprod_pos : 0 < ∏ ψ ∈ Finset.univ.filter
        (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval) :=
      Finset.prod_pos fun _ _ => by linarith
    have hprod_ge : Real.exp (-(2 * qval * ((S φ).card : ℝ))) ≤
        ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval) := by
      have hinv_le : (∏ ψ ∈ Finset.univ.filter
          (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval))⁻¹ ≤
          Real.exp (2 * qval * ((S φ).card : ℝ)) := by
        rw [← Finset.prod_inv_distrib]
        exact hsub_prod.trans hfac
      rw [Real.exp_neg]
      exact (inv_le_comm₀ hprod_pos (Real.exp_pos _)).mp hinv_le
    have hexp_le : 2 * qval * ((S φ).card : ℝ) ≤ 1 := by
      have hSc : ((S φ).card : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr (hS_le φ)
      calc 2 * qval * ((S φ).card : ℝ)
          ≤ 2 * qval * (f : ℝ) := mul_le_mul_of_nonneg_left hSc (by positivity)
        _ = 2 * (f : ℝ) * qval := by ring
        _ ≤ 1 := hdep_exp
    calc prob P (A φ)
        ≤ Real.exp (-16 * (b : ℝ) * Real.log (D : ℝ)) := hprobA φ
      _ = xval * Real.exp (-8 * (b : ℝ) * Real.log (D : ℝ)) := by
          dsimp [xval]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ xval * Real.exp (-(2 * qval * ((S φ).card : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx0.le
          linarith
      _ ≤ xval * ∏ ψ ∈ Finset.univ.filter
            (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S φ) (S ψ)), (1 - xval) :=
          mul_le_mul_of_nonneg_left hprod_ge hx0.le
  -- Apply cond_lll_exists_le for linear cost capOf
  have hcap_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ capOf i := fun i _ => by
    cases i <;> dsimp [capOf] <;> positivity
  have hB_dep : ∀ i ∈ (Finset.univ : Finset ι),
      DependsOn ({i} : Finset ι) (fun ω : ι → Bool => ω i = true) :=
    fun i _ ω₁ ω₂ h => by
      dsimp only
      rw [h i (Finset.mem_singleton_self i)]
  rcases cond_lll_exists_le P A S hdep (fun _ => xval) (fun _ => hx0) (fun _ => hx1) hlll
      Finset.univ capOf hcap_nn (fun i ω => ω i = true) (fun i => {i}) hB_dep with
    ⟨ω, havoid, hcost⟩
  refine ⟨ω, ?_, ?_⟩
  · intro φ h1 h2
    have hna := havoid ⟨φ, h1, h2⟩
    dsimp [A] at hna
    push Not at hna
    rcases hna with ⟨i, hiS, hne_false⟩
    have htrue : ω i = true := by cases h : ω i <;> simp_all
    exact ⟨i, htrue, (Finset.mem_filter.mp hiS).2⟩
  · have hfac_single : ∀ i : ι,
        ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint ({i} : Finset ι) (S ψ)),
          (1 - xval)⁻¹ ≤ 2 := by
      intro i
      have hf := cond_lll_exp_factor S (fun _ => xval) (fun _ => hx0.le) ({i} : Finset ι)
        (by linarith : qval ≤ 1 / 2) (fun j _ => hvar j)
      have hcard1 : (({i} : Finset ι).card : ℝ) = 1 := by simp
      rw [hcard1, mul_one] at hf
      have hexp2 : Real.exp (2 * qval) ≤ 2 := by
        have h1 : 2 * qval ≤ 1 / 2 := by linarith [hq_half]
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [this]
          linarith [Real.exp_one_lt_d9]
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr h1).trans hle2
      exact hf.trans hexp2
    have hprob_single : ∀ i : ι, prob P (fun ω : ι → Bool => ω i = true) = p_blk := fun i =>
      prob_bernoulli_single (fun _ : ι => p_blk) (fun _ => hp0) (fun _ => hp1) i
    have hsum_cap : ∑ i : ι, capOf i ≤
        2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)) +
        2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₂ * (ℓ₂ : ℝ)) := by
      dsimp [ι, capOf]
      rw [Fintype.sum_sum_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [hblocks1_card, hblocks2_card]
    calc (∑ i : ι, if ω i = true then capOf i else 0)
        ≤ ∑ i : ι, capOf i * prob P (fun ω : ι → Bool => ω i = true) *
            ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint ({i} : Finset ι) (S ψ)),
              (1 - xval)⁻¹ := hcost
      _ ≤ ∑ i : ι, capOf i * p_blk * 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hprob_single i]
          exact mul_le_mul_of_nonneg_left (hfac_single i)
            (mul_nonneg (hcap_nn i (Finset.mem_univ _)) hp0)
      _ = 2 * p_blk * ∑ i : ι, capOf i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * p_blk *
            (2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)) +
             2 * B * L_val * (M * (d : ℝ) * (e_G : ℝ)) / (ρ₂ * (ℓ₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_cap (by positivity)
      _ ≤ (e_G : ℝ) / 16 := hcap_bound

/- ### Section 5: Adaptive Sample, Dominating-Set Connection, and Seed Extraction -/

/-- Along any walk whose endpoints have different Boolean colors, there is an adjacent pair
with color `true` followed by color `false`. -/
private lemma walk_exists_adj_true_false {V : Type*} {F : SimpleGraph V}
    (col : V → Bool) {u v : V} (p : F.Walk u v) (hu : col u = true) (hv : col v = false) :
    ∃ x y : V, F.Adj x y ∧ col x = true ∧ col y = false := by
  induction p with
  | nil => exact absurd (hu.symm.trans hv) (by decide)
  | @cons a b c hab p' ih =>
    cases hb : col b
    · exact ⟨a, b, hab, hu, hb⟩
    · exact ih hb hv

/-- Connecting a nonempty dominating set `W₀` inside a connected graph `F` by adding at most
`2 * (|W₀| - 1)` vertices so that `inducedFin F Z` is connected and `Z.card ≤ 3 * W₀.card`. -/
private lemma connect_dominating_set {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hFconn : F.Connected) (W₀ : Finset (Fin k)) (hW₀ne : W₀.Nonempty)
    (hdom : ∀ v : Fin k, v ∈ W₀ ∨ ∃ w ∈ W₀, F.Adj v w) :
    ∃ Z : Finset (Fin k), W₀ ⊆ Z ∧ (inducedFin F Z).Connected ∧ Z.card ≤ 3 * W₀.card := by
  classical
  -- Step lemma: if S ⊇ W₀ has > 1 connected components in inducedFin F S, add ≤ 2 vertices
  -- to strictly reduce the number of connected components.
  have hstep : ∀ S : Finset (Fin k), W₀ ⊆ S →
      1 < Fintype.card (inducedFin F S).ConnectedComponent →
      ∃ S' : Finset (Fin k), S ⊆ S' ∧ S'.card ≤ S.card + 2 ∧
        Fintype.card (inducedFin F S').ConnectedComponent <
          Fintype.card (inducedFin F S).ConnectedComponent := by
    intro S hW₀S hgt1
    obtain ⟨c₁, c₂, hcne⟩ := Fintype.exists_pair_of_one_lt_card hgt1
    obtain ⟨a, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨b, rfl⟩ := Quot.exists_rep c₂
    have hnotreach : ¬(inducedFin F S).Reachable a b := fun hr =>
      hcne (SimpleGraph.ConnectedComponent.sound hr)
    let C_a : Finset (Fin k) :=
      (Finset.univ.filter (fun i : Fin S.card => (inducedFin F S).Reachable a i)).image
        (S.orderEmbOfFin rfl)
    have hC_a_sub : C_a ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    let u₀ : Fin k := S.orderEmbOfFin rfl a
    let v₀ : Fin k := S.orderEmbOfFin rfl b
    have hu₀ : u₀ ∈ C_a := Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩, rfl⟩
    let col : Fin k → Bool := fun x => decide (x ∈ C_a ∨ ∃ y ∈ C_a, F.Adj x y)
    have hcol_u₀ : col u₀ = true := by simp [col, hu₀]
    have hcol_v₀ : col v₀ = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      simp only [col, decide_eq_true_eq] at htrue
      rcases htrue with hvC | ⟨y, hyC, hadj⟩
      · rcases Finset.mem_image.mp hvC with ⟨i, hi, hiv⟩
        have hib : i = b := (S.orderEmbOfFin rfl).injective hiv
        exact hnotreach (hib ▸ (Finset.mem_filter.mp hi).2)
      · rcases Finset.mem_image.mp hyC with ⟨i, hi, rfl⟩
        have hri : (inducedFin F S).Reachable a i := (Finset.mem_filter.mp hi).2
        have hadj' : (inducedFin F S).Adj i b := hadj.symm
        exact hnotreach (hri.trans hadj'.reachable)
    rcases hFconn u₀ v₀ with ⟨p⟩
    rcases walk_exists_adj_true_false col p hcol_u₀ hcol_v₀ with ⟨x₁, x₂, hx₁₂, hcx₁, hcx₂⟩
    have hx₁_spec : x₁ ∈ C_a ∨ ∃ y₁ ∈ C_a, F.Adj x₁ y₁ := by
      simpa [col] using hcx₁
    have hx₂_not : ¬(x₂ ∈ C_a ∨ ∃ y ∈ C_a, F.Adj x₂ y) := by
      intro h; exact absurd (by simp [col, h] : col x₂ = true) (by rw [hcx₂]; decide)
    -- Find a vertex y₁ ∈ C_a equal or adjacent to x₁, and y₂ ∈ S \ C_a equal or adjacent to x₂
    have hy₁_ex : ∃ y₁ ∈ C_a, y₁ = x₁ ∨ F.Adj x₁ y₁ := by
      rcases hx₁_spec with h | ⟨y₁, hy₁, hadj⟩
      · exact ⟨x₁, h, Or.inl rfl⟩
      · exact ⟨y₁, hy₁, Or.inr hadj⟩
    have hy₂_ex : ∃ y₂ ∈ S, y₂ ∉ C_a ∧ (y₂ = x₂ ∨ F.Adj x₂ y₂) := by
      rcases hdom x₂ with hx₂W | ⟨y₂, hy₂W, hadj⟩
      · exact ⟨x₂, hW₀S hx₂W, fun h => hx₂_not (Or.inl h), Or.inl rfl⟩
      · exact ⟨y₂, hW₀S hy₂W, fun h => hx₂_not (Or.inr ⟨y₂, h, hadj⟩), Or.inr hadj⟩
    rcases hy₁_ex with ⟨y₁, hy₁C, hy₁_rel⟩
    rcases hy₂_ex with ⟨y₂, hy₂S, hy₂_notC, hy₂_rel⟩
    let S' : Finset (Fin k) := S ∪ {x₁, x₂}
    have hSS' : S ⊆ S' := Finset.subset_union_left
    have hcardS' : S'.card ≤ S.card + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_two) _)
    -- Map Fin S.card into Fin S'.card via orderEmbOfFin
    have himg : ∀ i : Fin S.card, ∃ j : Fin S'.card,
        S'.orderEmbOfFin rfl j = S.orderEmbOfFin rfl i := by
      intro i
      have hm : S.orderEmbOfFin rfl i ∈ Set.range (S'.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hSS' (Finset.orderEmbOfFin_mem S rfl i)
      exact hm
    choose emb hemb using himg
    let hom : inducedFin F S →g inducedFin F S' :=
      { toFun := emb
        map_rel' := fun {i₁ i₂} h => by
          show F.Adj (S'.orderEmbOfFin rfl (emb i₁)) (S'.orderEmbOfFin rfl (emb i₂))
          rw [hemb i₁, hemb i₂]; exact h }
    let g := SimpleGraph.ConnectedComponent.map hom
    -- Helper: index of any vertex in S'
    have hidxS' : ∀ v ∈ S', ∃ j : Fin S'.card, S'.orderEmbOfFin rfl j = v := by
      intro v hv
      have hm : v ∈ Set.range (S'.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      exact hm
    have hidxS : ∀ v ∈ S, ∃ i : Fin S.card, S.orderEmbOfFin rfl i = v := by
      intro v hv
      have hm : v ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      exact hm
    -- g is surjective: every j : Fin S'.card is reachable from some emb i
    have hsurj : Function.Surjective g := by
      intro c'
      obtain ⟨j, rfl⟩ := Quot.exists_rep c'
      have hjmem : S'.orderEmbOfFin rfl j ∈ S' := Finset.orderEmbOfFin_mem S' rfl j
      rcases Finset.mem_union.mp hjmem with hjS | hj12
      · rcases hidxS _ hjS with ⟨i, hi⟩
        have hji : emb i = j := (S'.orderEmbOfFin rfl).injective ((hemb i).trans hi)
        exact ⟨(inducedFin F S).connectedComponentMk i, by simp [g, hom, hji]; rfl⟩
      · have hreach_S : ∀ v ∈ S, v = S'.orderEmbOfFin rfl j ∨ F.Adj (S'.orderEmbOfFin rfl j) v →
            ∃ c, g c = (inducedFin F S').connectedComponentMk j := by
          intro v hv hrel
          rcases hidxS v hv with ⟨i, hi⟩
          refine ⟨(inducedFin F S).connectedComponentMk i, ?_⟩
          apply SimpleGraph.ConnectedComponent.sound
          rcases hrel with heqv | hadjv
          · have hji : emb i = j :=
              (S'.orderEmbOfFin rfl).injective ((hemb i).trans (hi.trans heqv))
            dsimp [hom]; rw [hji]
          · have hadj' : (inducedFin F S').Adj (emb i) j := by
              show F.Adj (S'.orderEmbOfFin rfl (emb i)) (S'.orderEmbOfFin rfl j)
              rw [hemb i, hi]; exact hadjv.symm
            exact hadj'.reachable
        rcases Finset.mem_insert.mp hj12 with hjx1 | hjx2
        · exact hreach_S y₁ (hC_a_sub hy₁C) (hjx1 ▸ hy₁_rel)
        · have hj2 := Finset.mem_singleton.mp hjx2
          exact hreach_S y₂ hy₂S (hj2 ▸ hy₂_rel)
    -- g is not injective: y₁ and y₂ lie in different components of S, same component of S'
    have hnotinj : ¬Function.Injective g := by
      intro hinj
      rcases hidxS y₁ (hC_a_sub hy₁C) with ⟨i₁, hi₁⟩
      rcases hidxS y₂ hy₂S with ⟨i₂, hi₂⟩
      rcases hidxS' x₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) with ⟨jx₁, hjx₁⟩
      rcases hidxS' x₂ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨jx₂, hjx₂⟩
      have hr1 : (inducedFin F S').Reachable (emb i₁) jx₁ := by
        rcases hy₁_rel with heq | hadj
        · have : emb i₁ = jx₁ :=
            (S'.orderEmbOfFin rfl).injective ((hemb i₁).trans (hi₁.trans (heq.trans hjx₁.symm)))
          rw [this]
        · have ha' : (inducedFin F S').Adj (emb i₁) jx₁ := by
            show F.Adj (S'.orderEmbOfFin rfl (emb i₁)) (S'.orderEmbOfFin rfl jx₁)
            rw [hemb i₁, hi₁, hjx₁]; exact hadj.symm
          exact ha'.reachable
      have hr12 : (inducedFin F S').Reachable jx₁ jx₂ := by
        have ha' : (inducedFin F S').Adj jx₁ jx₂ := by
          show F.Adj (S'.orderEmbOfFin rfl jx₁) (S'.orderEmbOfFin rfl jx₂)
          rw [hjx₁, hjx₂]; exact hx₁₂
        exact ha'.reachable
      have hr2 : (inducedFin F S').Reachable jx₂ (emb i₂) := by
        rcases hy₂_rel with heq | hadj
        · have : jx₂ = emb i₂ :=
            (S'.orderEmbOfFin rfl).injective
              (hjx₂.trans (heq.symm.trans (hi₂.symm.trans (hemb i₂).symm)))
          rw [this]
        · have ha' : (inducedFin F S').Adj jx₂ (emb i₂) := by
            show F.Adj (S'.orderEmbOfFin rfl jx₂) (S'.orderEmbOfFin rfl (emb i₂))
            rw [hjx₂, hemb i₂, hi₂]; exact hadj
          exact ha'.reachable
      have hsame : g ((inducedFin F S).connectedComponentMk i₁) =
          g ((inducedFin F S).connectedComponentMk i₂) :=
        SimpleGraph.ConnectedComponent.sound (hr1.trans (hr12.trans hr2))
      have heq_c := hinj hsame
      have hreach12 : (inducedFin F S).Reachable i₁ i₂ :=
        SimpleGraph.ConnectedComponent.exact heq_c
      rcases Finset.mem_image.mp hy₁C with ⟨i₁', hi₁'f, hi₁'eq⟩
      have hi₁_eq : i₁' = i₁ := (S.orderEmbOfFin rfl).injective (hi₁'eq.trans hi₁.symm)
      have hreach_a2 : (inducedFin F S).Reachable a i₂ :=
        (hi₁_eq ▸ (Finset.mem_filter.mp hi₁'f).2).trans hreach12
      have hy₂C : y₂ ∈ C_a := Finset.mem_image.mpr
        ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_a2⟩, hi₂⟩
      exact hy₂_notC hy₂C
    have hlt : Fintype.card (inducedFin F S').ConnectedComponent <
        Fintype.card (inducedFin F S).ConnectedComponent := by
      have hle := Fintype.card_le_of_surjective g hsurj
      refine lt_of_le_of_ne hle fun heq => hnotinj ?_
      exact (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, heq.symm⟩ |>.1
    exact ⟨S', hSS', hcardS', hlt⟩
  -- Strong induction on the component count m = Fintype.card (inducedFin F S).ConnectedComponent
  have hind : ∀ m : ℕ, ∀ S : Finset (Fin k), W₀ ⊆ S →
      Fintype.card (inducedFin F S).ConnectedComponent = m →
      ∃ Z : Finset (Fin k), S ⊆ Z ∧ (inducedFin F Z).Connected ∧ Z.card ≤ S.card + 2 * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hW₀S hm
      by_cases hle1 : m ≤ 1
      · refine ⟨S, Finset.Subset.refl _, ?_, by omega⟩
        have hSne : S.Nonempty := hW₀ne.mono hW₀S
        have hfin_ne : Nonempty (Fin S.card) := ⟨⟨0, Finset.card_pos.mpr hSne⟩⟩
        refine ⟨fun u v => ?_⟩
        have hsub : Subsingleton (inducedFin F S).ConnectedComponent :=
          Fintype.card_le_one_iff_subsingleton.mp (hm ▸ hle1)
        exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
      · have hgt1 : 1 < Fintype.card (inducedFin F S).ConnectedComponent := by omega
        rcases hstep S hW₀S hgt1 with ⟨S', hSS', hcardS', hlt⟩
        rcases ih _ (hm ▸ hlt) S' (hW₀S.trans hSS') rfl with ⟨Z, hS'Z, hZconn, hZcard⟩
        refine ⟨Z, hSS'.trans hS'Z, hZconn, ?_⟩
        have hltm : Fintype.card (inducedFin F S').ConnectedComponent + 1 ≤ m := by omega
        omega
  have hcomp_le : Fintype.card (inducedFin F W₀).ConnectedComponent ≤ W₀.card := by
    have hsurj : Function.Surjective (inducedFin F W₀).connectedComponentMk :=
      fun c => Quot.exists_rep c
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  rcases hind _ W₀ (Finset.Subset.refl _) rfl with ⟨Z, hW₀Z, hZconn, hZcard⟩
  exact ⟨Z, hW₀Z, hZconn, by omega⟩

/-- Two-sided additive Chernoff bound for a Bernoulli subset sum `X_B(ω) = |B ∩ S(ω)|` with
mean `μ = p * |B| ≤ M_ub`: `P(|X_B - μ| > Δ) ≤ 2 * exp(-Δ^2 / (2 * M_ub + Δ))`. -/
private lemma chernoff_bernoulli_abs_le {k : ℕ} {p M_ub Δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hM : 0 < M_ub) (hΔ : 0 < Δ)
    (B : Finset (Fin k)) (hμ_le : p * (B.card : ℝ) ≤ M_ub) :
    let P := bernoulliDist (fun _ : Fin k => p) (fun _ => hp0) (fun _ => hp1)
    prob P (fun ω => Δ < |((B.filter (fun v => ω v = true)).card : ℝ) - p * (B.card : ℝ)|) ≤
      2 * Real.exp (-(Δ ^ 2 / (2 * M_ub + Δ))) := by
  classical
  intro P
  let X : Fin k → (Fin k → Bool) → ℝ := fun v ω => if ω v = true then 1 else 0
  have hX0 : ∀ v ∈ B, ∀ ω, 0 ≤ X v ω := fun _ _ _ => by dsimp [X]; split_ifs <;> norm_num
  have hX1 : ∀ v ∈ B, ∀ ω, X v ω ≤ 1 := fun _ _ _ => by dsimp [X]; split_ifs <;> norm_num
  have hdep : ∀ v ∈ B, DependsOn ({v} : Finset (Fin k)) (X v) := fun v _ ω₁ ω₂ h => by
    dsimp [X]; rw [h v (Finset.mem_singleton_self v)]
  have hdisj : (B : Set (Fin k)).PairwiseDisjoint (fun v => ({v} : Finset (Fin k))) :=
    fun a _ b _ hab => Finset.disjoint_singleton.mpr hab
  have hsumX : ∀ ω, ∑ v ∈ B, X v ω = ((B.filter (fun v => ω v = true)).card : ℝ) := fun ω => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by dsimp [X]; split_ifs <;> simp
  have hEX : ∀ v, expect P (X v) = p := fun v => by
    have h1 := expect_indicator_eq_prob P (fun ω => ω v = true)
    have h2 := prob_bernoulli_single (fun _ : Fin k => p) (fun _ => hp0) (fun _ => hp1) v
    simpa [P, X] using h1.trans h2
  have hμ_eq : ∑ v ∈ B, expect P (X v) = p * (B.card : ℝ) := by
    simp [hEX, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let μ : ℝ := p * (B.card : ℝ)
  have hμ0 : 0 ≤ μ := by positivity
  -- Lower tail: P(X_B < μ - Δ) ≤ exp(-Δ^2 / (2 * M_ub + Δ))
  have hlow : prob P (fun ω => ∑ v ∈ B, X v ω < μ - Δ) ≤
      Real.exp (-(Δ ^ 2 / (2 * M_ub + Δ))) := by
    by_cases hΔμ : Δ ≤ μ
    · have hμpos : 0 < μ := lt_of_lt_of_le hΔ hΔμ
      have hδ0 : 0 ≤ Δ / μ := by positivity
      have hδ1 : Δ / μ ≤ 1 := (div_le_one hμpos).mpr hΔμ
      have hcl := chernoff_lower_tail P B (fun v => {v}) X hX0 hX1 hdep hdisj hδ0 hδ1
      rw [hμ_eq] at hcl
      have hmono : prob P (fun ω => ∑ v ∈ B, X v ω < μ - Δ) ≤
          prob P (fun ω => ∑ v ∈ B, X v ω ≤ (1 - Δ / μ) * μ) := by
        refine prob_mono P fun ω h => ?_
        have : (1 - Δ / μ) * μ = μ - Δ := by field_simp [hμpos.ne']
        linarith
      refine hmono.trans (hcl.trans (Real.exp_le_exp.mpr ?_))
      have hrew : (Δ / μ) ^ 2 * μ / 2 = Δ ^ 2 / (2 * μ) := by field_simp [hμpos.ne']
      rw [hrew]
      have hden : 2 * μ ≤ 2 * M_ub + Δ := by linarith
      have hfrac : Δ ^ 2 / (2 * M_ub + Δ) ≤ Δ ^ 2 / (2 * μ) :=
        div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) hden
      linarith
    · have hzero : prob P (fun ω => ∑ v ∈ B, X v ω < μ - Δ) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hnn : 0 ≤ ∑ v ∈ B, X v ω := Finset.sum_nonneg fun v hv => hX0 v hv ω
        rw [ite_eq_right (by linarith)]
      rw [hzero]; exact (Real.exp_pos _).le
  -- Upper tail: P(μ + Δ < X_B) ≤ exp(-Δ^2 / (2 * M_ub + Δ))
  have hhigh : prob P (fun ω => μ + Δ < ∑ v ∈ B, X v ω) ≤
      Real.exp (-(Δ ^ 2 / (2 * M_ub + Δ))) := by
    by_cases hμz : μ = 0
    · have hzero : prob P (fun ω => μ + Δ < ∑ v ∈ B, X v ω) = 0 := by
        rcases mul_eq_zero.mp hμz with rfl | hB0
        · unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with hgt
          · have hpos : 0 < ∑ v ∈ B, X v ω := by linarith
            have hex : ∃ v ∈ B, ω v = true := by
              by_contra hall
              push Not at hall
              have hz : ∑ v ∈ B, X v ω = 0 :=
                Finset.sum_eq_zero fun v hv => by dsimp [X]; rw [ite_eq_right (hall v hv)]
              linarith
            rcases hex with ⟨v₀, _, hv₀⟩
            unfold prodWeight
            exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [P, bernoulliDist, hv₀])
          · rfl
        · have hBe : B = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hB0)
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          have hse : ∑ v ∈ B, X v ω = 0 := by rw [hBe, Finset.sum_empty]
          dsimp only
          rw [ite_eq_right (by linarith [hse])]
      rw [hzero]; exact (Real.exp_pos _).le
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
      have hδ0 : 0 ≤ Δ / μ := by positivity
      have hcu := chernoff_upper_tail P B (fun v => {v}) X hX0 hX1 hdep hdisj hδ0
      rw [hμ_eq] at hcu
      have hmono : prob P (fun ω => μ + Δ < ∑ v ∈ B, X v ω) ≤
          prob P (fun ω => (1 + Δ / μ) * μ ≤ ∑ v ∈ B, X v ω) := by
        refine prob_mono P fun ω h => ?_
        have : (1 + Δ / μ) * μ = μ + Δ := by field_simp [hμpos.ne']
        linarith
      refine hmono.trans (hcu.trans (Real.exp_le_exp.mpr ?_))
      have hrew : (Δ / μ) ^ 2 * μ / (2 + Δ / μ) = Δ ^ 2 / (2 * μ + Δ) := by
        have hne : 2 * μ + Δ ≠ 0 := by positivity
        field_simp [hμpos.ne', hne]
      rw [hrew]
      have hden : 2 * μ + Δ ≤ 2 * M_ub + Δ := by linarith
      have hfrac : Δ ^ 2 / (2 * M_ub + Δ) ≤ Δ ^ 2 / (2 * μ + Δ) :=
        div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) hden
      linarith
  have hsplit : prob P (fun ω => Δ < |((B.filter (fun v => ω v = true)).card : ℝ) - μ|) ≤
      prob P (fun ω => ∑ v ∈ B, X v ω < μ - Δ) + prob P (fun ω => μ + Δ < ∑ v ∈ B, X v ω) := by
    refine (prob_mono P fun ω h => ?_).trans (prob_or_le P _ _)
    rw [← hsumX ω] at h
    rcases lt_abs.mp h with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  linarith

/-- Elementary ratio accuracy lemma: additive errors `≤ (ε / 4) * p * A` on numerator and
denominator imply ratio error `≤ ε` whenever `0 < ε ≤ 1 / 4` and `0 ≤ B ≤ A`. -/
private lemma ratio_err_le {A_val B_val Nhat Dhat p ε : ℝ}
    (hA : 0 < A_val) (hB0 : 0 ≤ B_val) (hBA : B_val ≤ A_val) (hp : 0 < p)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hN : |Nhat - p * B_val| ≤ (ε / 4) * p * A_val)
    (hD : |Dhat - p * A_val| ≤ (ε / 4) * p * A_val) :
    0 < Dhat ∧ |Nhat / Dhat - B_val / A_val| ≤ ε := by
  have hDge : (3 / 4) * p * A_val ≤ Dhat := by
    have h1 := (abs_le.mp hD).1
    nlinarith [mul_pos hp hA]
  have hDpos : 0 < Dhat := by nlinarith [mul_pos hp hA]
  refine ⟨hDpos, ?_⟩
  have hdiff : Nhat / Dhat - B_val / A_val =
      ((Nhat - p * B_val) - (B_val / A_val) * (Dhat - p * A_val)) / Dhat := by
    field_simp [hDpos.ne', hA.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hDpos]
  have hratio_le : |B_val / A_val| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hB0 hA.le), div_le_one hA]
    exact hBA
  have hnum : |(Nhat - p * B_val) - (B_val / A_val) * (Dhat - p * A_val)| ≤
      (ε / 2) * p * A_val := by
    calc |(Nhat - p * B_val) - (B_val / A_val) * (Dhat - p * A_val)|
        ≤ |Nhat - p * B_val| + |(B_val / A_val) * (Dhat - p * A_val)| := abs_sub _ _
      _ = |Nhat - p * B_val| + |B_val / A_val| * |Dhat - p * A_val| := by rw [abs_mul]
      _ ≤ (ε / 4) * p * A_val + 1 * ((ε / 4) * p * A_val) := by
          have h1 : |B_val / A_val| * |Dhat - p * A_val| ≤ 1 * ((ε / 4) * p * A_val) :=
            mul_le_mul hratio_le hD (abs_nonneg _) zero_le_one
          linarith
      _ = (ε / 2) * p * A_val := by ring
  rw [div_le_iff₀ hDpos]
  nlinarith [mul_pos hp hA]

/-- A seed configuration on `Fin k`: connected vertex set `Z`, flagged subset `S₀ ⊆ Z`,
and partial embedding `ψ : Fin k → Option (Fin N)` supported on `Z`. -/
private structure SeedCfg (k N : ℕ) where
  Z : Finset (Fin k)
  S₀ : Finset (Fin k)
  ψ : Fin k → Option (Fin N)
  deriving DecidableEq

private instance seedCfg_finite (k N : ℕ) : Finite (SeedCfg k N) := by
  refine Finite.of_injective
    (fun σ : SeedCfg k N => (σ.Z, σ.S₀, σ.ψ)) ?_
  intro a b h
  rcases a with ⟨Za, Sa, ψa⟩
  rcases b with ⟨Zb, Sb, ψb⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Validity predicate for a seed configuration `σ` inside `F` and `J₁` of size at most `z_max`. -/
private def IsValidSeed {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ : SimpleGraph (Fin N)) (z_max : ℕ) (σ : SeedCfg k N) : Prop :=
  1 ≤ σ.Z.card ∧ σ.Z.card ≤ z_max ∧ (inducedFin F σ.Z).Connected ∧
  σ.S₀ ⊆ σ.Z ∧
  (∀ v, (σ.ψ v).isSome ↔ v ∈ σ.Z) ∧
  (∀ u ∈ σ.Z, ∀ v ∈ σ.Z, σ.ψ u = σ.ψ v → u = v) ∧
  (∀ u ∈ σ.Z, ∀ v ∈ σ.Z, F.Adj u v →
    ∃ x y, σ.ψ u = some x ∧ σ.ψ v = some y ∧ J₁.Adj x y)

/-- Flagged high left neighbors of a role `v` as read from seed `σ`. -/
private def flaggedHighNbrs {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL : Finset (Fin k)) (High : Finset (Fin N)) (σ : SeedCfg k N) (v : Fin k) :
    Finset (Fin k) :=
  σ.S₀.filter (fun l => l ∈ FL ∧ F.Adj l v ∧ ∃ w ∈ High, σ.ψ l = some w)

/-- Tested right role outside `σ.Z`: has at least `p_s * d / 3` flagged high left neighbors. -/
private def IsTestedRole {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin k)) (High : Finset (Fin N)) (d : ℕ) (p_s : ℝ)
    (σ : SeedCfg k N) (v : Fin k) : Prop :=
  v ∈ FR ∧ v ∉ σ.Z ∧ p_s * (d : ℝ) / 3 ≤ ((flaggedHighNbrs F FL High σ v).card : ℝ)

/-- Candidate list for a right role `v` read from seed `σ`: low host vertices adjacent in `J₀`
to at least a `(1 - 4 * ε)` fraction of `flaggedHighNbrs σ v`. -/
private noncomputable def candList {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL : Finset (Fin k)) (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (ε : ℝ) (σ : SeedCfg k N) (v : Fin k) : Finset (Fin N) :=
  let Nv := flaggedHighNbrs F FL High σ v
  Low.filter (fun y =>
    (1 - 4 * ε) * (Nv.card : ℝ) ≤
      ((Nv.filter (fun l => ∃ w, σ.ψ l = some w ∧ J₀.Adj w y)).card : ℝ))

/-- Surviving role predicate (purely a function of `σ` and `J₀`): tested, candidate list size in
`[1, ℓ₁)`, and every nonempty `Q ⊆ candList` of size `≤ s` has `> T` common `J₀`-neighbors in
`High`. -/
private def IsSurvRole {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin k)) (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d ℓ₁ s : ℕ) (p_s ε T : ℝ)
    (σ : SeedCfg k N) (v : Fin k) : Prop :=
  IsTestedRole F FL FR High d p_s σ v ∧
  1 ≤ (candList F FL J₀ High Low ε σ v).card ∧
  (candList F FL J₀ High Low ε σ v).card < ℓ₁ ∧
  ∀ Q : Finset (Fin N), Q ⊆ candList F FL J₀ High Low ε σ v → 1 ≤ Q.card → Q.card ≤ s →
    T < ((commonNbr High J₀ Q).card : ℝ)

/-- A valid partial matching from a subset `M ⊆ Surv(σ)` into `candList`. -/
private def IsRoleMatching {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin k)) (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d ℓ₁ s : ℕ) (p_s ε T : ℝ) (σ : SeedCfg k N)
    (M : Finset (Fin k)) (μ : Fin k → Fin N) : Prop :=
  (∀ v ∈ M, IsSurvRole F FL FR J₀ High Low d ℓ₁ s p_s ε T σ v) ∧
  (∀ v ∈ M, μ v ∈ candList F FL J₀ High Low ε σ v) ∧
  Set.InjOn μ (M : Set (Fin k))

/-- Lift a copy of `F` in `J₁` to a copy of `F` in `J` when `J₁ ≤ J`. -/
private def copyLift {k N : ℕ} {F : SimpleGraph (Fin k)} {J₁ J : SimpleGraph (Fin N)}
    (hJ₁J : J₁ ≤ J) (φ : F.Copy J₁) : F.Copy J :=
  ⟨⟨φ, fun h => hJ₁J (φ.toHom.map_rel h)⟩, φ.injective⟩

/-- Deterministically chosen maximum-size matching `(M_dom σ, μ_σ)` for a seed `σ`. -/
private noncomputable def maxRoleMatching {k N : ℕ} (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin k)) (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d ℓ₁ s : ℕ) (p_s ε T : ℝ) (σ : SeedCfg k N) :
    Finset (Fin k) × (Fin k → Fin N) := by
  classical
  let validSets : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun M => ∃ μ : Fin k → Fin N,
      IsRoleMatching F FL FR J₀ High Low d ℓ₁ s p_s ε T σ M μ)
  have hne : validSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, hN⟩,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _), by simp⟩⟩
  let Mmax := Classical.choose (Finset.exists_max_image validSets Finset.card hne)
  have hMspec := Classical.choose_spec (Finset.exists_max_image validSets Finset.card hne)
  let μmax := Classical.choose (Finset.mem_filter.mp hMspec.1).2
  exact (Mmax, μmax)

private lemma maxRoleMatching_spec {k N : ℕ} (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin k)) (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (d ℓ₁ s : ℕ) (p_s ε T : ℝ) (σ : SeedCfg k N) :
    let res := maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ
    IsRoleMatching F FL FR J₀ High Low d ℓ₁ s p_s ε T σ res.1 res.2 ∧
    ∀ M μ, IsRoleMatching F FL FR J₀ High Low d ℓ₁ s p_s ε T σ M μ → M.card ≤ res.1.card := by
  classical
  dsimp only [maxRoleMatching]
  let validSets : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun M => ∃ μ : Fin k → Fin N,
      IsRoleMatching F FL FR J₀ High Low d ℓ₁ s p_s ε T σ M μ)
  have hne : validSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, hN⟩,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _), by simp⟩⟩
  have hMspec := Classical.choose_spec (Finset.exists_max_image validSets Finset.card hne)
  have hμspec := Classical.choose_spec (Finset.mem_filter.mp hMspec.1).2
  refine ⟨hμspec, fun M μ hM => ?_⟩
  exact hMspec.2 M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ, hM⟩)

/-- Probabilistic sampling step for adaptive seed extraction: finds a Bernoulli sample `ω` and a
connected vertex set `Z ⊇ S₀ ∪ FailSet` of size `≤ z_max` so every vertex outside `Z` is
well-approximated for high-neighbor counts and `J₀`-neighbor ratios. -/
private lemma exists_good_adaptive_sample {k N d D z_max : ℕ} {p_s ε : ℝ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (hFne : 0 < k) (hFconn : F.Connected)
    (FR : Finset (Fin k))
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (hJ₀D : ∀ x, J₀.degree x ≤ D)
    (Low : Finset (Fin N))
    (hd : 16 ≤ d) (hFmin_deg : ∀ v : Fin k, d ≤ F.degree v)
    (hp0 : 0 < p_s) (hp1 : p_s ≤ 1) (hε0 : 0 < ε)
    (Av : Fin k → Finset (Fin k)) (hAv_le_d : ∀ v ∈ FR, (Av v).card ≤ d)
    (φ : Fin k → Fin N)
    (hfail_prob :
      Real.exp (-(p_s * (d : ℝ))) +
      2 * Real.exp (-((p_s * (d : ℝ) / 16) ^ 2 / (2 * (p_s * (d : ℝ)) + p_s * (d : ℝ) / 16))) +
      (1 + (d * D : ℝ)) *
        (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) ≤ p_s)
    (hz_bound : 6 * (k : ℝ) * p_s ≤ (z_max : ℝ)) :
    ∃ (ω : Fin k → Bool) (Z : Finset (Fin k)),
      Z.Nonempty ∧ Z.card ≤ z_max ∧ (inducedFin F Z).Connected ∧
      (∀ v : Fin k, ω v = true → v ∈ Z) ∧
      (∀ v ∈ FR, v ∉ Z →
        |(((Av v).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Av v).card : ℝ)| ≤
          p_s * (d : ℝ) / 16) ∧
      (∀ v ∈ FR, v ∉ Z → (d : ℝ) / 4 ≤ ((Av v).card : ℝ) →
        |(((Av v).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Av v).card : ℝ)| ≤
          ε * p_s * ((Av v).card : ℝ) / 4) ∧
      (∀ v ∈ FR, v ∉ Z → (d : ℝ) / 4 ≤ ((Av v).card : ℝ) →
        ∀ y ∈ Low, (∃ l ∈ Av v, J₀.Adj (φ l) y) →
          |((((Av v).filter (fun l => J₀.Adj (φ l) y)).filter
              (fun l => ω l = true)).card : ℝ) -
            p_s * (((Av v).filter (fun l => J₀.Adj (φ l) y)).card : ℝ)| ≤
          ε * p_s * ((Av v).card : ℝ) / 4) := by
  classical
  let CandOf (v : Fin k) : Finset (Fin N) :=
    Low.filter (fun y => ∃ l ∈ Av v, J₀.Adj (φ l) y)
  have hCandOf_card : ∀ v ∈ FR, (CandOf v).card ≤ d * D := by
    intro v hv
    have hsub : CandOf v ⊆ (Av v).biUnion (fun l => J₀.neighborFinset (φ l)) := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨l, hl, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨l, hl, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    calc (CandOf v).card
        ≤ ((Av v).biUnion (fun l => J₀.neighborFinset (φ l))).card := Finset.card_le_card hsub
      _ ≤ ∑ l ∈ Av v, (J₀.neighborFinset (φ l)).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Av v, D := Finset.sum_le_sum fun l _ => hJ₀D (φ l)
      _ = (Av v).card * D := by simp
      _ ≤ d * D := Nat.mul_le_mul_right D (hAv_le_d v hv)
  let P : ProdDist (Fin k) (fun _ => Bool) :=
    bernoulliDist (fun _ => p_s) (fun _ => hp0.le) (fun _ => hp1)
  let Bvy (v : Fin k) (y : Fin N) : Finset (Fin k) :=
    (Av v).filter (fun l => J₀.Adj (φ l) y)
  let FailDom (v : Fin k) (ω : Fin k → Bool) : Prop :=
    ∀ w ∈ F.neighborFinset v, ω w = false
  let FailCnt (v : Fin k) (ω : Fin k → Bool) : Prop :=
    v ∈ FR ∧
    p_s * (d : ℝ) / 16 <
      |(((Av v).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Av v).card : ℝ)|
  let FailDen (v : Fin k) (ω : Fin k → Bool) : Prop :=
    v ∈ FR ∧ (d : ℝ) / 4 ≤ ((Av v).card : ℝ) ∧
    ε * p_s * ((Av v).card : ℝ) / 4 <
      |(((Av v).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Av v).card : ℝ)|
  let FailNum (v : Fin k) (ω : Fin k → Bool) : Prop :=
    v ∈ FR ∧ (d : ℝ) / 4 ≤ ((Av v).card : ℝ) ∧
    ∃ y ∈ CandOf v,
      ε * p_s * ((Av v).card : ℝ) / 4 <
        |(((Bvy v y).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Bvy v y).card : ℝ)|
  let Fail (v : Fin k) (ω : Fin k → Bool) : Prop :=
    FailDom v ω ∨ FailCnt v ω ∨ FailDen v ω ∨ FailNum v ω
  have hprob_fail : ∀ v : Fin k, prob P (Fail v) ≤ p_s := by
    intro v
    have hdom_p : prob P (FailDom v) ≤ Real.exp (-(p_s * (d : ℝ))) := by
      have hbf : prob P (FailDom v) = (1 - p_s) ^ (F.neighborFinset v).card := by
        have h := prob_bernoulli_all_false (fun _ : Fin k => p_s)
          (fun _ => hp0.le) (fun _ => hp1) (F.neighborFinset v)
        simpa [P, FailDom] using h
      rw [hbf]
      calc (1 - p_s) ^ (F.neighborFinset v).card
          ≤ (Real.exp (-p_s)) ^ (F.neighborFinset v).card :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p_s) _
        _ = Real.exp (-(p_s * ((F.neighborFinset v).card : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(p_s * (d : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hdv : (d : ℝ) ≤ ((F.neighborFinset v).card : ℝ) := by
              exact_mod_cast hFmin_deg v
            nlinarith
    have hcnt_p : prob P (FailCnt v) ≤
        2 * Real.exp
          (-((p_s * (d : ℝ) / 16) ^ 2 / (2 * (p_s * (d : ℝ)) + p_s * (d : ℝ) / 16))) := by
      by_cases hv : v ∈ FR
      · have hμ : p_s * ((Av v).card : ℝ) ≤ p_s * (d : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hAv_le_d v hv)) hp0.le
        have hch := chernoff_bernoulli_abs_le hp0.le hp1 (by positivity : 0 < p_s * (d : ℝ))
          (by positivity : 0 < p_s * (d : ℝ) / 16) (Av v) hμ
        exact (prob_mono P fun ω h => h.2).trans hch
      · have hz : prob P (FailCnt v) = 0 := by
          unfold prob; exact Finset.sum_eq_zero fun ω _ => by simp [FailCnt, hv]
        rw [hz]; positivity
    have hacc_exp_mono : ∀ {a : ℝ}, (d : ℝ) / 4 ≤ a →
        Real.exp (-((ε * p_s * a / 4) ^ 2 / (2 * (p_s * a) + ε * p_s * a / 4))) ≤
        Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4))) := by
      intro a ha
      have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hd4_pos : (0 : ℝ) < (d : ℝ) / 4 := by positivity
      have hden_pos : 0 < 2 + ε / 4 := by linarith
      have h1 : (ε * p_s * a / 4) ^ 2 / (2 * (p_s * a) + ε * p_s * a / 4) =
          ((ε / 4) ^ 2 / (2 + ε / 4)) * (p_s * a) := by
        field_simp [hp0.ne', ha_pos.ne', hden_pos.ne']
      have h2 : (ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4) =
          ((ε / 4) ^ 2 / (2 + ε / 4)) * (p_s * ((d : ℝ) / 4)) := by
        field_simp [hp0.ne', hd4_pos.ne', hden_pos.ne']
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have hpa : p_s * ((d : ℝ) / 4) ≤ p_s * a := mul_le_mul_of_nonneg_left ha hp0.le
      have hcoeff : 0 ≤ (ε / 4) ^ 2 / (2 + ε / 4) := by positivity
      nlinarith
    have hden_p : prob P (FailDen v) ≤
        2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4))) := by
      by_cases hv : v ∈ FR ∧ (d : ℝ) / 4 ≤ ((Av v).card : ℝ)
      · have hAvpos : (0 : ℝ) < ((Av v).card : ℝ) := lt_of_lt_of_le (by positivity) hv.2
        have hch := chernoff_bernoulli_abs_le hp0.le hp1
          (mul_pos hp0 hAvpos) (by positivity : 0 < ε * p_s * ((Av v).card : ℝ) / 4)
          (Av v) le_rfl
        refine (prob_mono P fun ω h => h.2.2).trans (hch.trans ?_)
        exact mul_le_mul_of_nonneg_left (hacc_exp_mono hv.2) (by norm_num)
      · have hz : prob P (FailDen v) = 0 := by
          unfold prob; exact Finset.sum_eq_zero fun ω _ => by
            rw [ite_eq_right]; intro h; exact hv ⟨h.1, h.2.1⟩
        rw [hz]; positivity
    have hnum_p : prob P (FailNum v) ≤
        (d * D : ℝ) * (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) := by
      by_cases hv : v ∈ FR ∧ (d : ℝ) / 4 ≤ ((Av v).card : ℝ)
      · have hAvpos : (0 : ℝ) < ((Av v).card : ℝ) := lt_of_lt_of_le (by positivity) hv.2
        let Ev : Fin N → (Fin k → Bool) → Prop := fun y ω =>
          ε * p_s * ((Av v).card : ℝ) / 4 <
            |(((Bvy v y).filter (fun l => ω l = true)).card : ℝ) - p_s * ((Bvy v y).card : ℝ)|
        have h12 : prob P (FailNum v) ≤ ∑ y ∈ CandOf v, prob P (Ev y) := by
          refine le_trans ?_ (prob_finset_exists_le P (CandOf v) Ev)
          unfold prob
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : FailNum v ω
          · rw [ite_eq_left h, ite_eq_left h.2.2]
          · rw [ite_eq_right h]; split_ifs <;> [exact prodWeight_nonneg P ω; exact le_rfl]
        have hterm : ∀ y ∈ CandOf v,
            prob P (Ev y) ≤
            2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
              (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4))) := by
          intro y _
          have hμ : p_s * ((Bvy v y).card : ℝ) ≤ p_s * ((Av v).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hp0.le
          have hch := chernoff_bernoulli_abs_le hp0.le hp1
            (mul_pos hp0 hAvpos) (by positivity : 0 < ε * p_s * ((Av v).card : ℝ) / 4)
            (Bvy v y) hμ
          exact hch.trans (mul_le_mul_of_nonneg_left (hacc_exp_mono hv.2) (by norm_num))
        have hsum_e : ∑ y ∈ CandOf v, prob P (Ev y) ≤
            (d * D : ℝ) * (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
              (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) := by
          calc ∑ y ∈ CandOf v, prob P (Ev y)
              ≤ ∑ _y ∈ CandOf v, (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
                  (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) :=
                Finset.sum_le_sum hterm
            _ = ((CandOf v).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (d * D : ℝ) * _ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hCandOf_card v hv.1
        exact h12.trans hsum_e
      · have hz : prob P (FailNum v) = 0 := by
          unfold prob; exact Finset.sum_eq_zero fun ω _ => by
            rw [ite_eq_right]; intro h; exact hv ⟨h.1, h.2.1⟩
        rw [hz]; positivity
    have hunion : prob P (Fail v) ≤
        prob P (FailDom v) + prob P (FailCnt v) + prob P (FailDen v) + prob P (FailNum v) := by
      have h1 := prob_or_le P (FailDom v) (fun ω => FailCnt v ω ∨ FailDen v ω ∨ FailNum v ω)
      have h2 := prob_or_le P (FailCnt v) (fun ω => FailDen v ω ∨ FailNum v ω)
      have h3 := prob_or_le P (FailDen v) (FailNum v)
      linarith
    linarith [hfail_prob]
  let fcost : (Fin k → Bool) → ℝ := fun ω =>
    ∑ v : Fin k, ((if ω v = true then (1 : ℝ) else 0) + (if Fail v ω then (1 : ℝ) else 0))
  have hexp_cost : expect P fcost ≤ 2 * (k : ℝ) * p_s := by
    have hsum : expect P fcost =
        ∑ v : Fin k, (prob P (fun ω => ω v = true) + prob P (Fail v)) := by
      dsimp only [fcost]
      rw [expect_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [expect_add, expect_indicator_eq_prob, expect_indicator_eq_prob]
    rw [hsum]
    calc ∑ v : Fin k, (prob P (fun ω => ω v = true) + prob P (Fail v))
        ≤ ∑ _v : Fin k, (p_s + p_s) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [prob_bernoulli_single (fun _ : Fin k => p_s) (fun _ => hp0.le) (fun _ => hp1) v]
          linarith [hprob_fail v]
      _ = (k : ℝ) * (p_s + p_s) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (k : ℝ) * p_s := by ring
  rcases exists_le_expect P fcost with ⟨ω, hω_le⟩
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun v => ω v = true)
  let FailSet : Finset (Fin k) := Finset.univ.filter (fun v => Fail v ω)
  let W₀ : Finset (Fin k) := S₀ ∪ FailSet
  have hW₀_card : (W₀.card : ℝ) ≤ 2 * (k : ℝ) * p_s := by
    have h1 : (W₀.card : ℝ) ≤ (S₀.card : ℝ) + (FailSet.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S₀ FailSet
    have h2 : (S₀.card : ℝ) + (FailSet.card : ℝ) = fcost ω := by
      dsimp only [S₀, FailSet, fcost]
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> norm_num
    linarith [hω_le.trans hexp_cost]
  have hW₀_dom : ∀ v : Fin k, v ∈ W₀ ∨ ∃ w ∈ W₀, F.Adj v w := by
    intro v
    by_cases hdom : ∃ w ∈ F.neighborFinset v, ω w = true
    · rcases hdom with ⟨w, hw_nb, hωw⟩
      exact Or.inr ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωw⟩),
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw_nb⟩
    · push Not at hdom
      have hfd : FailDom v ω := fun w hw => by
        cases h : ω w
        · rfl
        · exact absurd h (hdom w hw)
      exact Or.inl
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hfd⟩))
  have hW₀_ne : W₀.Nonempty := by
    have hv₀ : Fin k := ⟨0, hFne⟩
    rcases hW₀_dom hv₀ with h | ⟨w, hw, _⟩
    · exact ⟨hv₀, h⟩
    · exact ⟨w, hw⟩
  rcases connect_dominating_set F hFconn W₀ hW₀_ne hW₀_dom with ⟨Z, hW₀Z, hZconn, hZcard_3⟩
  have hS₀Z : S₀ ⊆ Z := Finset.subset_union_left.trans hW₀Z
  have hFailZ : FailSet ⊆ Z := Finset.subset_union_right.trans hW₀Z
  have hZcard_le : Z.card ≤ z_max := by
    have hr : (Z.card : ℝ) ≤ (z_max : ℝ) := by
      have h3 : (Z.card : ℝ) ≤ 3 * (W₀.card : ℝ) := by exact_mod_cast hZcard_3
      linarith [hW₀_card, hz_bound]
    exact_mod_cast hr
  have hnot_fail : ∀ v : Fin k, v ∉ Z → ¬Fail v ω := fun v hv hf =>
    hv (hFailZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩))
  refine ⟨ω, Z, hW₀_ne.mono hW₀Z, hZcard_le, hZconn,
    fun v hv => hS₀Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), ?_, ?_, ?_⟩
  · intro v hvFR hvZ
    by_contra hgt; push Not at hgt
    exact hnot_fail v hvZ (Or.inr (Or.inl ⟨hvFR, hgt⟩))
  · intro v hvFR hvZ hAv_ge
    by_contra hgt; push Not at hgt
    exact hnot_fail v hvZ (Or.inr (Or.inr (Or.inl ⟨hvFR, hAv_ge, hgt⟩)))
  · intro v hvFR hvZ hAv_ge y hyLow hex
    by_contra hgt; push Not at hgt
    exact hnot_fail v hvZ
      (Or.inr (Or.inr (Or.inr ⟨hvFR, hAv_ge, y, Finset.mem_filter.mpr ⟨hyLow, hex⟩, hgt⟩)))

/-- Adaptive sample seed extraction: any orientation-good, tuple-good, low-block-usage copy
`φ : F.Copy J₁` yields a valid seed `σ` of size at most `z_max` whose deterministic maximum
matching has size at least `b / 2`, with at most `u` exceptional roles `v ∈ M_dom` where
`φ v ∉ candList σ v`. -/
private lemma adaptive_sample_seed_exists {n k N d b f D ℓ₁ s z_max u : ℕ}
    {p_s ε θ ρ₁ T : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n)) (hdisjLR : Disjoint L R) (_hLR : L ∪ R = Finset.univ)
    (hbip : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    (C : Finset (Fin n)) (hCne : C.Nonempty) (hCk : C.card = k)
    (hCclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C)
    (hCconn : (inducedFin G C).Connected)
    (hN : 0 < N)
    (J J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    [DecidableRel J₁.Adj]
    (hJ₀J : J₀ ≤ J) (hJ₁J : J₁ ≤ J) (hJD : ∀ x, J.degree x ≤ D)
    (High Low : Finset (Fin N)) (hdisjHL : Disjoint High Low) (hHL : High ∪ Low = Finset.univ)
    (hJ_low_end : ∀ x y, J.Adj x y → x ∈ Low ∨ y ∈ Low)
    (hnodense1 : ∀ A ⊆ High, A.card = ℓ₁ → ∀ B ⊆ Low, B.card = ℓ₁ →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) < ρ₁ * ((ℓ₁ : ℝ) ^ 2))
    (hd : 16 ≤ d) (hℓ₁_pos : 1 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ d / 4)
    (hf_bd : f = b * d)
    (hFR_card : (Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ R)).card = b)
    (hFmin_deg : ∀ v : Fin C.card, d ≤ (inducedFin G C).degree v)
    (hp0 : 0 < p_s) (hp1 : p_s ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 5) (h5εs : 5 * ε * (s : ℝ) ≤ 1 / 4)
    (hρ₁ : ρ₁ < 1 - 5 * ε)
    (hfail_prob :
      Real.exp (-(p_s * (d : ℝ))) +
      2 * Real.exp (-((p_s * (d : ℝ) / 16) ^ 2 / (2 * (p_s * (d : ℝ)) + p_s * (d : ℝ) / 16))) +
      (1 + (d * D : ℝ)) *
        (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) ≤ p_s)
    (hz_bound : 6 * (k : ℝ) * p_s ≤ (z_max : ℝ))
    (hu_def : 2 * θ * (b : ℝ) / ε ≤ (u : ℝ))
    (hsurv_budget : (z_max : ℝ) + (b : ℝ) / 32 + (u : ℝ) + (b : ℝ) / 8 ≤ (b : ℝ) / 2)
    (φ : (inducedFin G C).Copy J₁)
    (hnot_ori : ¬IsOrientationBad G L J Low C f (copyLift hJ₁J φ))
    (hnot_tup : ¬IsTupleBad G L R J J₀ High Low d b s T C (copyLift hJ₁J φ))
    (hlow_K : (((copyEdges φ).filter (fun e => e ∉ J₀.edgeFinset)).card : ℝ) < θ * (f : ℝ)) :
    let F := inducedFin G C
    let FL := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ L)
    let FR := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ R)
    ∃ σ : SeedCfg C.card N,
      IsValidSeed F J₁ z_max σ ∧
      (∀ v ∈ σ.Z, σ.ψ v = some (φ v)) ∧
      let res := maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ
      (b : ℝ) / 2 ≤ (res.1.card : ℝ) ∧
      (res.1.filter (fun v => φ v ∉ candList F FL J₀ High Low ε σ v)).card ≤ u := by
  classical
  intro F FL FR
  have hFL_FR_disj : Disjoint FL FR := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    exact Finset.disjoint_left.mp hdisjLR (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvR).2
  have hJ₀D : ∀ x : Fin N, J₀.degree x ≤ D := fun x =>
    (Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJ₀J ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans (hJD x)
  let Av (v : Fin C.card) : Finset (Fin C.card) := FL.filter (fun l => F.Adj l v ∧ φ l ∈ High)
  let Bvy (v : Fin C.card) (y : Fin N) : Finset (Fin C.card) :=
    (Av v).filter (fun l => J₀.Adj (φ l) y)
  have hAv_le_d : ∀ v ∈ FR, (Av v).card ≤ d := by
    intro v hv
    have hsub : Av v ⊆ F.neighborFinset v := fun l hl =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hl).2.1.symm
    have hdeg_v : F.degree v = d := by
      rw [inducedFin_degree_eq]
      have hfilt : C.filter (G.Adj (C.orderEmbOfFin rfl v)) =
          G.neighborFinset (C.orderEmbOfFin rfl v) := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hCclosed _ (Finset.orderEmbOfFin_mem C rfl v) w h, h⟩⟩
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
      exact hRdeg _ (Finset.mem_filter.mp hv).2
    calc (Av v).card ≤ (F.neighborFinset v).card := Finset.card_le_card hsub
      _ = F.degree v := rfl
      _ = d := hdeg_v
  have hz_bound' : 6 * (C.card : ℝ) * p_s ≤ (z_max : ℝ) := by rw [hCk]; exact hz_bound
  rcases exists_good_adaptive_sample F (Finset.card_pos.mpr hCne) hCconn FR J₀ hJ₀D Low hd
      hFmin_deg hp0 hp1 hε0 Av hAv_le_d φ hfail_prob hz_bound' with
    ⟨ω, Z, hZne, hZcard_le, hZconn, hωZ, hcnt_ok, hden_ok, hnum_ok⟩
  let S₀ : Finset (Fin C.card) := Finset.univ.filter (fun v => ω v = true)
  have hS₀Z : S₀ ⊆ Z := fun v hv => hωZ v (Finset.mem_filter.mp hv).2
  -- Construct seed σ = ⟨Z, S₀, ψ⟩
  let σ : SeedCfg C.card N :=
    ⟨Z, S₀, fun v => if v ∈ Z then some (φ v) else none⟩
  have hσ_valid : IsValidSeed F J₁ z_max σ := by
    refine ⟨Finset.card_pos.mpr hZne, hZcard_le, hZconn, hS₀Z, ?_, ?_, ?_⟩
    · intro v; dsimp [σ]; split_ifs with h <;> simp [h]
    · intro x hx y hy heq
      dsimp [σ] at heq
      rw [ite_eq_left hx, ite_eq_left hy] at heq
      exact φ.injective (Option.some.inj heq)
    · intro x hx y hy hxy
      exact ⟨φ x, φ y, by simp [σ, hx], by simp [σ, hy], φ.toHom.map_rel hxy⟩
  have hσ_ψ : ∀ v ∈ σ.Z, σ.ψ v = some (φ v) := fun v hv => by simp [σ, hv]
  -- Key identity: flaggedHighNbrs σ v = (Av v).filter (fun l => ω l = true)
  have hflag_eq : ∀ v : Fin C.card,
      flaggedHighNbrs F FL High σ v = (Av v).filter (fun l => ω l = true) := by
    intro v
    ext l
    simp only [flaggedHighNbrs, Av, σ, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hωl, hlFL, hadj, w, hwH, hψl⟩
      have hlZ : l ∈ Z := hωZ l hωl
      rw [ite_eq_left hlZ] at hψl
      have hw_eq : φ l = w := Option.some.inj hψl
      exact ⟨⟨hlFL, hadj, hw_eq ▸ hwH⟩, hωl⟩
    · rintro ⟨⟨hlFL, hadj, hφH⟩, hωl⟩
      have hlZ : l ∈ Z := hωZ l hωl
      exact ⟨hωl, hlFL, hadj, φ l, hφH, by rw [ite_eq_left hlZ]⟩
  -- Every tested role v has |Av v| ≥ d / 4 and ratio accuracy
  have htested_Av : ∀ v : Fin C.card, IsTestedRole F FL FR High d p_s σ v →
      (d : ℝ) / 4 ≤ ((Av v).card : ℝ) := by
    intro v ⟨hvFR, hvZ, hflag_ge⟩
    have hc := hcnt_ok v hvFR hvZ
    rw [hflag_eq v] at hflag_ge
    have h1 := (abs_le.mp hc).2
    have h2 : p_s * ((d : ℝ) / 4) ≤ p_s * ((Av v).card : ℝ) := by linarith
    exact le_of_mul_le_mul_left h2 hp0
  have htested_ratio : ∀ v : Fin C.card, IsTestedRole F FL FR High d p_s σ v →
      ∀ y ∈ Low, (∃ l ∈ Av v, J₀.Adj (φ l) y) →
        |(((Bvy v y).filter (fun l => ω l = true)).card : ℝ) /
            (((Av v).filter (fun l => ω l = true)).card : ℝ) -
          ((Bvy v y).card : ℝ) / ((Av v).card : ℝ)| ≤ ε := by
    intro v hvT y hyLow hex
    have hAv_ge := htested_Av v hvT
    have hd_ok := hden_ok v hvT.1 hvT.2.1 hAv_ge
    have hn_ok := hnum_ok v hvT.1 hvT.2.1 hAv_ge y hyLow hex
    have hAv_pos : (0 : ℝ) < ((Av v).card : ℝ) := lt_of_lt_of_le (by positivity) hAv_ge
    have hBA : ((Bvy v y).card : ℝ) ≤ ((Av v).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hrew : ε * p_s * ((Av v).card : ℝ) / 4 = (ε / 4) * p_s * ((Av v).card : ℝ) := by ring
    rw [hrew] at hd_ok hn_ok
    exact (ratio_err_le hAv_pos (Nat.cast_nonneg _) hBA hp0 hε0 (by linarith) hn_ok hd_ok).2
  -- Key identity for candList filter count:
  have hcand_cnt_eq : ∀ v y,
      ((flaggedHighNbrs F FL High σ v).filter (fun l => ∃ w, σ.ψ l = some w ∧ J₀.Adj w y)) =
      (Bvy v y).filter (fun l => ω l = true) := by
    intro v y
    ext l
    rw [hflag_eq v]
    simp only [Bvy, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hlAv, hωl⟩, w, hψl, hadj⟩
      have hlZ : l ∈ Z := hωZ l hωl
      have hw : φ l = w := Option.some.inj ((hσ_ψ l hlZ).symm.trans hψl)
      exact ⟨⟨hlAv, hw.symm ▸ hadj⟩, hωl⟩
    · rintro ⟨⟨hlAv, hadj⟩, hωl⟩
      have hlZ : l ∈ Z := hωZ l hωl
      exact ⟨⟨hlAv, hωl⟩, φ l, hσ_ψ l hlZ, hadj⟩
  -- Every y ∈ candList σ v (for tested v) sees ≥ (1 - 5ε)|Av v| vertices of Av v in J₀
  have hcand_dense : ∀ v : Fin C.card, IsTestedRole F FL FR High d p_s σ v →
      ∀ y ∈ candList F FL J₀ High Low ε σ v,
        (1 - 5 * ε) * ((Av v).card : ℝ) ≤ ((Bvy v y).card : ℝ) := by
    intro v hvT y hy
    rcases Finset.mem_filter.mp hy with ⟨hyLow, hfrac_ge⟩
    rw [hcand_cnt_eq v y, hflag_eq v] at hfrac_ge
    have hDhat_pos : (0 : ℝ) < (((Av v).filter (fun l => ω l = true)).card : ℝ) := by
      have h1 := hvT.2.2
      rw [hflag_eq v] at h1
      have hpd : 0 < p_s * (d : ℝ) / 3 := by positivity
      linarith
    have hNhat_pos : (0 : ℝ) < (((Bvy v y).filter (fun l => ω l = true)).card : ℝ) := by
      have h1 : 0 < 1 - 4 * ε := by linarith
      have h2 : 0 < (1 - 4 * ε) * (((Av v).filter (fun l => ω l = true)).card : ℝ) :=
        mul_pos h1 hDhat_pos
      linarith
    have hex : ∃ l ∈ Av v, J₀.Adj (φ l) y := by
      have hne : ((Bvy v y).filter (fun l => ω l = true)).Nonempty :=
        Finset.card_pos.mp (by exact_mod_cast hNhat_pos)
      rcases hne with ⟨l, hl⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl).1 with ⟨hlAv, hadj⟩
      exact ⟨l, hlAv, hadj⟩
    have hrat := htested_ratio v hvT y hyLow hex
    have hdiv_ge : 1 - 4 * ε ≤
        (((Bvy v y).filter (fun l => ω l = true)).card : ℝ) /
          (((Av v).filter (fun l => ω l = true)).card : ℝ) :=
      (le_div_iff₀ hDhat_pos).mpr hfrac_ge
    have hAv_pos : (0 : ℝ) < ((Av v).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (htested_Av v hvT)
    have h1 := (abs_le.mp hrat).2
    have hdiv_B : 1 - 5 * ε ≤ ((Bvy v y).card : ℝ) / ((Av v).card : ℝ) := by linarith
    exact (le_div_iff₀ hAv_pos).mp hdiv_B
  -- Every tested role has (candList σ v).card < ℓ₁ (no scale-1 dense rectangle in J₀)
  have hcand_lt_ℓ₁ : ∀ v : Fin C.card, IsTestedRole F FL FR High d p_s σ v →
      (candList F FL J₀ High Low ε σ v).card < ℓ₁ := by
    intro v hvT
    by_contra hge
    push Not at hge
    rcases Finset.exists_subset_card_eq hge with ⟨B₁, hB₁sub, hB₁card⟩
    let U := (Av v).image φ
    have hUcard : U.card = (Av v).card :=
      Finset.card_image_of_injective _ (fun _ _ h => φ.injective h)
    have hUhigh : U ⊆ High := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      exact (Finset.mem_filter.mp hl).2.2
    have hB₁low : B₁ ⊆ Low := hB₁sub.trans (Finset.filter_subset _ Low)
    have hdisjUB₁ : Disjoint U B₁ := hdisjHL.mono hUhigh hB₁low
    have hAv_ge := htested_Av v hvT
    have hℓ₁U : ℓ₁ ≤ U.card := by
      rw [hUcard]
      have h1 : (d / 4 : ℕ) ≤ (Av v).card := by
        have hnat : ((d / 4 : ℕ) : ℝ) ≤ (d : ℝ) / 4 := by
          have : ((d / 4 : ℕ) : ℝ) * 4 ≤ (d : ℝ) := by exact_mod_cast Nat.div_mul_le_self d 4
          linarith
        have h1r : ((d / 4 : ℕ) : ℝ) ≤ ((Av v).card : ℝ) := hnat.trans hAv_ge
        exact_mod_cast h1r
      omega
    have hdeg_y : ∀ y ∈ B₁, (1 - 5 * ε) * (U.card : ℝ) ≤
        ((U.filter (fun x => J₀.Adj x y)).card : ℝ) := by
      intro y hy
      have hbij : (Bvy v y).card ≤ (U.filter (fun x => J₀.Adj x y)).card := by
        have hsub_im : (Bvy v y).image φ ⊆ U.filter (fun x => J₀.Adj x y) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          rcases Finset.mem_filter.mp hl with ⟨hlAv, hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, hlAv, rfl⟩, hadj⟩
        calc (Bvy v y).card = ((Bvy v y).image φ).card :=
              (Finset.card_image_of_injective _ (fun _ _ h => φ.injective h)).symm
          _ ≤ _ := Finset.card_le_card hsub_im
      rw [hUcard]
      exact (hcand_dense v hvT y (hB₁sub hy)).trans (Nat.cast_le.mpr hbij)
    have hsum_gt : (U.card : ℝ) * (ρ₁ * ((ℓ₁ : ℝ) ^ 2)) <
        (ℓ₁ : ℝ) * ∑ y ∈ B₁, ((U.filter (fun x => J₀.Adj x y)).card : ℝ) := by
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by
        rw [hUcard]; exact lt_of_lt_of_le (by positivity) hAv_ge
      have hℓ₁_rpos : (0 : ℝ) < (ℓ₁ : ℝ) := Nat.cast_pos.mpr hℓ₁_pos
      have hsum_ge : (ℓ₁ : ℝ) * ((1 - 5 * ε) * (U.card : ℝ)) ≤
          ∑ y ∈ B₁, ((U.filter (fun x => J₀.Adj x y)).card : ℝ) := by
        calc (ℓ₁ : ℝ) * ((1 - 5 * ε) * (U.card : ℝ))
            = ∑ _y ∈ B₁, ((1 - 5 * ε) * (U.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hB₁card]
          _ ≤ ∑ y ∈ B₁, ((U.filter (fun x => J₀.Adj x y)).card : ℝ) :=
              Finset.sum_le_sum hdeg_y
      nlinarith [mul_pos hUpos (sq_pos_of_pos hℓ₁_rpos)]
    rcases exists_subset_card_sum_gt U B₁ J₀.Adj hℓ₁_pos hℓ₁U (ρ₁ * ((ℓ₁ : ℝ) ^ 2)) hsum_gt with
      ⟨A₁, hA₁p, hA₁gt⟩
    rcases Finset.mem_powersetCard.mp hA₁p with ⟨hA₁U, hA₁card⟩
    have hbad := hnodense1 A₁ (hA₁U.trans hUhigh) hA₁card B₁ hB₁low hB₁card
    rw [Nat.cast_sum] at hbad
    linarith
  -- Exceptional tested roles: those with φ v ∉ candList σ v
  let ExcTested : Finset (Fin C.card) :=
    FR.filter (fun v => IsTestedRole F FL FR High d p_s σ v ∧
      φ v ∉ candList F FL J₀ High Low ε σ v)
  have hExc_le_u : ExcTested.card ≤ u := by
    have hper_v : ∀ v ∈ ExcTested,
        ε * (d : ℝ) / 2 < (((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card : ℝ) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hvT, hnot_mem⟩
      have hAv_ge := htested_Av v hvT
      have hAv_pos : (0 : ℝ) < ((Av v).card : ℝ) := lt_of_lt_of_le (by positivity) hAv_ge
      have hφv_Low : φ v ∈ Low := by
        have hflag_pos : 0 < (flaggedHighNbrs F FL High σ v).card := by
          have h1 : 0 < p_s * (d : ℝ) / 3 := by positivity
          exact_mod_cast lt_of_lt_of_le h1 hvT.2.2
        rcases Finset.card_pos.mp hflag_pos with ⟨l, hl⟩
        rw [hflag_eq v] at hl
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl).1 with ⟨_, hadj, hφlH⟩
        have hJadj : J.Adj (φ l) (φ v) := hJ₁J (φ.toHom.map_rel hadj)
        rcases hJ_low_end _ _ hJadj with hLow | hLow
        · exact absurd hLow (Finset.disjoint_left.mp hdisjHL hφlH)
        · exact hLow
      have hpart : (Av v).card =
          (Bvy v (φ v)).card + ((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card := by
        have h1 : (Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset) = Av v \ Bvy v (φ v) := by
          ext l; simp only [Bvy, Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
          tauto
        rw [h1, add_comm]
        exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
      by_contra hle
      push Not at hle
      have hle2 : (((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card : ℝ) ≤
          2 * ε * ((Av v).card : ℝ) := by nlinarith [hAv_ge, hε0]
      have hBvy_ge : (1 - 2 * ε) * ((Av v).card : ℝ) ≤ ((Bvy v (φ v)).card : ℝ) := by
        have hpr : ((Av v).card : ℝ) = ((Bvy v (φ v)).card : ℝ) +
            (((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card : ℝ) := by
          exact_mod_cast hpart
        linarith
      have hBvy_pos : 0 < (Bvy v (φ v)).card := by
        have h1 : (0 : ℝ) < (1 - 2 * ε) * ((Av v).card : ℝ) := mul_pos (by linarith) hAv_pos
        exact_mod_cast lt_of_lt_of_le h1 hBvy_ge
      have hex : ∃ l ∈ Av v, J₀.Adj (φ l) (φ v) := by
        rcases Finset.card_pos.mp hBvy_pos with ⟨l, hl⟩
        rcases Finset.mem_filter.mp hl with ⟨hlAv, hadj⟩
        exact ⟨l, hlAv, hadj⟩
      have hrat := htested_ratio v hvT (φ v) hφv_Low hex
      have hDhat_pos : (0 : ℝ) < (((Av v).filter (fun l => ω l = true)).card : ℝ) := by
        have h1 := hvT.2.2; rw [hflag_eq v] at h1
        have hpd : 0 < p_s * (d : ℝ) / 3 := by positivity
        linarith
      have hBratio : 1 - 2 * ε ≤ ((Bvy v (φ v)).card : ℝ) / ((Av v).card : ℝ) :=
        (le_div_iff₀ hAv_pos).mpr hBvy_ge
      have h1 := (abs_le.mp hrat).1
      have hhat_ge : 1 - 4 * ε ≤
          (((Bvy v (φ v)).filter (fun l => ω l = true)).card : ℝ) /
            (((Av v).filter (fun l => ω l = true)).card : ℝ) := by linarith
      have hmem : φ v ∈ candList F FL J₀ High Low ε σ v := by
        refine Finset.mem_filter.mpr ⟨hφv_Low, ?_⟩
        rw [hcand_cnt_eq v (φ v), hflag_eq v]
        exact (le_div_iff₀ hDhat_pos).mp hhat_ge
      exact hnot_mem hmem
    let starK (v : Fin C.card) : Finset (Sym2 (Fin N)) :=
      ((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).image (fun l => s(φ l, φ v))
    have hdisj_K : (↑ExcTested : Set (Fin C.card)).PairwiseDisjoint starK := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨l₁, hl₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨l₂, hl₂, heq⟩
      have hl₂FL : l₂ ∈ FL := (Finset.mem_filter.mp (Finset.mem_filter.mp hl₂).1).1
      have hv₁FR : v₁ ∈ FR := (Finset.mem_filter.mp hv₁).1
      rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h1, _⟩
      · exact hne (φ.injective hv.symm)
      · exact Finset.disjoint_left.mp hFL_FR_disj hl₂FL (φ.injective h1 ▸ hv₁FR)
    have hsub_K : ExcTested.biUnion starK ⊆ (copyEdges φ).filter (fun e => e ∉ J₀.edgeFinset) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, _, hev⟩
      rcases Finset.mem_image.mp hev with ⟨l, hl, rfl⟩
      rcases Finset.mem_filter.mp hl with ⟨hlAv, hnotJ₀⟩
      have hadj : F.Adj l v := (Finset.mem_filter.mp hlAv).2.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨s(l, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩, hnotJ₀⟩
    have hcard_starK : ∀ v ∈ ExcTested,
        (starK v).card = ((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card := by
      intro v _
      exact Finset.card_image_of_injective _ (fun l₁ l₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨hl, _⟩ | ⟨h1, h2⟩
        · exact φ.injective hl
        · exact φ.injective (h1.trans h2))
    have hsum_K : (ExcTested.card : ℝ) * (ε * (d : ℝ) / 2) ≤ θ * (f : ℝ) := by
      by_cases hemp : ExcTested = ∅
      · rw [hemp, Finset.card_empty]; simp only [Nat.cast_zero, zero_mul]
        exact le_trans (Nat.cast_nonneg _) hlow_K.le
      · have hne : ExcTested.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hlt : (ExcTested.card : ℝ) * (ε * (d : ℝ) / 2) <
            ((ExcTested.biUnion starK).card : ℝ) := by
          rw [Finset.card_biUnion hdisj_K, Nat.cast_sum]
          calc (ExcTested.card : ℝ) * (ε * (d : ℝ) / 2)
              = ∑ _v ∈ ExcTested, (ε * (d : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ < ∑ v ∈ ExcTested,
                  (((Av v).filter (fun l => s(φ l, φ v) ∉ J₀.edgeFinset)).card : ℝ) :=
                Finset.sum_lt_sum_of_nonempty hne hper_v
            _ = ∑ v ∈ ExcTested, ((starK v).card : ℝ) :=
                Finset.sum_congr rfl fun v hv => by rw [hcard_starK v hv]
        have hle_K : ((ExcTested.biUnion starK).card : ℝ) ≤
            (((copyEdges φ).filter (fun e => e ∉ J₀.edgeFinset)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_K)
        linarith
    have hExc_r : (ExcTested.card : ℝ) ≤ (u : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hfr : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_bd
      have h1 : (ExcTested.card : ℝ) ≤ 2 * θ * (b : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have hmul : (ExcTested.card : ℝ) * ε * (d : ℝ) ≤ 2 * θ * (b : ℝ) * (d : ℝ) := by
          rw [hfr] at hsum_K; linarith
        exact le_of_mul_le_mul_right hmul hd_pos
      exact h1.trans hu_def
    exact_mod_cast hExc_r
  -- Every tested role v with φ v ∈ candList σ v and ¬IsDefectiveRole is a surviving role!
  let GoodMatched : Finset (Fin C.card) :=
    FR.filter (fun v => v ∉ Z ∧ (d : ℝ) / 2 ≤ ((Av v).card : ℝ) ∧
      v ∉ ExcTested ∧
      ¬IsDefectiveRole G L J J₀ High Low d s T C (copyLift hJ₁J φ) v)
  have hGood_surv : ∀ v ∈ GoodMatched,
      IsSurvRole F FL FR J₀ High Low d ℓ₁ s p_s ε T σ v ∧
      φ v ∈ candList F FL J₀ High Low ε σ v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvFR, hvZ, hAv_half, hvNotExc, hvNotDef⟩
    have hvTested : IsTestedRole F FL FR High d p_s σ v := by
      refine ⟨hvFR, hvZ, ?_⟩
      rw [hflag_eq v]
      have h1 := (abs_le.mp (hcnt_ok v hvFR hvZ)).1
      have h2 : p_s * ((d : ℝ) / 2) ≤ p_s * ((Av v).card : ℝ) :=
        mul_le_mul_of_nonneg_left hAv_half hp0.le
      linarith
    have hφv_in : φ v ∈ candList F FL J₀ High Low ε σ v := by
      by_contra hnot
      exact hvNotExc (Finset.mem_filter.mpr ⟨hvFR, hvTested, hnot⟩)
    refine ⟨⟨hvTested, Finset.card_pos.mpr ⟨φ v, hφv_in⟩, hcand_lt_ℓ₁ v hvTested, ?_⟩, hφv_in⟩
    intro Q hQsub hQ1 hQs
    by_contra hTle
    push Not at hTle
    have hmiss : ∀ y ∈ Q,
        (((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card : ℝ) ≤ 5 * ε * ((Av v).card : ℝ) := by
      intro y hy
      have hden := hcand_dense v hvTested y (hQsub hy)
      have hpart :
          (Bvy v y).card + ((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card = (Av v).card := by
        have h1 : (Av v).filter (fun l => ¬J₀.Adj (φ l) y) = Av v \ Bvy v y := by
          ext l; simp only [Bvy, Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [h1, add_comm]
        exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hpr : ((Bvy v y).card : ℝ) +
          (((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card : ℝ) = ((Av v).card : ℝ) := by
        exact_mod_cast hpart
      linarith only [hden, hpr]
    let GoodL := (Av v).filter (fun l => ∀ y ∈ Q, J₀.Adj (φ l) y)
    have hGoodL_ge : (d : ℝ) / 8 ≤ (GoodL.card : ℝ) := by
      have hcompl : (Av v) \ GoodL ⊆
          Q.biUnion (fun y => (Av v).filter (fun l => ¬J₀.Adj (φ l) y)) := by
        intro l hl
        rcases Finset.mem_sdiff.mp hl with ⟨hlAv, hlNot⟩
        simp only [GoodL, Finset.mem_filter, hlAv, true_and] at hlNot
        push Not at hlNot
        rcases hlNot with ⟨y, hyQ, hnotadj⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyQ, Finset.mem_filter.mpr ⟨hlAv, hnotadj⟩⟩
      have hmiss_sum :
          (((Av v) \ GoodL).card : ℝ) ≤ (Q.card : ℝ) * (5 * ε * ((Av v).card : ℝ)) := by
        have h1 : ((Av v) \ GoodL).card ≤
            ∑ y ∈ Q, ((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card :=
          (Finset.card_le_card hcompl).trans Finset.card_biUnion_le
        have h1r : (((Av v) \ GoodL).card : ℝ) ≤
            ∑ y ∈ Q, (((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card : ℝ) := by
          exact_mod_cast h1
        calc (((Av v) \ GoodL).card : ℝ)
            ≤ ∑ y ∈ Q, (((Av v).filter (fun l => ¬J₀.Adj (φ l) y)).card : ℝ) := h1r
          _ ≤ ∑ _y ∈ Q, (5 * ε * ((Av v).card : ℝ)) := Finset.sum_le_sum hmiss
          _ = (Q.card : ℝ) * (5 * ε * ((Av v).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsub_gl : GoodL ⊆ Av v := Finset.filter_subset _ _
      have hdiff_eq : (((Av v) \ GoodL).card : ℝ) + (GoodL.card : ℝ) = ((Av v).card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_gl
      have hQle : (Q.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hQs
      have hQ5 : (Q.card : ℝ) * (5 * ε) ≤ 1 / 4 := by
        have h1 : (Q.card : ℝ) * (5 * ε) ≤ (s : ℝ) * (5 * ε) :=
          mul_le_mul_of_nonneg_right hQle (by positivity)
        linarith only [h1, h5εs]
      have hmiss_q : (((Av v) \ GoodL).card : ℝ) ≤ (1 / 4) * ((Av v).card : ℝ) := by
        calc (((Av v) \ GoodL).card : ℝ)
            ≤ (Q.card : ℝ) * (5 * ε * ((Av v).card : ℝ)) := hmiss_sum
          _ = ((Q.card : ℝ) * (5 * ε)) * ((Av v).card : ℝ) := by ring
          _ ≤ (1 / 4) * ((Av v).card : ℝ) :=
              mul_le_mul_of_nonneg_right hQ5 (Nat.cast_nonneg _)
      have hAv_ge := htested_Av v hvTested
      linarith only [hdiff_eq, hmiss_q, hAv_ge]
    have hGoodL_sub : GoodL ⊆ FL.filter (fun l => F.Adj l v ∧
        (copyLift hJ₁J φ) l ∈ commonNbr High J₀ Q) := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlAv, hall⟩
      rcases Finset.mem_filter.mp hlAv with ⟨hlFL, hadj, hφlH⟩
      refine Finset.mem_filter.mpr ⟨hlFL, hadj, ?_⟩
      exact Finset.mem_filter.mpr ⟨hφlH, fun y hy => hall y hy⟩
    have hdef : IsDefectiveRole G L J J₀ High Low d s T C (copyLift hJ₁J φ) v :=
      ⟨Q, hQsub.trans (Finset.filter_subset _ Low), hQ1, hQs, hTle,
        hGoodL_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hGoodL_sub))⟩
    exact hvNotDef hdef
  have hGood_card : (b : ℝ) / 2 ≤ (GoodMatched.card : ℝ) := by
    let LowH := FR.filter (fun v => ((Av v).card : ℝ) < (d : ℝ) / 2)
    let DefR := FR.filter (fun v =>
      IsDefectiveRole G L J J₀ High Low d s T C (copyLift hJ₁J φ) v)
    have hLowH_lt : (LowH.card : ℝ) < (b : ℝ) / 32 := by
      have h0 := orientation_good_high_left_nbrs hdisjLR hbip hRdeg hHL hCclosed hf_bd
        (by omega : 0 < d) (copyLift hJ₁J φ) hnot_ori
      have hset : LowH =
          (Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ R)).filter
            (fun r => (((Finset.univ.filter (fun u : Fin C.card =>
              C.orderEmbOfFin rfl u ∈ L)).filter
              (fun l => (inducedFin G C).Adj l r ∧ (copyLift hJ₁J φ) l ∈ High)).card : ℝ) <
              (d : ℝ) / 2) := by
        ext r
        simp only [LowH, Av, F, FL, FR, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : (Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ L)).filter
              (fun l => (inducedFin G C).Adj l r ∧ φ l ∈ High) =
            (Finset.univ.filter (fun u : Fin C.card => C.orderEmbOfFin rfl u ∈ L)).filter
              (fun l => (inducedFin G C).Adj l r ∧ (copyLift hJ₁J φ) l ∈ High) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hsub]
      rwa [hset]
    have hDefR_lt : (DefR.card : ℝ) < (b : ℝ) / 8 := by
      dsimp only [IsTupleBad] at hnot_tup
      exact lt_of_not_ge hnot_tup
    have hcover : FR ⊆ GoodMatched ∪ (Z ∪ (LowH ∪ (ExcTested ∪ DefR))) := by
      intro v hv
      by_cases hZ : v ∈ Z
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hZ)
      · by_cases hL : ((Av v).card : ℝ) < (d : ℝ) / 2
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hL⟩)))
        · by_cases hE : v ∈ ExcTested
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_left _ hE)))
          · by_cases hD : IsDefectiveRole G L J J₀ High Low d s T C
                (copyLift hJ₁J φ) v
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hv, hD⟩))))
            · push Not at hL
              exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hv, hZ, hL, hE, hD⟩)
    have hnat :
        FR.card ≤ GoodMatched.card + (Z.card + (LowH.card + (ExcTested.card + DefR.card))) :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
              (Finset.card_union_le _ _) _)) _)) _))
    have hnr : (b : ℝ) ≤ (GoodMatched.card : ℝ) + (Z.card : ℝ) +
        (LowH.card : ℝ) + (ExcTested.card : ℝ) + (DefR.card : ℝ) := by
      rw [← hFR_card]
      have h1 : (FR.card : ℝ) ≤ (GoodMatched.card : ℝ) + ((Z.card : ℝ) +
          ((LowH.card : ℝ) + ((ExcTested.card : ℝ) + (DefR.card : ℝ)))) := by
        exact_mod_cast hnat
      linarith
    have hZr : (Z.card : ℝ) ≤ (z_max : ℝ) := Nat.cast_le.mpr hZcard_le
    have hEr : (ExcTested.card : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hExc_le_u
    linarith only [hLowH_lt, hDefR_lt, hnr, hZr, hEr, hsurv_budget]
  have hφ_match : IsRoleMatching F FL FR J₀ High Low d ℓ₁ s p_s ε T σ GoodMatched φ :=
    ⟨fun v hv => (hGood_surv v hv).1,
     fun v hv => (hGood_surv v hv).2,
     fun _ _ _ _ h => φ.injective h⟩
  have hres := maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ
  refine ⟨σ, hσ_valid, hσ_ψ, ?_, ?_⟩
  · exact hGood_card.trans (Nat.cast_le.mpr (hres.2 GoodMatched φ hφ_match))
  · have hsub_exc :
        (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1.filter
          (fun v => φ v ∉ candList F FL J₀ High Low ε σ v) ⊆ ExcTested := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvM, hnot⟩
      have hsurv := hres.1.1 v hvM
      exact Finset.mem_filter.mpr ⟨hsurv.1.1, hsurv.1, hnot⟩
    exact (Finset.card_le_card hsub_exc).trans hExc_le_u

/- ### Section 6: Intersection-Star Marking (`ω₂`), Read-`q^2` Concentration, and Second LLL -/

/-- Low-degree vertices in `J₀` that have at least `T` neighbors in `High`. -/
private noncomputable def XLow {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (T : ℝ) : Finset (Fin N) := by
  classical
  exact Low.filter (fun x => T ≤ ((High.filter (J₀.Adj x)).card : ℝ))

/-- Target set `B_S` of vertices in `XLow` adjacent in `J₀` to every center in `S`. -/
private noncomputable def starTarget {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (T : ℝ) (S : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact (XLow J₀ High Low T).filter (fun x => ∀ w ∈ S, J₀.Adj w x)

/-- Admissible `t`-center sets `S ⊆ High` with `1 ≤ |B_S| ≤ q`. -/
private noncomputable def starVarSet {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (T : ℝ) (q t : ℕ) : Finset (Finset (Fin N)) := by
  classical
  exact (High.powersetCard t).filter (fun S =>
    1 ≤ (starTarget J₀ High Low T S).card ∧ (starTarget J₀ High Low T S).card ≤ q)

/-- Candidate list `Y` is fully blocked by `ω` if every `y ∈ Y` lies in `B_S` for some marked
pair `(r, S)`. -/
private def FullyBlocked {N q t h : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N)) (T : ℝ)
    (ω : Fin h × { S // S ∈ starVarSet J₀ High Low T q t } → Bool)
    (Y : Finset (Fin N)) : Prop :=
  ∀ y ∈ Y, ∃ r : Fin h, ∃ S : { S // S ∈ starVarSet J₀ High Low T q t },
    ω (r, S) = true ∧ y ∈ starTarget J₀ High Low T S.1

/-- Elementary factorial bounds on binomial coefficients:
`(n - t)^t / t! ≤ n.choose t ≤ n^t / t!`. -/
private lemma choose_ge_sub_pow_div_factorial {n t : ℕ} (htn : t ≤ n) :
    (((n : ℝ) - (t : ℝ)) ^ t) / (t.factorial : ℝ) ≤ (n.choose t : ℝ) := by
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [div_le_iff₀ hfact_pos]
  have hdesc : (n.choose t : ℝ) * (t.factorial : ℝ) =
      ∏ i ∈ Finset.range t, ((n - i : ℕ) : ℝ) := by
    have h1 : n.choose t * t.factorial = n.descFactorial t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_mul, h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [hdesc]
  calc ((n : ℝ) - (t : ℝ)) ^ t
      = ∏ _i ∈ Finset.range t, ((n : ℝ) - (t : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range t, ((n - i : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (Nat.cast_le.mpr htn)) fun i hi => ?_
        have hit : i < t := Finset.mem_range.mp hi
        have hle : n - t ≤ n - i := by omega
        have h1 : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub htn
        rw [← h1]
        exact Nat.cast_le.mpr hle

private lemma choose_le_pow_div_factorial (n t : ℕ) :
    (n.choose t : ℝ) ≤ ((n : ℝ) ^ t) / (t.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [le_div_iff₀ hfact_pos]
  have h1 : n.choose t * t.factorial = n.descFactorial t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : n.descFactorial t ≤ n ^ t := Nat.descFactorial_le_pow n t
  exact_mod_cast (h1 ▸ h2)

/-- Lemma 6.1: Every `y ∈ Low` has fewer than `q` partners `y' ∈ Low.erase y` with `J₀`-codegree
in `High` strictly greater than `T'`. -/
private lemma codegree_graph_deg_lt {N D_R q : ℕ} {ρ₂ T' : ℝ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hnodense2 : ∀ A ⊆ High, A.card = q → ∀ B ⊆ Low, B.card = q →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) < ρ₂ * ((q : ℝ) ^ 2))
    (hq : 1 ≤ q) (hDR_pos : 0 < D_R) (hρ₂ : 0 ≤ ρ₂)
    (hT'q : (q : ℝ) ≤ T') (hT'ρ : ρ₂ < T' / (D_R : ℝ)) :
    ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q := by
  have hdeg : ∀ y ∈ Low, ((High.filter (fun x => J₀.Adj x y)).card : ℝ) ≤ (D_R : ℝ) := by
    intro y hy
    have hsub : High.filter (fun x => J₀.Adj x y) ⊆ J₀.neighborFinset y := by
      intro x hx
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx).2.symm
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (hlow_deg y hy))
  have hres := residual_codegrees_bipartite High Low J₀.Adj hq (Nat.cast_pos.mpr hDR_pos) hρ₂
    hT'q hT'ρ hdeg hnodense2
  intro y hy
  have heq : (Low.erase y).filter (fun y' =>
      T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ)) =
      (Low.erase y).filter (fun y' =>
        T' < (((High.filter (fun x => J₀.Adj x y)) ∩
          (High.filter (fun x => J₀.Adj x y'))).card : ℝ)) := by
    ext y'
    simp only [Finset.mem_filter]
    have h1 : ∀ z, High.filter (J₀.Adj z) = High.filter (fun x => J₀.Adj x z) := fun z => by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h, a⟩ => ⟨h, a.symm⟩, fun ⟨h, a⟩ => ⟨h, a.symm⟩⟩
    rw [h1 y, h1 y']
  rw [heq]
  exact hres y hy

/-- Lemma 6.2: For any seed `σ`, at most `q` matched roles `v ∈ M_dom` contain any fixed `y ∈ Low`
in `candList σ v`, so any `S ∈ starVarSet` (`|B_S| ≤ q`) intersects at most `q^2` matched lists. -/
private lemma card_matched_roles_touching_star_le {k N d ℓ₁ s q t : ℕ} {p_s ε T T' : ℝ}
    (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (FL FR : Finset (Fin k))
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] (High Low : Finset (Fin N))
    (hs : 2 ≤ s) (hT'T : T' ≤ T)
    (hcodeg : ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q)
    (σ : SeedCfg k N)
    (S : Finset (Fin N)) (hS : S ∈ starVarSet J₀ High Low T q t) :
    let M_dom := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
    (M_dom.filter (fun v =>
      ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T S))).card ≤ q ^ 2 := by
  classical
  intro M_dom
  let res := maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ
  have hmatch := (maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
  have hper_y : ∀ y ∈ Low,
      (M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v)).card ≤ q := by
    intro y hyLow
    let Ny := (Low.erase y).filter (fun y' =>
      T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))
    have hNy_lt : Ny.card < q := hcodeg y hyLow
    have himg : ∀ v ∈ M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v),
        res.2 v ∈ insert y Ny := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvM, hyC⟩
      have hsurv := hmatch.1 v hvM
      have hμC : res.2 v ∈ candList F FL J₀ High Low ε σ v := hmatch.2.1 v hvM
      by_cases heq : res.2 v = y
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨heq, (Finset.mem_filter.mp hμC).1⟩, ?_⟩))
        let Q : Finset (Fin N) := {y, res.2 v}
        have hQsub : Q ⊆ candList F FL J₀ High Low ε σ v := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hyC
          · rw [Finset.mem_singleton.mp hz']; exact hμC
        have hQcard : Q.card = 2 := Finset.card_pair (Ne.symm heq)
        have hcn := hsurv.2.2.2 Q hQsub (by omega) (by omega)
        have hset : commonNbr High J₀ Q =
            (High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj (res.2 v))) := by
          ext w
          simp only [commonNbr, Q, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hwH, hall⟩
            exact ⟨⟨hwH, (hall y (Or.inl rfl)).symm⟩, ⟨hwH, (hall (res.2 v) (Or.inr rfl)).symm⟩⟩
          · rintro ⟨⟨hwH, hwy⟩, ⟨_, hwμ⟩⟩
            refine ⟨hwH, fun z hz => ?_⟩
            rcases hz with rfl | rfl
            · exact hwy.symm
            · exact hwμ.symm
        rw [hset] at hcn
        linarith
    have hcard_le : (M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v)).card ≤
        (insert y Ny).card := by
      refine Finset.card_le_card_of_injOn res.2 (fun v hv => himg v hv) ?_
      intro v₁ hv₁ v₂ hv₂ heq
      exact hmatch.2.2 (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).1 heq
    have hins : (insert y Ny).card ≤ Ny.card + 1 := Finset.card_insert_le y Ny
    omega
  have hsub : M_dom.filter (fun v =>
      ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T S)) ⊆
      (starTarget J₀ High Low T S).biUnion
        (fun y => M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v)) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvM, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hyC, hyS⟩
    exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hvM, hyC⟩⟩
  have hSq : (starTarget J₀ High Low T S).card ≤ q := (Finset.mem_filter.mp hS).2.2
  calc (M_dom.filter (fun v =>
          ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T S))).card
      ≤ ((starTarget J₀ High Low T S).biUnion
          (fun y => M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ starTarget J₀ High Low T S,
          (M_dom.filter (fun v => y ∈ candList F FL J₀ High Low ε σ v)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ starTarget J₀ High Low T S, q :=
        Finset.sum_le_sum fun y hy =>
          hper_y y ((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
    _ = (starTarget J₀ High Low T S).card * q := by simp
    _ ≤ q * q := Nat.mul_le_mul_right q hSq
    _ = q ^ 2 := (sq q).symm

/-- Filtering helper for Lemma 6.3: given `x₀ ∈ XLow` and `C_x ⊆ High ∩ N_{J₀}(x₀)` of size `≥ m`,
at least half of the `t`-subsets of `C_x` have `|starTarget S| ≤ q` (hence lie in `starVarSet`). -/
private lemma filter_good_t_subsets {N D D_R q t : ℕ} {T T' m : ℝ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hJ₀D : ∀ x, J₀.degree x ≤ D) (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hcodeg : ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q)
    (ht : 1 ≤ t) (hm_ge : 2 * (t : ℝ) ≤ m) (hT'0 : 0 ≤ T')
    (hbad_small : (D_R * D : ℝ) * T' ^ t ≤ (1 / 2) * (m / 2) ^ t)
    (x₀ : Fin N) (hx₀ : x₀ ∈ XLow J₀ High Low T)
    (C_x : Finset (Fin N)) (hCx_sub : C_x ⊆ High.filter (J₀.Adj x₀))
    (hCx_card : m ≤ (C_x.card : ℝ)) :
    ((m / 2) ^ t) / (2 * (t.factorial : ℝ)) ≤
      (((C_x.powersetCard t).filter (fun S => S ∈ starVarSet J₀ High Low T q t)).card : ℝ) := by
  classical
  have hx₀Low : x₀ ∈ Low := (Finset.mem_filter.mp hx₀).1
  let Ny := (Low.erase x₀).filter (fun z =>
    T' < (((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card : ℝ))
  have hNy_lt : Ny.card < q := hcodeg x₀ hx₀Low
  let BadZ : Finset (Fin N) :=
    (Low.erase x₀).filter (fun z => z ∉ Ny ∧ ∃ w ∈ High.filter (J₀.Adj x₀), J₀.Adj w z)
  have hBadZ_card : BadZ.card ≤ D_R * D := by
    have hsub : BadZ ⊆ (High.filter (J₀.Adj x₀)).biUnion (fun w => J₀.neighborFinset w) := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2.2 with ⟨w, hw, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨w, hw, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    have hHx₀ : (High.filter (J₀.Adj x₀)).card ≤ D_R := by
      have hs : High.filter (J₀.Adj x₀) ⊆ J₀.neighborFinset x₀ := fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card hs).trans (hlow_deg x₀ hx₀Low)
    calc BadZ.card
        ≤ ((High.filter (J₀.Adj x₀)).biUnion (fun w => J₀.neighborFinset w)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ High.filter (J₀.Adj x₀), (J₀.neighborFinset w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ High.filter (J₀.Adj x₀), D := Finset.sum_le_sum fun w _ => hJ₀D w
      _ = (High.filter (J₀.Adj x₀)).card * D := by simp
      _ ≤ D_R * D := Nat.mul_le_mul_right D hHx₀
  let BadS := (C_x.powersetCard t).filter (fun S => S ∉ starVarSet J₀ High Low T q t)
  have hBadS_cover : BadS ⊆ BadZ.biUnion (fun z =>
      ((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).powersetCard t) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hnot⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSC, hScard⟩
    have hSHigh : S ⊆ High := (hSC.trans hCx_sub).trans (Finset.filter_subset _ High)
    have hx₀_in_B : x₀ ∈ starTarget J₀ High Low T S := by
      refine Finset.mem_filter.mpr ⟨hx₀, fun w hw => ?_⟩
      exact (Finset.mem_filter.mp (hCx_sub (hSC hw))).2.symm
    have hB_pos : 1 ≤ (starTarget J₀ High Low T S).card := Finset.card_pos.mpr ⟨x₀, hx₀_in_B⟩
    have hB_gt : q < (starTarget J₀ High Low T S).card := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSHigh, hScard⟩, hB_pos, hle⟩)
    have hins_le : (insert x₀ Ny).card ≤ q := by
      have := Finset.card_insert_le x₀ Ny
      omega
    have hex_z : ∃ z ∈ starTarget J₀ High Low T S, z ∉ insert x₀ Ny := by
      by_contra hall
      push Not at hall
      have hsub : starTarget J₀ High Low T S ⊆ insert x₀ Ny := hall
      have := Finset.card_le_card hsub
      omega
    rcases hex_z with ⟨z, hzB, hzNot⟩
    have hzLow : z ∈ Low := (Finset.mem_filter.mp (Finset.mem_filter.mp hzB).1).1
    have hz_ne : z ≠ x₀ := fun h => hzNot (Finset.mem_insert.mpr (Or.inl h))
    have hz_notNy : z ∉ Ny := fun h => hzNot (Finset.mem_insert.mpr (Or.inr h))
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨w₀, hw₀S⟩
    have hzBad : z ∈ BadZ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hz_ne, hzLow⟩, hz_notNy, w₀, hCx_sub (hSC hw₀S),
        (Finset.mem_filter.mp hzB).2 w₀ hw₀S⟩
    refine Finset.mem_biUnion.mpr ⟨z, hzBad, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩⟩
    intro w hw
    exact Finset.mem_inter.mpr ⟨hCx_sub (hSC hw),
      Finset.mem_filter.mpr ⟨hSHigh hw, ((Finset.mem_filter.mp hzB).2 w hw).symm⟩⟩
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hBadS_le : (BadS.card : ℝ) ≤ ((D_R * D : ℝ) * T' ^ t) / (t.factorial : ℝ) := by
    have h1 : BadS.card ≤ ∑ z ∈ BadZ,
        (((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card).choose t := by
      calc BadS.card
          ≤ (BadZ.biUnion (fun z =>
              ((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).powersetCard t)).card :=
            Finset.card_le_card hBadS_cover
        _ ≤ ∑ z ∈ BadZ,
              (((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).powersetCard t).card :=
            Finset.card_biUnion_le
        _ = ∑ z ∈ BadZ,
              (((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card).choose t :=
            Finset.sum_congr rfl fun z _ => Finset.card_powersetCard t _
    have h1r : (BadS.card : ℝ) ≤ ∑ z ∈ BadZ,
        ((((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card).choose t : ℝ) := by
      exact_mod_cast h1
    have hterm : ∀ z ∈ BadZ,
        ((((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card).choose t : ℝ) ≤
          T' ^ t / (t.factorial : ℝ) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzEr, hzNotNy, _⟩
      have hcd_le : (((High.filter (J₀.Adj x₀)) ∩ (High.filter (J₀.Adj z))).card : ℝ) ≤ T' := by
        by_contra hgt
        push Not at hgt
        exact hzNotNy (Finset.mem_filter.mpr ⟨hzEr, hgt⟩)
      exact (choose_le_pow_div_factorial _ t).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcd_le t) hfact_pos.le)
    calc (BadS.card : ℝ)
        ≤ ∑ _z ∈ BadZ, (T' ^ t / (t.factorial : ℝ)) := h1r.trans (Finset.sum_le_sum hterm)
      _ = (BadZ.card : ℝ) * (T' ^ t / (t.factorial : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D_R * D : ℝ) * (T' ^ t / (t.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hBadZ_card
      _ = ((D_R * D : ℝ) * T' ^ t) / (t.factorial : ℝ) := by ring
  have hTot_ge : ((m / 2) ^ t) / (t.factorial : ℝ) ≤ ((C_x.powersetCard t).card : ℝ) := by
    rw [Finset.card_powersetCard]
    have htC : t ≤ C_x.card := by
      have : (t : ℝ) ≤ (C_x.card : ℝ) := by linarith
      exact_mod_cast this
    have hm2 : m / 2 ≤ (C_x.card : ℝ) - (t : ℝ) := by linarith
    have hm2_nn : 0 ≤ m / 2 := by linarith
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm2_nn hm2 t) hfact_pos.le).trans
      (choose_ge_sub_pow_div_factorial htC)
  have hpart : ((C_x.powersetCard t).filter (fun S => S ∈ starVarSet J₀ High Low T q t)).card +
      BadS.card = (C_x.powersetCard t).card := by
    have h1 : BadS = (C_x.powersetCard t) \
        ((C_x.powersetCard t).filter (fun S => S ∈ starVarSet J₀ High Low T q t)) := by
      ext S; simp only [BadS, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [h1, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hpart_r : (((C_x.powersetCard t).filter
        (fun S => S ∈ starVarSet J₀ High Low T q t)).card : ℝ) + (BadS.card : ℝ) =
      ((C_x.powersetCard t).card : ℝ) := by
    exact_mod_cast hpart
  have hbad_half : ((D_R * D : ℝ) * T' ^ t) / (t.factorial : ℝ) ≤
      ((1 / 2) * (m / 2) ^ t) / (t.factorial : ℝ) :=
    div_le_div_of_nonneg_right hbad_small hfact_pos.le
  have hdiv_eq : ((m / 2) ^ t) / (t.factorial : ℝ) - ((1 / 2) * (m / 2) ^ t) / (t.factorial : ℝ) =
      ((m / 2) ^ t) / (2 * (t.factorial : ℝ)) := by
    field_simp [hfact_pos.ne']
    ring
  linarith

/-- Lemma 6.3: Per-round contracting `t`-star families. For any candidate list `L_cand ⊆ Low`
satisfying the `s`-tuple common-neighbor lower bound `> T`, and any nonempty `Y ⊆ L_cand`,
there are at least `(T / 8)^t / (2 * t!)` admissible `S ∈ starVarSet` that each leave at most
`(t * ϑ) * |Y|` vertices of `Y` uncovered (and `0` when `|Y| ≤ s`). -/
private lemma good_vars_per_round {N D D_R s q t : ℕ} {T T' : ℝ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hJ₀D : ∀ x, J₀.degree x ≤ D) (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hcodeg : ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q)
    (hDR_pos : 0 < D_R) (hT_pos : 0 < T) (hT_le : T ≤ 2 * (D_R : ℝ))
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hT_t : 8 * (t : ℝ) ≤ T) (hT'0 : 0 ≤ T')
    (hϑ_half : Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hbad_small : (D_R * D : ℝ) * T' ^ t ≤ (1 / 2) * (T / 8) ^ t)
    (L_cand : Finset (Fin N)) (hLsub : L_cand ⊆ Low)
    (htup : ∀ Q ⊆ L_cand, 1 ≤ Q.card → Q.card ≤ s → T < ((commonNbr High J₀ Q).card : ℝ))
    (Y : Finset (Fin N)) (hYsub : Y ⊆ L_cand) (hYne : Y.Nonempty) :
    let ϑ := Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ)
    ∃ GoodS ⊆ starVarSet J₀ High Low T q t,
      ((T / 8) ^ t) / (2 * (t.factorial : ℝ)) ≤ (GoodS.card : ℝ) ∧
      ∀ S ∈ GoodS, ((Y \ starTarget J₀ High Low T S).card : ℝ) ≤ ((t : ℝ) * ϑ) * (Y.card : ℝ) := by
  intro ϑ
  have hϑ0 : 0 ≤ ϑ := by
    have h1 : 1 ≤ 2 * (D_R : ℝ) / T := (one_le_div hT_pos).mpr hT_le
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  have hY_XLow : ∀ y ∈ Y, y ∈ XLow J₀ High Low T := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨hLsub (hYsub hy), ?_⟩
    have hcn := htup {y} (Finset.singleton_subset_iff.mpr (hYsub hy)) (by simp)
      (by rw [Finset.card_singleton]; omega)
    have hset : commonNbr High J₀ {y} = High.filter (J₀.Adj y) := by
      ext w; simp only [commonNbr, Finset.mem_filter, Finset.mem_singleton, forall_eq]
      exact ⟨fun ⟨h, a⟩ => ⟨h, a.symm⟩, fun ⟨h, a⟩ => ⟨h, a.symm⟩⟩
    rw [hset] at hcn
    exact hcn.le
  by_cases hYs : Y.card ≤ s
  · -- Small case |Y| ≤ s: every S ⊆ commonNbr High J₀ Y covers ALL of Y!
    rcases hYne with ⟨x₀, hx₀Y⟩
    let C_Y := commonNbr High J₀ Y
    have hCY_sub : C_Y ⊆ High.filter (J₀.Adj x₀) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwH, hall⟩
      exact Finset.mem_filter.mpr ⟨hwH, (hall x₀ hx₀Y).symm⟩
    have hCY_card : T / 4 ≤ (C_Y.card : ℝ) := by
      have hcn := htup Y hYsub (Finset.card_pos.mpr ⟨x₀, hx₀Y⟩) hYs
      linarith
    let GoodS := (C_Y.powersetCard t).filter (fun S => S ∈ starVarSet J₀ High Low T q t)
    refine ⟨GoodS, fun S hS => (Finset.mem_filter.mp hS).2, ?_, ?_⟩
    · have hfg := filter_good_t_subsets J₀ High Low hJ₀D hlow_deg hcodeg ht
        (by linarith : 2 * (t : ℝ) ≤ T / 4)
        hT'0 (by simpa [show (T / 4) / 2 = T / 8 by ring] using hbad_small)
        x₀ (hY_XLow x₀ hx₀Y) C_Y hCY_sub hCY_card
      simpa [GoodS, show (T / 4) / 2 = T / 8 by ring] using hfg
    · intro S hS
      have hSC : S ⊆ C_Y := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
      have hYsubB : Y ⊆ starTarget J₀ High Low T S := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨hY_XLow y hy, fun w hw => ?_⟩
        exact (Finset.mem_filter.mp (hSC hw)).2 y hy
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hYsubB, Finset.card_empty, Nat.cast_zero]
      positivity
  · -- Large case s < |Y|: apply Lemma 2.5 (centers_for_candidate_list_bipartite)
    push Not at hYs
    have hdeg_Y : ∀ y ∈ Y, ((High.filter (fun x => J₀.Adj x y)).card : ℝ) ≤ (D_R : ℝ) := by
      intro y hy
      have hsub : High.filter (fun x => J₀.Adj x y) ⊆ J₀.neighborFinset y := fun x hx =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hx).2.symm
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (hlow_deg y (hLsub (hYsub hy))))
    have hcn_Y : ∀ Q ∈ Y.powersetCard s,
        T ≤ ((High.filter (fun x => ∀ y ∈ Q, J₀.Adj x y)).card : ℝ) := by
      intro Q hQ
      rcases Finset.mem_powersetCard.mp hQ with ⟨hQY, hQc⟩
      exact (htup Q (hQY.trans hYsub) (by omega) (by omega)).le
    have hCgood_ge := centers_for_candidate_list_bipartite High Y J₀.Adj (Nat.cast_pos.mpr hDR_pos)
      hT_pos hs hYs hdeg_Y (fun Q hQ => by convert hcn_Y Q hQ) (by linarith : ϑ < 1)
    classical
    let C_good := High.filter (fun x => (1 - ϑ) * (Y.card : ℝ) ≤ ((Y.filter (J₀.Adj x)).card : ℝ))
    -- Pigeonhole on Y to find x₀ ∈ Y adjacent to ≥ |C_good| / 2 vertices of C_good
    have hex_x₀ : ∃ x₀ ∈ Y, (C_good.card : ℝ) / 2 ≤ ((C_good.filter (J₀.Adj x₀)).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ y ∈ Y, ((C_good.filter (J₀.Adj y)).card : ℝ) <
          (Y.card : ℝ) * ((C_good.card : ℝ) / 2) := by
        calc ∑ y ∈ Y, ((C_good.filter (J₀.Adj y)).card : ℝ)
            < ∑ _y ∈ Y, ((C_good.card : ℝ) / 2) := Finset.sum_lt_sum_of_nonempty hYne hall
          _ = (Y.card : ℝ) * ((C_good.card : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hdc : ∑ y ∈ Y, (C_good.filter (J₀.Adj y)).card =
          ∑ w ∈ C_good, (Y.filter (J₀.Adj w)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h : J₀.Adj y w
        · simp [h, h.symm]
        · have h' : ¬J₀.Adj w y := fun a => h a.symm
          simp [h, h']
      have hdc_r : ∑ y ∈ Y, ((C_good.filter (J₀.Adj y)).card : ℝ) =
          ∑ w ∈ C_good, ((Y.filter (J₀.Adj w)).card : ℝ) := by exact_mod_cast hdc
      have hsum_ge : (C_good.card : ℝ) * ((1 - ϑ) * (Y.card : ℝ)) ≤
          ∑ w ∈ C_good, ((Y.filter (J₀.Adj w)).card : ℝ) := by
        calc (C_good.card : ℝ) * ((1 - ϑ) * (Y.card : ℝ))
            = ∑ _w ∈ C_good, ((1 - ϑ) * (Y.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ C_good, ((Y.filter (J₀.Adj w)).card : ℝ) :=
              Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      have h12 : (1 / 2 : ℝ) ≤ 1 - ϑ := by linarith
      have hmid : (Y.card : ℝ) * ((C_good.card : ℝ) / 2) ≤
          (C_good.card : ℝ) * ((1 - ϑ) * (Y.card : ℝ)) := by
        have h1 : (C_good.card : ℝ) / 2 ≤ (1 - ϑ) * (C_good.card : ℝ) := by
          nlinarith [h12, Nat.cast_nonneg (α := ℝ) C_good.card]
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) Y.card)
        linarith
      linarith
    rcases hex_x₀ with ⟨x₀, hx₀Y, hx₀_deg⟩
    let C_x := C_good.filter (J₀.Adj x₀)
    have hCx_sub : C_x ⊆ High.filter (J₀.Adj x₀) := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwC, hadj⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwC).1, hadj⟩
    have hCx_card : T / 4 ≤ (C_x.card : ℝ) := by linarith
    let GoodS := (C_x.powersetCard t).filter (fun S => S ∈ starVarSet J₀ High Low T q t)
    refine ⟨GoodS, fun S hS => (Finset.mem_filter.mp hS).2, ?_, ?_⟩
    · have hfg := filter_good_t_subsets J₀ High Low hJ₀D hlow_deg hcodeg ht
        (by linarith : 2 * (t : ℝ) ≤ T / 4)
        hT'0 (by simpa [show (T / 4) / 2 = T / 8 by ring] using hbad_small)
        x₀ (hY_XLow x₀ hx₀Y) C_x hCx_sub hCx_card
      simpa [GoodS, show (T / 4) / 2 = T / 8 by ring] using hfg
    · intro S hS
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1 with ⟨hSCx, hScard⟩
      have hmiss_sub : Y \ starTarget J₀ High Low T S ⊆
          S.biUnion (fun w => Y.filter (fun y => ¬J₀.Adj w y)) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyNot⟩
        simp only [starTarget, Finset.mem_filter, hY_XLow y hyY, true_and] at hyNot
        push Not at hyNot
        rcases hyNot with ⟨w, hwS, hnot⟩
        exact Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨hyY, hnot⟩⟩
      have hper_w : ∀ w ∈ S,
          ((Y.filter (fun y => ¬J₀.Adj w y)).card : ℝ) ≤ ϑ * (Y.card : ℝ) := by
        intro w hw
        have hwGood : w ∈ C_good := (Finset.mem_filter.mp (hSCx hw)).1
        have hge : (1 - ϑ) * (Y.card : ℝ) ≤ ((Y.filter (J₀.Adj w)).card : ℝ) :=
          (Finset.mem_filter.mp hwGood).2
        have hpart :
            (Y.filter (J₀.Adj w)).card + (Y.filter (fun y => ¬J₀.Adj w y)).card = Y.card := by
          have h1 : Y.filter (fun y => ¬J₀.Adj w y) = Y \ Y.filter (J₀.Adj w) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
          rw [h1, add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hpart_r : ((Y.filter (J₀.Adj w)).card : ℝ) +
            ((Y.filter (fun y => ¬J₀.Adj w y)).card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hpart
        linarith
      have h1 : (Y \ starTarget J₀ High Low T S).card ≤
          ∑ w ∈ S, (Y.filter (fun y => ¬J₀.Adj w y)).card :=
        (Finset.card_le_card hmiss_sub).trans Finset.card_biUnion_le
      have h1r : ((Y \ starTarget J₀ High Low T S).card : ℝ) ≤
          ∑ w ∈ S, ((Y.filter (fun y => ¬J₀.Adj w y)).card : ℝ) := by exact_mod_cast h1
      calc ((Y \ starTarget J₀ High Low T S).card : ℝ)
          ≤ ∑ w ∈ S, ((Y.filter (fun y => ¬J₀.Adj w y)).card : ℝ) := h1r
        _ ≤ ∑ _w ∈ S, (ϑ * (Y.card : ℝ)) := Finset.sum_le_sum hper_w
        _ = (S.card : ℝ) * (ϑ * (Y.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((t : ℝ) * ϑ) * (Y.card : ℝ) := by rw [hScard]; ring

open scoped Classical in
open scoped Classical in
/-- Generic conditioning step on a `ProdDist`: if `Ev_r` depends only on `S_prev` and for every
prefix `ω₁` satisfying `Ev_r` either `Ev_succ` always holds or there is a disjoint set `T_set` of
at least `m` coordinates whose hit implies `Ev_succ`, then `α * prob P Ev_r ≤ prob P Ev_succ`. -/
private lemma prodDist_cond_hit_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p m α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : α ≤ min (1 / 2) (p * m / 2))
    (S_prev : Finset ι)
    (Ev_r Ev_succ : (ι → Bool) → Prop)
    (hdep : DependsOn S_prev Ev_r)
    (hstep : ∀ ω₁ : ∀ _ : { i // i ∈ S_prev }, Bool,
      (∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)) →
      (∀ ω₂, Ev_succ (mergeAssign S_prev ω₁ ω₂)) ∨
      ∃ T_set : Finset ι, (∀ i ∈ T_set, i ∉ S_prev) ∧ m ≤ (T_set.card : ℝ) ∧
        ∀ ω₂ : ∀ _ : { i // i ∉ S_prev }, Bool,
          (∃ i : { i // i ∉ S_prev }, i.1 ∈ T_set ∧ ω₂ i = true) →
          Ev_succ (mergeAssign S_prev ω₁ ω₂)) :
    let P : ProdDist ι (fun _ => Bool) :=
      bernoulliDist (fun _ => p) (fun _ => hp0) (fun _ => hp1)
    α * prob P Ev_r ≤ prob P Ev_succ := by
  intro P
  have hα1 : α ≤ 1 := (hα.trans (min_le_left _ _)).trans (by norm_num)
  have hcond : ∀ ω₁ : ∀ i : { i // i ∈ S_prev }, Bool,
      (∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)) →
      α ≤ ∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
        if Ev_succ (mergeAssign S_prev ω₁ ω₂) then
          ∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i) else 0 := by
    intro ω₁ hE
    rcases hstep ω₁ hE with hall_succ | ⟨T_set, hT_disj, hT_card, hhit_implies⟩
    · calc α ≤ 1 := hα1
        _ = ∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
              ∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i) :=
            (sum_prod_part_one P (fun i => i ∉ S_prev)).symm
        _ = _ := Finset.sum_congr rfl fun ω₂ _ => by rw [ite_eq_left (hall_succ ω₂)]
    · let P_sub : ProdDist { i // i ∉ S_prev } (fun _ => Bool) :=
        bernoulliDist (fun _ => p) (fun _ => hp0) (fun _ => hp1)
      let T_sub : Finset { i // i ∉ S_prev } :=
        Finset.univ.filter (fun i => i.1 ∈ T_set)
      have hTsub_card : T_sub.card = T_set.card :=
        Finset.card_bij (fun i _ => i.1) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, hT_disj i hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      have hprob_hit : α ≤ prob P_sub (fun ω₂ => ∃ i ∈ T_sub, ω₂ i = true) := by
        have hcompl : prob P_sub (fun ω₂ => ∃ i ∈ T_sub, ω₂ i = true) =
            1 - prob P_sub (fun ω₂ => ∀ i ∈ T_sub, ω₂ i = false) := by
          have heq : prob P_sub (fun ω₂ => ∀ i ∈ T_sub, ω₂ i = false) =
              prob P_sub (fun ω₂ => ¬∃ i ∈ T_sub, ω₂ i = true) :=
            prob_congr P_sub fun ω₂ => by
              push Not
              exact ⟨fun h i hi => by rw [h i hi]; decide,
                fun h i hi => by
                  cases hval : ω₂ i with
                  | false => rfl
                  | true => exact absurd hval (h i hi)⟩
          rw [heq, prob_compl]
          ring
        rw [hcompl]
        have hbf := prob_bernoulli_all_false (fun _ : { i // i ∉ S_prev } => p)
          (fun _ => hp0) (fun _ => hp1) T_sub
        have hbf' : prob P_sub (fun ω₂ => ∀ i ∈ T_sub, ω₂ i = false) =
            ∏ _i ∈ T_sub, (1 - p) := by
          rw [← hbf]
        rw [hbf', Finset.prod_const, hTsub_card]
        have hpow_le : (1 - p) ^ T_set.card ≤ Real.exp (-(p * (T_set.card : ℝ))) := by
          calc (1 - p) ^ T_set.card
              ≤ (Real.exp (-p)) ^ T_set.card :=
                pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) _
            _ = Real.exp (-(p * (T_set.card : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
        have hmin := min_half_le_one_sub_exp_neg (x := p * (T_set.card : ℝ)) (by positivity)
        have hmono_min : α ≤ min (1 / 2) (p * (T_set.card : ℝ) / 2) := by
          refine le_min (hα.trans (min_le_left _ _)) ?_
          refine (hα.trans (min_le_right _ _)).trans ?_
          have := mul_le_mul_of_nonneg_left hT_card hp0
          linarith
        linarith
      refine hprob_hit.trans ?_
      unfold prob prodWeight
      refine Finset.sum_le_sum fun ω₂ _ => ?_
      have hpmf_eq : (∏ i : { i // i ∉ S_prev }, P_sub.pmf i (ω₂ i)) =
          ∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i) :=
        Finset.prod_congr rfl fun _ _ => rfl
      rw [hpmf_eq]
      by_cases hhit : ∃ i ∈ T_sub, ω₂ i = true
      · rcases hhit with ⟨i, hiSub, hiTrue⟩
        rw [ite_eq_left ⟨i, hiSub, hiTrue⟩,
          ite_eq_left (hhit_implies ω₂ ⟨i, (Finset.mem_filter.mp hiSub).2, hiTrue⟩)]
      · rw [ite_eq_right hhit]
        split_ifs
        · exact Finset.prod_nonneg fun i _ => P.nonneg i.1 (ω₂ i)
        · exact le_rfl
  have hsplit_succ : prob P Ev_succ =
      ∑ ω₁ : ∀ i : { i // i ∈ S_prev }, Bool,
        (∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i)) *
          (∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
            if Ev_succ (mergeAssign S_prev ω₁ ω₂) then
              ∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i) else 0) := by
    unfold prob
    rw [← Equiv.sum_comp (splitEquiv S_prev), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    simp only [splitEquiv, Equiv.coe_fn_mk, prodWeight_merge]
    split_ifs <;> ring
  have hsplit_r : prob P Ev_r =
      ∑ ω₁ : ∀ i : { i // i ∈ S_prev }, Bool,
        if (∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)) then
          ∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i) else 0 := by
    unfold prob
    rw [← Equiv.sum_comp (splitEquiv S_prev), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hconst : ∀ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
        Ev_r (mergeAssign S_prev ω₁ ω₂) ↔ ∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0) := by
      intro ω₂
      constructor
      · intro h; exact ⟨ω₂, h⟩
      · rintro ⟨ω₂_0, h0⟩
        exact (hdep (mergeAssign S_prev ω₁ ω₂) (mergeAssign S_prev ω₁ ω₂_0)
          (fun i hi => by simp [mergeAssign, hi])).mpr h0
    by_cases hE : ∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)
    · rw [ite_eq_left hE]
      calc ∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
            (if Ev_r (mergeAssign S_prev ω₁ ω₂) then
              prodWeight P (mergeAssign S_prev ω₁ ω₂) else 0)
          = ∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
              (∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i)) *
              (∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i)) :=
            Finset.sum_congr rfl fun ω₂ _ => by
              rw [ite_eq_left ((hconst ω₂).mpr hE), prodWeight_merge]
        _ = (∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i)) *
              ∑ ω₂ : ∀ i : { i // i ∉ S_prev }, Bool,
                ∏ i : { i // i ∉ S_prev }, P.pmf i.1 (ω₂ i) := (Finset.mul_sum _ _ _).symm
        _ = ∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i) := by
            rw [sum_prod_part_one P (fun i => i ∉ S_prev), mul_one]
    · rw [ite_eq_right hE]
      refine Finset.sum_eq_zero fun ω₂ _ => ?_
      split_ifs with h
      · exact absurd ((hconst ω₂).mp h) hE
      · rfl
  rw [hsplit_r, hsplit_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω₁ _ => ?_
  have hp1_nn : 0 ≤ ∏ i : { i // i ∈ S_prev }, P.pmf i.1 (ω₁ i) :=
    Finset.prod_nonneg fun i _ => P.nonneg i.1 (ω₁ i)
  by_cases hE : ∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)
  · rw [ite_eq_left hE, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcond ω₁ hE) hp1_nn
  · rw [ite_eq_right hE, mul_zero]
    refine mul_nonneg hp1_nn (Finset.sum_nonneg fun ω₂ _ => ?_)
    split_ifs
    · exact Finset.prod_nonneg fun i _ => P.nonneg i.1 (ω₂ i)
    · exact le_rfl

open scoped Classical in
/-- Lemma 6.4: Multi-round Bernoulli induction. Under `h` independent rounds of marking
`S ∈ starVarSet` with probability `p_int`, any surviving candidate list `Y₀` of size `< ℓ₁`
is fully blocked with probability at least `α ^ h`. -/
private lemma prob_fully_blocked_ge {N D D_R ℓ₁ s q t h : ℕ} {T T' p_int : ℝ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hJ₀D : ∀ x, J₀.degree x ≤ D) (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hcodeg : ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q)
    (hDR_pos : 0 < D_R) (hT_pos : 0 < T) (hT_le : T ≤ 2 * (D_R : ℝ))
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hh : 1 ≤ h) (hT_t : 8 * (t : ℝ) ≤ T) (hT'0 : 0 ≤ T')
    (hp0 : 0 ≤ p_int) (hp1 : p_int ≤ 1)
    (hϑ_half : Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hbad_small : (D_R * D : ℝ) * T' ^ t ≤ (1 / 2) * (T / 8) ^ t)
    (hγ_pow : ((t : ℝ) * (Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ))) ^ h * (ℓ₁ : ℝ) ≤ 1)
    (Y₀ : Finset (Fin N)) (hYsub : Y₀ ⊆ Low) (hYlt : Y₀.card < ℓ₁)
    (htup : ∀ Q ⊆ Y₀, 1 ≤ Q.card → Q.card ≤ s → T < ((commonNbr High J₀ Q).card : ℝ)) :
    let Var := { S // S ∈ starVarSet J₀ High Low T q t }
    let P_int : ProdDist (Fin h × Var) (fun _ => Bool) :=
      bernoulliDist (fun _ => p_int) (fun _ => hp0) (fun _ => hp1)
    let α : ℝ := min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)
    α ^ h ≤ prob P_int (fun ω => FullyBlocked J₀ High Low T ω Y₀) := by
  intro Var P_int α
  let ϑ : ℝ := Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ)
  let γ : ℝ := (t : ℝ) * ϑ
  have hϑ0 : 0 ≤ ϑ :=
    div_nonneg (Real.log_nonneg ((one_le_div hT_pos).mpr hT_le)) (Nat.cast_nonneg _)
  have hγ0 : 0 ≤ γ := mul_nonneg (Nat.cast_nonneg _) hϑ0
  have hα0 : 0 ≤ α := le_min (by norm_num) (by positivity)
  let rem (r : ℕ) (ω : Fin h × Var → Bool) : Finset (Fin N) :=
    Y₀.filter (fun y => ∀ j : Fin h, j.1 < r → ∀ S : Var, ω (j, S) = true →
      y ∉ starTarget J₀ High Low T S.1)
  have hind : ∀ r : ℕ, r ≤ h →
      α ^ r ≤ prob P_int (fun ω => ((rem r ω).card : ℝ) ≤ γ ^ r * (Y₀.card : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hall : prob P_int (fun ω => ((rem 0 ω).card : ℝ) ≤ γ ^ 0 * (Y₀.card : ℝ)) = 1 := by
        have h1 : ∀ ω, ((rem 0 ω).card : ℝ) ≤ (Y₀.card : ℝ) := fun ω =>
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        unfold prob
        simp [pow_zero, h1, sum_prodWeight_eq_one]
      rw [pow_zero, hall]
    | succ r ih =>
      intro hr
      have hr_lt : r < h := Nat.lt_of_succ_le hr
      let j₀ : Fin h := ⟨r, hr_lt⟩
      let S_prev : Finset (Fin h × Var) := Finset.univ.filter (fun p => p.1.1 < r)
      let Ev_r : (Fin h × Var → Bool) → Prop :=
        fun ω => ((rem r ω).card : ℝ) ≤ γ ^ r * (Y₀.card : ℝ)
      let Ev_succ : (Fin h × Var → Bool) → Prop :=
        fun ω => ((rem (r + 1) ω).card : ℝ) ≤ γ ^ (r + 1) * (Y₀.card : ℝ)
      have hrem_dep : ∀ ω₁ ω₂ : Fin h × Var → Bool,
          (∀ p ∈ S_prev, ω₁ p = ω₂ p) → rem r ω₁ = rem r ω₂ := by
        intro ω₁ ω₂ hEq
        ext y
        simp only [rem, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        constructor <;> intro hall j hj S hω
        · rw [← hEq (j, S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)] at hω
          exact hall j hj S hω
        · rw [hEq (j, S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)] at hω
          exact hall j hj S hω
      have hdep_Evr : DependsOn S_prev Ev_r := fun ω₁ ω₂ hEq => by
        dsimp only [Ev_r]
        rw [hrem_dep ω₁ ω₂ hEq]
      have hstep : ∀ ω₁ : ∀ p : { p // p ∈ S_prev }, Bool,
          (∃ ω₂_0, Ev_r (mergeAssign S_prev ω₁ ω₂_0)) →
          (∀ ω₂, Ev_succ (mergeAssign S_prev ω₁ ω₂)) ∨
          ∃ T_set : Finset (Fin h × Var), (∀ p ∈ T_set, p ∉ S_prev) ∧
            (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) ≤ (T_set.card : ℝ) ∧
            ∀ ω₂ : ∀ p : { p // p ∉ S_prev }, Bool,
              (∃ p : { p // p ∉ S_prev }, p.1 ∈ T_set ∧ ω₂ p = true) →
              Ev_succ (mergeAssign S_prev ω₁ ω₂) := by
        intro ω₁ ⟨ω₂_0, hEvr⟩
        let Y_cur := rem r (mergeAssign S_prev ω₁ ω₂_0)
        have hY_eq : ∀ ω₂, rem r (mergeAssign S_prev ω₁ ω₂) = Y_cur := fun ω₂ =>
          hrem_dep _ _ fun p hp => by simp [mergeAssign, hp]
        by_cases hYemp : Y_cur = ∅
        · left
          intro ω₂
          dsimp only [Ev_succ]
          have hsub : rem (r + 1) (mergeAssign S_prev ω₁ ω₂) ⊆
              rem r (mergeAssign S_prev ω₁ ω₂) := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hy0, hall⟩
            exact Finset.mem_filter.mpr ⟨hy0, fun j hj => hall j (by omega)⟩
          rw [hY_eq ω₂, hYemp, Finset.subset_empty] at hsub
          rw [hsub, Finset.card_empty, Nat.cast_zero]
          positivity
        · right
          have hYne : Y_cur.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYemp
          rcases good_vars_per_round J₀ High Low hJ₀D hlow_deg hcodeg hDR_pos hT_pos hT_le hs ht
              hT_t hT'0 hϑ_half hbad_small Y₀ hYsub htup Y_cur (Finset.filter_subset _ _) hYne with
            ⟨GoodS, hGoodSub, hGoodCard, hGoodShrink⟩
          let T_set : Finset (Fin h × Var) :=
            Finset.univ.filter (fun p : Fin h × Var => p.1 = j₀ ∧ p.2.1 ∈ GoodS)
          have hT_disj : ∀ p ∈ T_set, p ∉ S_prev := by
            intro p hp hprev
            have h1 : p.1 = j₀ := (Finset.mem_filter.mp hp).2.1
            have h2 : p.1.1 < r := (Finset.mem_filter.mp hprev).2
            rw [h1] at h2
            exact lt_irrefl r h2
          have hT_card : T_set.card = GoodS.card := by
            refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
            · intro p hp; exact (Finset.mem_filter.mp hp).2.2
            · intro p₁ hp₁ p₂ hp₂ heq
              apply Prod.ext
              · exact (Finset.mem_filter.mp hp₁).2.1.trans (Finset.mem_filter.mp hp₂).2.1.symm
              · exact Subtype.ext heq
            · intro S hS
              exact ⟨(j₀, ⟨S, hGoodSub hS⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hS⟩, rfl⟩
          refine ⟨T_set, hT_disj, by rwa [hT_card], ?_⟩
          intro ω₂ ⟨p, hpT, hpTrue⟩
          dsimp only [Ev_succ]
          have hpj : p.1.1 = j₀ := (Finset.mem_filter.mp hpT).2.1
          have hpG : p.1.2.1 ∈ GoodS := (Finset.mem_filter.mp hpT).2.2
          have hsub : rem (r + 1) (mergeAssign S_prev ω₁ ω₂) ⊆
              Y_cur \ starTarget J₀ High Low T p.1.2.1 := by
            intro y hy
            have hy_r : y ∈ Y_cur := by
              rw [← hY_eq ω₂]
              rcases Finset.mem_filter.mp hy with ⟨hy0, hall⟩
              exact Finset.mem_filter.mpr ⟨hy0, fun j hj => hall j (by omega)⟩
            have hy_notB : y ∉ starTarget J₀ High Low T p.1.2.1 := by
              have hall := (Finset.mem_filter.mp hy).2
              have hωp : (mergeAssign S_prev ω₁ ω₂ : Fin h × Var → Bool) (j₀, p.1.2) = true := by
                have hpeq : (j₀, p.1.2) = p.1 := Prod.ext hpj.symm rfl
                rw [hpeq]
                simp [mergeAssign, p.2, hpTrue]
              exact hall j₀ (Nat.lt_succ_self r) p.1.2 hωp
            exact Finset.mem_sdiff.mpr ⟨hy_r, hy_notB⟩
          have hle1 : ((rem (r + 1) (mergeAssign S_prev ω₁ ω₂)).card : ℝ) ≤
              ((Y_cur \ starTarget J₀ High Low T p.1.2.1).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          have hle2 := hGoodShrink p.1.2.1 hpG
          have hle3 : γ * (Y_cur.card : ℝ) ≤ γ * (γ ^ r * (Y₀.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hEvr hγ0
          have hpow : γ * (γ ^ r * (Y₀.card : ℝ)) = γ ^ (r + 1) * (Y₀.card : ℝ) := by
            rw [pow_succ']; ring
          linarith
      have hge : α * prob P_int Ev_r ≤ prob P_int Ev_succ :=
        prodDist_cond_hit_step hp0 hp1 le_rfl S_prev Ev_r Ev_succ hdep_Evr hstep
      calc α ^ (r + 1) = α * α ^ r := pow_succ' α r
        _ ≤ α * prob P_int Ev_r := mul_le_mul_of_nonneg_left (ih (by omega)) hα0
        _ ≤ prob P_int Ev_succ := hge
  refine (hind h le_rfl).trans (prob_mono P_int fun ω hle => ?_)
  have hrem_zero : (rem h ω).card = 0 := by
    have hlt1 : ((rem h ω).card : ℝ) < 1 := by
      by_cases hγz : γ = 0
      · rw [hγz, zero_pow (by omega : h ≠ 0), zero_mul] at hle
        linarith
      · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
        have hYlt_r : (Y₀.card : ℝ) < (ℓ₁ : ℝ) := Nat.cast_lt.mpr hYlt
        have hmul : γ ^ h * (Y₀.card : ℝ) < γ ^ h * (ℓ₁ : ℝ) :=
          mul_lt_mul_of_pos_left hYlt_r (pow_pos hγpos h)
        linarith
    have : (rem h ω).card < 1 := by exact_mod_cast hlt1
    omega
  have hrem_emp : rem h ω = ∅ := Finset.card_eq_zero.mp hrem_zero
  intro y hy
  by_contra hnone
  push Not at hnone
  have hy_in : y ∈ rem h ω :=
    Finset.mem_filter.mpr ⟨hy, fun j _ S hω => hnone j S hω⟩
  rw [hrem_emp] at hy_in
  exact Finset.notMem_empty y hy_in

open scoped Classical in
/-- Lemma 6.5: Counting valid seeds `σ` whose dependency set touches a fixed variable `(r₀, S₀)`.
Every such seed maps some `l₀ ∈ σ.Z` to a `J₀`-neighbor `w₀` of some `y ∈ starTarget S₀`,
giving at most `q * D_R * k * z_max * (8 * D ^ 2) ^ z_max` seeds. -/
private lemma card_seeds_using_var_le {k N d D D_R ℓ₁ s q t z_max : ℕ} {p_s ε T : ℝ}
    (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (FL FR : Finset (Fin k))
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (High Low : Finset (Fin N))
    (hFD : ∀ x, F.degree x ≤ D) (hJ₁D : ∀ x, J₁.degree x ≤ D)
    (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (_hz_pos : 1 ≤ z_max)
    (hp0 : 0 < p_s) (hε1 : ε < 1 / 4)
    (S₀ : Finset (Fin N)) (hS₀ : S₀ ∈ starVarSet J₀ High Low T q t) :
    let _ : Fintype (SeedCfg k N) := Fintype.ofFinite (SeedCfg k N)
    (Finset.univ.filter (fun σ : SeedCfg k N =>
      IsValidSeed F J₁ z_max σ ∧
      ∃ v ∈ (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1,
        ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T S₀))).card ≤
      q * D_R * k * z_max * (8 * D ^ 2) ^ z_max := by
  classical
  let _ : Fintype (SeedCfg k N) := Fintype.ofFinite (SeedCfg k N)
  let SeedHit : Finset (SeedCfg k N) := Finset.univ.filter (fun σ : SeedCfg k N =>
    IsValidSeed F J₁ z_max σ ∧
    ∃ v ∈ (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1,
      ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T S₀))
  -- Every σ ∈ SeedHit has y ∈ starTarget S₀, w₀ ∈ J₀.neighborFinset y, l₀ ∈ σ.Z, σ.ψ l₀ = some w₀
  have hanchor : ∀ σ ∈ SeedHit,
      ∃ y ∈ starTarget J₀ High Low T S₀,
        ∃ w₀ ∈ J₀.neighborFinset y,
          ∃ l₀ : Fin k, l₀ ∈ σ.Z ∧ σ.ψ l₀ = some w₀ := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hval, v, hvM, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hyC, hyB⟩
    have hmatch := (maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
    have hvT := (hmatch.1 v hvM).1
    have hfrac := (Finset.mem_filter.mp hyC).2
    have hflag_pos : (0 : ℝ) < ((flaggedHighNbrs F FL High σ v).card : ℝ) := by
      have : 0 < p_s * (d : ℝ) / 3 := by positivity
      linarith [hvT.2.2]
    have hhit_pos : (0 : ℝ) <
        (((flaggedHighNbrs F FL High σ v).filter
          (fun l => ∃ w, σ.ψ l = some w ∧ J₀.Adj w y)).card : ℝ) := by
      have : 0 < (1 - 4 * ε) * ((flaggedHighNbrs F FL High σ v).card : ℝ) :=
        mul_pos (by linarith) hflag_pos
      linarith
    rcases Finset.card_pos.mp (by exact_mod_cast hhit_pos) with ⟨l₀, hl₀⟩
    rcases Finset.mem_filter.mp hl₀ with ⟨hl₀F, w₀, hψl₀, hadj⟩
    have hl₀Z : l₀ ∈ σ.Z := hval.2.2.2.1 (Finset.mem_filter.mp hl₀F).1
    exact ⟨y, hyB, w₀, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, l₀, hl₀Z, hψl₀⟩
  -- For fixed (l₀, w₀, z), count valid seeds with σ.Z.card = z, l₀ ∈ σ.Z, σ.ψ l₀ = some w₀
  have hper_anchor : ∀ (l₀ : Fin k) (w₀ : Fin N) (z : ℕ), 1 ≤ z → z ≤ z_max →
      (Finset.univ.filter (fun σ : SeedCfg k N =>
        IsValidSeed F J₁ z_max σ ∧ σ.Z.card = z ∧ l₀ ∈ σ.Z ∧ σ.ψ l₀ = some w₀)).card ≤
        (8 * D ^ 2) ^ z_max := by
    intro l₀ w₀ z hz1 hzmax
    let Zset : Finset (Finset (Fin k)) :=
      Finset.univ.filter (fun Z => Z.card = z ∧ l₀ ∈ Z ∧ (inducedFin F Z).Connected)
    have hZset_card : Zset.card ≤ (4 * D) ^ (z - 1) :=
      card_connected_finsets_containing_le F D hFD l₀ z hz1
    let fiber (Z : Finset (Fin k)) : Finset (SeedCfg k N) :=
      Finset.univ.filter (fun σ : SeedCfg k N =>
        IsValidSeed F J₁ z_max σ ∧ σ.Z = Z ∧ σ.ψ l₀ = some w₀)
    have hsub : Finset.univ.filter (fun σ : SeedCfg k N =>
        IsValidSeed F J₁ z_max σ ∧ σ.Z.card = z ∧ l₀ ∈ σ.Z ∧ σ.ψ l₀ = some w₀) ⊆
        Zset.biUnion fiber := by
      intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hval, hZc, hl₀Z, hψ⟩
      exact Finset.mem_biUnion.mpr ⟨σ.Z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZc, hl₀Z, hval.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, rfl, hψ⟩⟩
    have hfiber_card : ∀ Z ∈ Zset, (fiber Z).card ≤ 2 ^ z * D ^ (z - 1) := by
      intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨hZc, hl₀Z, hZconn⟩
      have hl₀_idx_ex : ∃ i : Fin Z.card, Z.orderEmbOfFin rfl i = l₀ := by
        have hmem : l₀ ∈ Set.range (Z.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hl₀Z
        exact hmem
      rcases hl₀_idx_ex with ⟨i₀, hi₀⟩
      let Copies := { φ : (inducedFin F Z).Copy J₁ // φ i₀ = w₀ }
      have hfin_C : Finite Copies :=
        Finite.of_injective (fun c : Copies => (c.1 : Fin Z.card → Fin N))
          (fun a b h => Subtype.ext (SimpleGraph.Copy.ext (congrFun h)))
      let _ : Fintype Copies := Fintype.ofFinite Copies
      have hC_card : Fintype.card Copies ≤ D ^ (z - 1) := by
        rw [← Nat.card_eq_fintype_card, ← hZc]
        exact card_copy_fixing_vertex_le (inducedFin F Z) J₁ hZconn D hJ₁D i₀ w₀
      -- Inject fiber Z into Z.powerset ×ˢ (Finset.univ : Finset Copies)
      have hmk : ∀ σ ∈ fiber Z,
          ∃ φ : Copies, ∀ i : Fin Z.card, σ.ψ (Z.orderEmbOfFin rfl i) = some (φ.1 i) := by
        intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hval, hZeq, hψl₀⟩
        have hsome : ∀ i : Fin Z.card, ∃ w, σ.ψ (Z.orderEmbOfFin rfl i) = some w := fun i =>
          Option.isSome_iff_exists.mp
            ((hval.2.2.2.2.1 (Z.orderEmbOfFin rfl i)).mpr
              (hZeq ▸ Finset.orderEmbOfFin_mem Z rfl i))
        choose f hf using hsome
        have hfinj : Function.Injective f := by
          intro a b hab
          have h1 : σ.ψ (Z.orderEmbOfFin rfl a) = σ.ψ (Z.orderEmbOfFin rfl b) := by
            rw [hf a, hf b, hab]
          have heq := hval.2.2.2.2.2.1 _ (hZeq ▸ Finset.orderEmbOfFin_mem Z rfl a)
            _ (hZeq ▸ Finset.orderEmbOfFin_mem Z rfl b) h1
          exact (Z.orderEmbOfFin rfl).injective heq
        have hfhom : ∀ {a b : Fin Z.card}, (inducedFin F Z).Adj a b → J₁.Adj (f a) (f b) := by
          intro a b hab
          rcases hval.2.2.2.2.2.2 _ (hZeq ▸ Finset.orderEmbOfFin_mem Z rfl a)
              _ (hZeq ▸ Finset.orderEmbOfFin_mem Z rfl b) hab with ⟨x, y, hx, hy, hxy⟩
          rw [hf a] at hx; rw [hf b] at hy
          rw [Option.some.inj hx, Option.some.inj hy]
          exact hxy
        have hfi₀ : f i₀ = w₀ := by
          have h1 := hf i₀
          rw [hi₀, hψl₀] at h1
          exact (Option.some.inj h1).symm
        exact ⟨⟨⟨⟨f, hfhom⟩, hfinj⟩, hfi₀⟩, hf⟩
      choose g hg using hmk
      by_cases hfib : fiber Z = ∅
      · rw [hfib, Finset.card_empty]; exact Nat.zero_le _
      · rcases Finset.nonempty_iff_ne_empty.mpr hfib with ⟨σ₀, hσ₀⟩
        have hle_prod : (fiber Z).card ≤ (Z.powerset ×ˢ (Finset.univ : Finset Copies)).card := by
          refine Finset.card_le_card_of_injOn
            (fun σ => if h : σ ∈ fiber Z then (σ.S₀, g σ h) else (∅, g σ₀ hσ₀)) ?_ ?_
          · intro σ hσ
            simp only [Finset.mem_coe] at hσ ⊢
            rw [dite_eq_left hσ]
            rcases (Finset.mem_filter.mp hσ).2 with ⟨hval, hZeq, _⟩
            exact Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (hZeq ▸ hval.2.2.2.1), Finset.mem_univ _⟩
          · intro σ₁ hσ₁ σ₂ hσ₂ heq
            simp only [Finset.mem_coe] at hσ₁ hσ₂
            dsimp only at heq
            rw [dite_eq_left hσ₁, dite_eq_left hσ₂] at heq
            have hS₀_eq : σ₁.S₀ = σ₂.S₀ := congrArg Prod.fst heq
            have hg_eq : g σ₁ hσ₁ = g σ₂ hσ₂ := congrArg Prod.snd heq
            rcases (Finset.mem_filter.mp hσ₁).2 with ⟨hval₁, hZ₁, _⟩
            rcases (Finset.mem_filter.mp hσ₂).2 with ⟨hval₂, hZ₂, _⟩
            have hZ_eq : σ₁.Z = σ₂.Z := hZ₁.trans hZ₂.symm
            have hψ_eq : σ₁.ψ = σ₂.ψ := by
              funext x
              by_cases hxZ : x ∈ Z
              · have hmem : x ∈ Set.range (Z.orderEmbOfFin rfl) := by
                  rw [Finset.range_orderEmbOfFin]; exact hxZ
                rcases hmem with ⟨i, rfl⟩
                rw [hg σ₁ hσ₁ i, hg σ₂ hσ₂ i, hg_eq]
              · have h1 : σ₁.ψ x = none := Option.not_isSome_iff_eq_none.mp
                  (fun hs => hxZ (hZ₁ ▸ (hval₁.2.2.2.2.1 x).mp hs))
                have h2 : σ₂.ψ x = none := Option.not_isSome_iff_eq_none.mp
                  (fun hs => hxZ (hZ₂ ▸ (hval₂.2.2.2.2.1 x).mp hs))
                rw [h1, h2]
            cases σ₁; cases σ₂
            simp only at hZ_eq hS₀_eq hψ_eq
            subst hZ_eq; subst hS₀_eq; subst hψ_eq; rfl
        calc (fiber Z).card
            ≤ (Z.powerset ×ˢ (Finset.univ : Finset Copies)).card := hle_prod
          _ = Z.powerset.card * Fintype.card Copies := by
              rw [Finset.card_product, Finset.card_univ]
          _ = 2 ^ z * Fintype.card Copies := by rw [Finset.card_powerset, hZc]
          _ ≤ 2 ^ z * D ^ (z - 1) := Nat.mul_le_mul_left _ hC_card
    calc (Finset.univ.filter (fun σ : SeedCfg k N =>
            IsValidSeed F J₁ z_max σ ∧ σ.Z.card = z ∧ l₀ ∈ σ.Z ∧ σ.ψ l₀ = some w₀)).card
        ≤ (Zset.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ Z ∈ Zset, (fiber Z).card := Finset.card_biUnion_le
      _ ≤ ∑ _Z ∈ Zset, (2 ^ z * D ^ (z - 1)) := Finset.sum_le_sum hfiber_card
      _ = Zset.card * (2 ^ z * D ^ (z - 1)) := by simp
      _ ≤ (4 * D) ^ (z - 1) * (2 ^ z * D ^ (z - 1)) := Nat.mul_le_mul_right _ hZset_card
      _ ≤ (4 * D) ^ z * (2 ^ z * D ^ z) := by
          have h1 : (4 * D) ^ (z - 1) ≤ (4 * D) ^ z :=
            Nat.pow_le_pow_right (by omega) (Nat.sub_le z 1)
          have h2 : D ^ (z - 1) ≤ D ^ z := Nat.pow_le_pow_right (by omega) (Nat.sub_le z 1)
          exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = (8 * D ^ 2) ^ z := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
      _ ≤ (8 * D ^ 2) ^ z_max := Nat.pow_le_pow_right (by positivity) hzmax
  -- Cover SeedHit by (y, w₀, l₀, z)
  let Anch := (starTarget J₀ High Low T S₀).sigma fun y =>
    (J₀.neighborFinset y).sigma fun _w₀ =>
      (Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 z_max
  have hcover : SeedHit ⊆ Anch.biUnion (fun a =>
      Finset.univ.filter (fun σ : SeedCfg k N =>
        IsValidSeed F J₁ z_max σ ∧ σ.Z.card = a.2.2.2 ∧
        a.2.2.1 ∈ σ.Z ∧ σ.ψ a.2.2.1 = some a.2.1)) := by
    intro σ hσ
    rcases hanchor σ hσ with ⟨y, hyB, w₀, hw₀, l₀, hl₀Z, hψl₀⟩
    have hval := (Finset.mem_filter.mp hσ).2.1
    refine Finset.mem_biUnion.mpr ⟨⟨y, ⟨w₀, (l₀, σ.Z.card)⟩⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨hyB, Finset.mem_sigma.mpr ⟨hw₀,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hval.1, hval.2.1⟩⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, rfl, hl₀Z, hψl₀⟩
  have hAnch_card : Anch.card ≤ q * D_R * k * z_max := by
    dsimp only [Anch]
    rw [Finset.card_sigma]
    have hSq : (starTarget J₀ High Low T S₀).card ≤ q := (Finset.mem_filter.mp hS₀).2.2
    calc ∑ y ∈ starTarget J₀ High Low T S₀,
            ((J₀.neighborFinset y).sigma fun _w₀ =>
              (Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 z_max).card
        = ∑ y ∈ starTarget J₀ High Low T S₀, (J₀.neighborFinset y).card * (k * z_max) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_sigma]
            simp [Finset.card_product, Nat.card_Icc]
      _ ≤ ∑ _y ∈ starTarget J₀ High Low T S₀, D_R * (k * z_max) := by
            refine Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ ?_
            exact hlow_deg y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      _ = (starTarget J₀ High Low T S₀).card * (D_R * (k * z_max)) := by simp
      _ ≤ q * (D_R * (k * z_max)) := Nat.mul_le_mul_right _ hSq
      _ = q * D_R * k * z_max := by ring
  calc SeedHit.card
      ≤ (Anch.biUnion (fun a =>
          Finset.univ.filter (fun σ : SeedCfg k N =>
            IsValidSeed F J₁ z_max σ ∧ σ.Z.card = a.2.2.2 ∧
            a.2.2.1 ∈ σ.Z ∧ σ.ψ a.2.2.1 = some a.2.1))).card := Finset.card_le_card hcover
    _ ≤ ∑ a ∈ Anch,
          (Finset.univ.filter (fun σ : SeedCfg k N =>
            IsValidSeed F J₁ z_max σ ∧ σ.Z.card = a.2.2.2 ∧
            a.2.2.1 ∈ σ.Z ∧ σ.ψ a.2.2.1 = some a.2.1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Anch, (8 * D ^ 2) ^ z_max := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hzIcc := (Finset.mem_product.mp (Finset.mem_sigma.mp
            (Finset.mem_sigma.mp ha).2).2).2
          rcases Finset.mem_Icc.mp hzIcc with ⟨hz1, hzmax⟩
          exact hper_anchor a.2.2.1 a.2.1 a.2.2.2 hz1 hzmax
    _ = Anch.card * (8 * D ^ 2) ^ z_max := by simp
    _ ≤ q * D_R * k * z_max * (8 * D ^ 2) ^ z_max := Nat.mul_le_mul_right _ hAnch_card

open scoped Classical in
/-- Helper for Lemma 6.6: Read-`q^2` lower tail for a single valid seed with `|M_dom| ≥ b / 2`. -/
private lemma seed_bad_prob_le {k N d b D D_R ℓ₁ s q t h u : ℕ}
    {p_s ε T T' p_int : ℝ}
    (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (FL FR : Finset (Fin k))
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hJ₀D : ∀ x, J₀.degree x ≤ D) (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hcodeg : ∀ y ∈ Low,
      ((Low.erase y).filter (fun y' =>
        T' < (((High.filter (J₀.Adj y)) ∩ (High.filter (J₀.Adj y'))).card : ℝ))).card < q)
    (hDR_pos : 0 < D_R) (hs : 2 ≤ s) (hq : 1 ≤ q) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hT_pos : 0 < T) (hT_le : T ≤ 2 * (D_R : ℝ)) (hT_t : 8 * (t : ℝ) ≤ T)
    (hT'0 : 0 ≤ T') (hT'T : T' ≤ T) (hp0 : 0 < p_int) (hp1 : p_int ≤ 1)
    (hϑ_half : Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hbad_small : (D_R * D : ℝ) * T' ^ t ≤ (1 / 2) * (T / 8) ^ t)
    (hγ_pow : ((t : ℝ) * (Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ))) ^ h * (ℓ₁ : ℝ) ≤ 1)
    (hu_le : (u : ℝ) ≤
      (min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h * ((b : ℝ) / 2) / 2)
    (σ : SeedCfg k N)
    (hM_ge : (b : ℝ) / 2 ≤ ((maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1.card : ℝ)) :
    let Var := { S // S ∈ starVarSet J₀ High Low T q t }
    let P_int : ProdDist (Fin h × Var) (fun _ => Bool) :=
      bernoulliDist (fun _ => p_int) (fun _ => hp0.le) (fun _ => hp1)
    let α : ℝ := min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)
    let Mset := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
    prob P_int (fun ω =>
      (Mset.filter (fun v =>
        FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v))).card ≤ u) ≤
      Real.exp (-(α ^ h * ((b : ℝ) / 2) / (8 * ((q ^ 2 : ℕ) : ℝ)))) := by
  intro Var P_int α Mset
  have hα_pos : 0 < α := by
    refine lt_min (by norm_num) ?_
    have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    positivity
  have hmatch := (maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
  let Xv : Mset → (Fin h × Var → Bool) → ℝ := fun v ω =>
    if FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v.1) then 1 else 0
  let Sv : Mset → Finset (Fin h × Var) := fun v =>
    Finset.univ.filter (fun p =>
      ¬Disjoint (candList F FL J₀ High Low ε σ v.1) (starTarget J₀ High Low T p.2.1))
  have hX0 : ∀ v ω, 0 ≤ Xv v ω := fun _ _ => by dsimp [Xv]; split_ifs <;> norm_num
  have hX1 : ∀ v ω, Xv v ω ≤ 1 := fun _ _ => by dsimp [Xv]; split_ifs <;> norm_num
  have hdep_X : ∀ v : Mset, DependsOn (Sv v) (Xv v) := by
    intro v ω₁ ω₂ hEq
    have hiff : FullyBlocked J₀ High Low T ω₁ (candList F FL J₀ High Low ε σ v.1) ↔
        FullyBlocked J₀ High Low T ω₂ (candList F FL J₀ High Low ε σ v.1) := by
      constructor <;> intro hfb y hy
      · rcases hfb y hy with ⟨r, S, h1, hyB⟩
        have hpS : (r, S) ∈ Sv v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨y, hy, hyB⟩⟩
        exact ⟨r, S, (hEq (r, S) hpS) ▸ h1, hyB⟩
      · rcases hfb y hy with ⟨r, S, h2, hyB⟩
        have hpS : (r, S) ∈ Sv v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨y, hy, hyB⟩⟩
        exact ⟨r, S, (hEq (r, S) hpS).symm ▸ h2, hyB⟩
    dsimp [Xv]
    by_cases h1 : FullyBlocked J₀ High Low T ω₁ (candList F FL J₀ High Low ε σ v.1)
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
  have hread : ∀ p : Fin h × Var,
      (Finset.univ.filter (fun v : Mset => p ∈ Sv v)).card ≤ q ^ 2 := by
    intro p
    have hle_orig := card_matched_roles_touching_star_le (d := d) (ℓ₁ := ℓ₁) (p_s := p_s) (ε := ε)
      hN F FL FR J₀ High Low hs hT'T hcodeg σ p.2.1 p.2.2
    have hbij : (Finset.univ.filter (fun v : Mset => p ∈ Sv v)).card ≤
        (Mset.filter (fun v =>
          ¬Disjoint (candList F FL J₀ High Low ε σ v) (starTarget J₀ High Low T p.2.1))).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Sv] at hv ⊢
      exact ⟨v.2, hv⟩
    exact hbij.trans hle_orig
  have hrr := read_r_lower_tail P_int (q ^ 2) (by nlinarith : 1 ≤ q ^ 2) Xv hX0 hX1 Sv hdep_X hread
  have hμ_ge : α ^ h * ((b : ℝ) / 2) ≤ ∑ v : Mset, expect P_int (Xv v) := by
    have hper : ∀ v : Mset, α ^ h ≤ expect P_int (Xv v) := by
      intro v
      rw [expect_indicator_eq_prob]
      have hsurv := hmatch.1 v.1 v.2
      exact prob_fully_blocked_ge J₀ High Low hJ₀D hlow_deg hcodeg hDR_pos hT_pos hT_le hs ht hh
        hT_t hT'0 hp0.le hp1 hϑ_half hbad_small hγ_pow
        (candList F FL J₀ High Low ε σ v.1) (Finset.filter_subset _ Low)
        hsurv.2.2.1 hsurv.2.2.2
    calc α ^ h * ((b : ℝ) / 2)
        ≤ α ^ h * (Mset.card : ℝ) := mul_le_mul_of_nonneg_left hM_ge (pow_nonneg hα_pos.le h)
      _ = ∑ _v : Mset, α ^ h := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v : Mset, expect P_int (Xv v) := Finset.sum_le_sum fun v _ => hper v
  have hsumX : ∀ ω, ∑ v : Mset, Xv v ω =
      ((Mset.filter (fun v =>
        FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v))).card : ℝ) := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    calc ∑ v : Mset, Xv v ω
        = ∑ v ∈ Mset.attach, (if FullyBlocked J₀ High Low T ω
            (candList F FL J₀ High Low ε σ v.1) then (1 : ℝ) else 0) := rfl
      _ = ∑ v ∈ Mset, (if FullyBlocked J₀ High Low T ω
            (candList F FL J₀ High Low ε σ v) then (1 : ℝ) else 0) :=
          Finset.sum_attach Mset (fun v => if FullyBlocked J₀ High Low T ω
            (candList F FL J₀ High Low ε σ v) then (1 : ℝ) else 0)
      _ = ∑ v ∈ Mset, ((if FullyBlocked J₀ High Low T ω
            (candList F FL J₀ High Low ε σ v) then 1 else 0 : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> norm_num
  have hmono : prob P_int (fun ω =>
        (Mset.filter (fun v =>
          FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v))).card ≤ u) ≤
      prob P_int (fun ω => ∑ v : Mset, Xv v ω ≤ (∑ v : Mset, expect P_int (Xv v)) / 2) := by
    refine prob_mono P_int fun ω hbad => ?_
    rw [hsumX ω]
    have hbad_r : ((Mset.filter (fun v =>
        FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v))).card : ℝ) ≤ (u : ℝ) :=
      Nat.cast_le.mpr hbad
    linarith only [hbad_r, hu_le, hμ_ge]
  refine hmono.trans (hrr.trans (Real.exp_le_exp.mpr ?_))
  have hden_pos : (0 : ℝ) < 8 * ((q ^ 2 : ℕ) : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hμ_ge hden_pos.le
  rw [neg_div]
  linarith only [hdiv]

open scoped Classical in
/-- Helper for Lemma 6.6: bound `∑ S ∈ starVarSet, |starTarget S| ≤ |XLow| * D_R ^ t` and
each `y ∈ Low` lies in at most `D_R ^ t` target sets. -/
private lemma card_starVar_containing_le {N D_R q t : ℕ} {T : ℝ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (y : Fin N) (hyLow : y ∈ Low) :
    (Finset.univ.filter (fun S : { S // S ∈ starVarSet J₀ High Low T q t } =>
      y ∈ starTarget J₀ High Low T S.1)).card ≤ D_R ^ t := by
  let Var := { S // S ∈ starVarSet J₀ High Low T q t }
  have hsub : (Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1)).image
      Subtype.val ⊆ (J₀.neighborFinset y).powersetCard t := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨Sv, hSv, rfl⟩
    have hyB : y ∈ starTarget J₀ High Low T Sv.1 := (Finset.mem_filter.mp hSv).2
    have hScard : Sv.1.card = t :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp Sv.2).1).2
    refine Finset.mem_powersetCard.mpr ⟨fun w hw => ?_, hScard⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((Finset.mem_filter.mp hyB).2 w hw).symm
  calc (Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1)).card
      = ((Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1)).image
          Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((J₀.neighborFinset y).powersetCard t).card := Finset.card_le_card hsub
    _ = (J₀.neighborFinset y).card.choose t := Finset.card_powersetCard t _
    _ ≤ D_R.choose t := Nat.choose_le_choose t (hlow_deg y hyLow)
    _ ≤ D_R ^ t := by
        have h1 := Nat.descFactorial_le_pow D_R t
        have h2 : D_R.choose t ≤ D_R.choose t * t.factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h2
        exact h2.trans h1

open scoped Classical in
/-- Helper for Lemma 6.6: bound the dependency set size `|Dep σ| ≤ h * b * ℓ₁ * D_R ^ t`. -/
private lemma card_seed_dep_le {k N d b D_R ℓ₁ s q t h : ℕ} {p_s ε T : ℝ}
    (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (FL FR : Finset (Fin k))
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (High Low : Finset (Fin N))
    (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R) (hFR_card : FR.card = b) (σ : SeedCfg k N) :
    let Var := { S // S ∈ starVarSet J₀ High Low T q t }
    let Mset := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
    (Finset.univ.filter (fun p : Fin h × Var =>
      ∃ v ∈ Mset, ¬Disjoint (candList F FL J₀ High Low ε σ v)
        (starTarget J₀ High Low T p.2.1))).card ≤ h * b * ℓ₁ * D_R ^ t := by
  intro Var Mset
  have hmatch := (maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
  have hM_le_b : Mset.card ≤ b := by
    have hsub : Mset ⊆ FR := fun v hv => (hmatch.1 v hv).1.1
    rw [← hFR_card]; exact Finset.card_le_card hsub
  let Yall := Mset.biUnion (fun v => candList F FL J₀ High Low ε σ v)
  have hYall_card : Yall.card ≤ b * ℓ₁ := by
    calc Yall.card
        ≤ ∑ v ∈ Mset, (candList F FL J₀ High Low ε σ v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Mset, ℓ₁ := Finset.sum_le_sum fun v hv => (hmatch.1 v hv).2.2.1.le
      _ = Mset.card * ℓ₁ := by simp
      _ ≤ b * ℓ₁ := Nat.mul_le_mul_right ℓ₁ hM_le_b
  have hcover : Finset.univ.filter (fun p : Fin h × Var =>
        ∃ v ∈ Mset, ¬Disjoint (candList F FL J₀ High Low ε σ v)
          (starTarget J₀ High Low T p.2.1)) ⊆
      (Finset.univ : Finset (Fin h)) ×ˢ
        (Yall.biUnion (fun y =>
          Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1))) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨v, hvM, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hyC, hyB⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_biUnion.mpr ⟨v, hvM, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩⟩⟩
  calc (Finset.univ.filter (fun p : Fin h × Var =>
          ∃ v ∈ Mset, ¬Disjoint (candList F FL J₀ High Low ε σ v)
            (starTarget J₀ High Low T p.2.1))).card
      ≤ ((Finset.univ : Finset (Fin h)) ×ˢ
          (Yall.biUnion (fun y =>
            Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1)))).card :=
        Finset.card_le_card hcover
    _ = h * (Yall.biUnion (fun y =>
          Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1))).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ h * ∑ y ∈ Yall,
        (Finset.univ.filter (fun S : Var => y ∈ starTarget J₀ High Low T S.1)).card :=
        Nat.mul_le_mul_left h Finset.card_biUnion_le
    _ ≤ h * ∑ _y ∈ Yall, D_R ^ t := by
        refine Nat.mul_le_mul_left h (Finset.sum_le_sum fun y hy => ?_)
        rcases Finset.mem_biUnion.mp hy with ⟨v, _, hyC⟩
        exact card_starVar_containing_le J₀ High Low hlow_deg y (Finset.mem_filter.mp hyC).1
    _ = h * (Yall.card * D_R ^ t) := by simp
    _ ≤ h * (b * ℓ₁ * D_R ^ t) := Nat.mul_le_mul_left h (Nat.mul_le_mul_right _ hYall_card)
    _ = h * b * ℓ₁ * D_R ^ t := by ring

open scoped Classical in
/-- Lemma 6.6 (Second LLL — Intersection-Star Avoidance): marks a collection of `t`-center sets
across `h` rounds so that every valid seed `σ` whose deterministic maximum matching has size at
least `b / 2` has strictly more than `u` matched roles fully blocked, while the total oriented
marking capacity `∑_{(r, S) marked} d * |B_S|` is at most `e_G / 16`. -/
private lemma intersection_lll_avoidance {k N d b D D_R ℓ₁ s q t h z_max u e_G : ℕ}
    {M p_s ε T T' ρ₂ p_int : ℝ}
    (hN : 0 < N)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (FL FR : Finset (Fin k))
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (High Low : Finset (Fin N))
    (hFD : ∀ x, F.degree x ≤ D) (hJ₀D : ∀ x, J₀.degree x ≤ D) (hJ₁D : ∀ x, J₁.degree x ≤ D)
    (hlow_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R)
    (hFR_card : FR.card = b)
    (hnodense2 : ∀ A ⊆ High, A.card = q → ∀ B ⊆ Low, B.card = q →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) < ρ₂ * ((q : ℝ) ^ 2))
    (hsum_low_deg : (∑ x ∈ Low, (High.filter (J₀.Adj x)).card : ℝ) ≤ 2 * M * (d : ℝ) * (e_G : ℝ))
    (hd : 1 ≤ d) (hb_pos : 1 ≤ b) (hD : 1 ≤ D) (hDR_pos : 0 < D_R)
    (hs : 2 ≤ s) (hq : 1 ≤ q) (ht : 1 ≤ t) (hh : 1 ≤ h) (hz_pos : 1 ≤ z_max)
    (hT_pos : 0 < T) (hT_le : T ≤ 2 * (D_R : ℝ)) (hT_t : 8 * (t : ℝ) ≤ T)
    (hT'0 : 0 ≤ T') (hT'T : T' ≤ T) (hT'q : (q : ℝ) ≤ T')
    (hρ₂ : 0 ≤ ρ₂) (hT'ρ : ρ₂ < T' / (D_R : ℝ))
    (hp_s_pos : 0 < p_s) (hε1 : ε < 1 / 4)
    (hp0 : 0 < p_int) (hp1 : p_int ≤ 1)
    (hϑ_half : Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hbad_small : (D_R * D : ℝ) * T' ^ t ≤ (1 / 2) * (T / 8) ^ t)
    (hγ_pow : ((t : ℝ) * (Real.log (2 * (D_R : ℝ) / T) / ((s - 1 : ℕ) : ℝ))) ^ h * (ℓ₁ : ℝ) ≤ 1)
    (hu_le : (u : ℝ) ≤
      (min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h * ((b : ℝ) / 2) / 2)
    (hlll_q :
      ((q * D_R * k * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) *
        Real.exp (-((min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h *
          ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ)))) ≤ 1 / 4)
    (hlll_dep :
      2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) *
        (((q * D_R * k * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) *
          Real.exp (-((min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h *
            ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ))))) ≤
        (min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h *
          ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ)))
    (hcost_bound :
      2 * (h : ℝ) * p_int * (d : ℝ) * (2 * M * (d : ℝ) * (e_G : ℝ) / T) * (D_R : ℝ) ^ t ≤
        (e_G : ℝ) / 16) :
    let Var := { S // S ∈ starVarSet J₀ High Low T q t }
    ∃ ω : Fin h × Var → Bool,
      (∀ σ : SeedCfg k N, IsValidSeed F J₁ z_max σ →
        let M_dom := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
        (b : ℝ) / 2 ≤ (M_dom.card : ℝ) →
        ∃ S ⊆ M_dom, u < S.card ∧
          ∀ v ∈ S, FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ v)) ∧
      (∑ p : Fin h × Var,
        if ω p = true then (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ) else 0) ≤
        (e_G : ℝ) / 16 := by
  intro Var
  have hcodeg := codegree_graph_deg_lt J₀ High Low hlow_deg hnodense2 hq hDR_pos hρ₂ hT'q hT'ρ
  let P_int : ProdDist (Fin h × Var) (fun _ => Bool) :=
    bernoulliDist (fun _ => p_int) (fun _ => hp0.le) (fun _ => hp1)
  let α : ℝ := min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)
  have hα_pos : 0 < α := by
    refine lt_min (by norm_num) ?_
    have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    positivity
  let E_seed : ℝ := α ^ h * ((b : ℝ) / 2) / (8 * ((q ^ 2 : ℕ) : ℝ))
  have hE_pos : 0 < E_seed := by
    have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hq2_r : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq 2)
    dsimp only [E_seed]
    positivity
  let _ : Fintype (SeedCfg k N) := Fintype.ofFinite (SeedCfg k N)
  let κ := { σ : SeedCfg k N // IsValidSeed F J₁ z_max σ ∧
    (b : ℝ) / 2 ≤ ((maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1.card : ℝ) }
  let _ : Fintype κ := Fintype.ofFinite κ
  let M_dom (σ : κ) : Finset (Fin k) :=
    (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ.1).1
  let Dep (σ : κ) : Finset (Fin h × Var) :=
    Finset.univ.filter (fun p =>
      ∃ v ∈ M_dom σ, ¬Disjoint (candList F FL J₀ High Low ε σ.1 v)
        (starTarget J₀ High Low T p.2.1))
  let Bad (σ : κ) (ω : Fin h × Var → Bool) : Prop :=
    ((M_dom σ).filter (fun v =>
      FullyBlocked J₀ High Low T ω (candList F FL J₀ High Low ε σ.1 v))).card ≤ u
  have hdep_Bad : ∀ σ : κ, DependsOn (Dep σ) (Bad σ) := by
    intro σ ω₁ ω₂ hEq
    have hfb_eq : ∀ v ∈ M_dom σ,
        FullyBlocked J₀ High Low T ω₁ (candList F FL J₀ High Low ε σ.1 v) ↔
        FullyBlocked J₀ High Low T ω₂ (candList F FL J₀ High Low ε σ.1 v) := by
      intro v hvM
      constructor <;> intro hfb y hy
      · rcases hfb y hy with ⟨r, S, hω1, hyB⟩
        have hpDep : (r, S) ∈ Dep σ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvM,
            Finset.not_disjoint_iff.mpr ⟨y, hy, hyB⟩⟩
        exact ⟨r, S, (hEq (r, S) hpDep) ▸ hω1, hyB⟩
      · rcases hfb y hy with ⟨r, S, hω2, hyB⟩
        have hpDep : (r, S) ∈ Dep σ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvM,
            Finset.not_disjoint_iff.mpr ⟨y, hy, hyB⟩⟩
        exact ⟨r, S, (hEq (r, S) hpDep).symm ▸ hω2, hyB⟩
    have hfilt : (M_dom σ).filter (fun v =>
          FullyBlocked J₀ High Low T ω₁ (candList F FL J₀ High Low ε σ.1 v)) =
        (M_dom σ).filter (fun v =>
          FullyBlocked J₀ High Low T ω₂ (candList F FL J₀ High Low ε σ.1 v)) := by
      ext v; simp only [Finset.mem_filter]; exact and_congr_right fun hvM => hfb_eq v hvM
    simp only [Bad, hfilt]
  have hprob_Bad : ∀ σ : κ, prob P_int (Bad σ) ≤ Real.exp (-E_seed) := fun σ =>
    seed_bad_prob_le hN F FL FR J₀ High Low hJ₀D hlow_deg hcodeg hDR_pos hs hq ht hh
      hT_pos hT_le hT_t hT'0 hT'T hp0 hp1 hϑ_half hbad_small hγ_pow hu_le σ.1 σ.2.2
  have hDep_card : ∀ σ : κ, (Dep σ).card ≤ h * b * ℓ₁ * D_R ^ t := fun σ =>
    card_seed_dep_le hN F FL FR J₀ High Low hlow_deg hFR_card σ.1
  let x : κ → ℝ := fun _ => Real.exp (-E_seed / 2)
  have hx0 : ∀ σ : κ, 0 < x σ := fun _ => Real.exp_pos _
  have hx1 : ∀ σ : κ, x σ < 1 := fun _ => Real.exp_lt_one_iff.mpr (by linarith only [hE_pos])
  let q_lll : ℝ := ((q * D_R * k * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_seed / 2)
  have hE2 : -E_seed / 2 =
      -((min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h *
        ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ))) := by
    dsimp only [E_seed, α]; ring
  have hq_lll_le : q_lll ≤ 1 / 4 := by dsimp only [q_lll]; rwa [hE2]
  have hvar_sum : ∀ p : Fin h × Var,
      ∑ σ ∈ Finset.univ.filter (fun σ : κ => p ∈ Dep σ), x σ ≤ q_lll := by
    intro p
    have hcard_le : (Finset.univ.filter (fun σ : κ => p ∈ Dep σ)).card ≤
        q * D_R * k * z_max * (8 * D ^ 2) ^ z_max := by
      have h1 := card_seeds_using_var_le (ℓ₁ := ℓ₁) (s := s) hN F FL FR J₀ J₁ High Low
        hFD hJ₁D hlow_deg hd hD hz_pos hp_s_pos hε1 p.2.1 p.2.2
      have h2 : (Finset.univ.filter (fun σ : κ => p ∈ Dep σ)).card ≤
          (Finset.univ.filter (fun σ : SeedCfg k N =>
            IsValidSeed F J₁ z_max σ ∧
            ∃ v ∈ (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1,
              ¬Disjoint (candList F FL J₀ High Low ε σ v)
                (starTarget J₀ High Low T p.2.1))).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Dep, M_dom] at hσ ⊢
        exact ⟨σ.2.1, hσ⟩
      exact h2.trans h1
    calc ∑ _σ ∈ Finset.univ.filter (fun σ : κ => p ∈ Dep σ), Real.exp (-E_seed / 2)
        = ((Finset.univ.filter (fun σ : κ => p ∈ Dep σ)).card : ℝ) * Real.exp (-E_seed / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q * D_R * k * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_seed / 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Real.exp_pos _).le
  have hlll : ∀ σ : κ, prob P_int (Bad σ) ≤
      x σ * ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
        (1 - x j) := by
    intro σ
    have hfac := cond_lll_exp_factor Dep x (fun j => (hx0 j).le) (Dep σ)
      (by linarith only [hq_lll_le] : q_lll ≤ 1 / 2) (fun p _ => hvar_sum p)
    have h2q : 2 * q_lll * ((Dep σ).card : ℝ) ≤ E_seed / 2 := by
      have hdep_r : ((Dep σ).card : ℝ) ≤ ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hDep_card σ)
      have hq_nn : 0 ≤ q_lll := by dsimp only [q_lll]; positivity
      have h1 : 2 * q_lll * ((Dep σ).card : ℝ) ≤
          2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) * q_lll := by
        calc 2 * q_lll * ((Dep σ).card : ℝ)
            ≤ 2 * q_lll * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hdep_r (by linarith only [hq_nn])
          _ = 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) * q_lll := by ring
      have h2 : 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) * q_lll ≤ E_seed / 2 := by
        dsimp only [q_lll]
        rw [hE2]
        have hE_eq : E_seed / 2 =
            (min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ h *
              ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ)) := by
          dsimp only [E_seed, α]; ring
        rw [hE_eq]
        exact hlll_dep
      linarith only [h1, h2]
    have hinv_le : ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
        (1 - x j)⁻¹ ≤ Real.exp (E_seed / 2) := by
      have hsub : Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)) ⊆
          Finset.univ.filter (fun j : κ => ¬Disjoint (Dep σ) (Dep j)) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      have hprod_sub :
          ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)), (1 - x j)⁻¹ ≤
          ∏ j ∈ Finset.univ.filter (fun j : κ => ¬Disjoint (Dep σ) (Dep j)), (1 - x j)⁻¹ := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ j ∈ (Finset.univ.filter (fun j : κ => ¬Disjoint (Dep σ) (Dep j))) \
            (Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j))), (1 - x j)⁻¹ :=
          calc (1 : ℝ) = ∏ _j ∈ _, (1 : ℝ) := Finset.prod_const_one.symm
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ =>
                (one_le_inv₀ (by linarith only [hx1 j])).mpr (by linarith only [hx0 j])
        have h2 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
            (1 - x j)⁻¹ := Finset.prod_nonneg fun j _ => inv_nonneg.mpr (by linarith only [hx1 j])
        calc (∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
                (1 - x j)⁻¹)
            = 1 * (∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
                (1 - x j)⁻¹) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
      exact hprod_sub.trans (hfac.trans (Real.exp_le_exp.mpr h2q))
    have hprod_ge : Real.exp (-E_seed / 2) ≤
        ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)), (1 - x j) := by
      have hprod_pos : 0 <
          ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
          (1 - x j) := Finset.prod_pos fun j _ => by linarith only [hx1 j]
      rw [Finset.prod_inv_distrib] at hinv_le
      have hinv2 := (inv_le_comm₀ hprod_pos (Real.exp_pos _)).mp hinv_le
      rw [← Real.exp_neg] at hinv2
      simpa [neg_div] using hinv2
    calc prob P_int (Bad σ)
        ≤ Real.exp (-E_seed) := hprob_Bad σ
      _ = Real.exp (-E_seed / 2) * Real.exp (-E_seed / 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ x σ * ∏ j ∈ Finset.univ.filter (fun j : κ => j ≠ σ ∧ ¬Disjoint (Dep σ) (Dep j)),
            (1 - x j) :=
          mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos _).le
  let c : Fin h × Var → ℝ := fun p => (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ)
  have hc : ∀ p ∈ (Finset.univ : Finset (Fin h × Var)), 0 ≤ c p := fun p _ =>
    mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)
  let B_ev : (Fin h × Var) → (Fin h × Var → Bool) → Prop := fun p ω => ω p = true
  have hB_dep : ∀ p ∈ (Finset.univ : Finset (Fin h × Var)),
      DependsOn ({p} : Finset _) (B_ev p) := by
    intro p _ ω₁ ω₂ hEq
    dsimp [B_ev]; rw [hEq p (Finset.mem_singleton_self p)]
  rcases cond_lll_exists_le P_int Bad Dep hdep_Bad x hx0 hx1 hlll Finset.univ c hc B_ev
      (fun p => {p}) hB_dep with ⟨ω, hω_avoid, hω_cost⟩
  refine ⟨ω, fun σ hval hM_ge => ?_, ?_⟩
  · have hnb := hω_avoid ⟨σ, hval, hM_ge⟩
    exact ⟨_, Finset.filter_subset _ _, lt_of_not_ge hnb, fun v hv => (Finset.mem_filter.mp hv).2⟩
  · refine hω_cost.trans ?_
    have hexp_half_le_2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
        rw [← Real.exp_add]
        have : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [this]
        linarith only [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hfac2 : ∀ p : Fin h × Var,
        ∏ j ∈ Finset.univ.filter (fun j : κ => ¬Disjoint ({p} : Finset _) (Dep j)),
          (1 - x j)⁻¹ ≤ 2 := by
      intro p
      have h1 := cond_lll_exp_factor Dep x (fun j => (hx0 j).le) {p}
        (by linarith only [hq_lll_le] : q_lll ≤ 1 / 2)
        (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hvar_sum p)
      rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
      exact h1.trans ((Real.exp_le_exp.mpr (by linarith only [hq_lll_le])).trans hexp_half_le_2)
    have hsum_target :
        (∑ S : Var, ((starTarget J₀ High Low T S.1).card : ℝ)) ≤
          ((XLow J₀ High Low T).card : ℝ) * (D_R : ℝ) ^ t := by
      have hnat : ∑ S : Var, (starTarget J₀ High Low T S.1).card ≤
          (XLow J₀ High Low T).card * D_R ^ t := by
        calc ∑ S : Var, (starTarget J₀ High Low T S.1).card
            = ∑ S : Var, ∑ x ∈ XLow J₀ High Low T,
                if x ∈ starTarget J₀ High Low T S.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.card_filter]
              congr 1; ext x; simp only [Finset.mem_filter, starTarget]; tauto
          _ = ∑ x ∈ XLow J₀ High Low T,
                (Finset.univ.filter (fun S : Var => x ∈ starTarget J₀ High Low T S.1)).card := by
              rw [Finset.sum_comm]; simp only [Finset.card_filter]
          _ ≤ ∑ _x ∈ XLow J₀ High Low T, D_R ^ t :=
              Finset.sum_le_sum fun x hx =>
                card_starVar_containing_le J₀ High Low hlow_deg x (Finset.mem_filter.mp hx).1
          _ = (XLow J₀ High Low T).card * D_R ^ t := by simp
      exact_mod_cast hnat
    have hXLow_le : ((XLow J₀ High Low T).card : ℝ) ≤ 2 * M * (d : ℝ) * (e_G : ℝ) / T := by
      rw [le_div_iff₀ hT_pos]
      calc ((XLow J₀ High Low T).card : ℝ) * T
          = ∑ _x ∈ XLow J₀ High Low T, T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ XLow J₀ High Low T, ((High.filter (J₀.Adj x)).card : ℝ) :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ Low, ((High.filter (J₀.Adj x)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Low)
              fun _ _ _ => Nat.cast_nonneg _
        _ ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := by exact_mod_cast hsum_low_deg
    have hsum_bound :
        ∑ p : Fin h × Var, c p * prob P_int (B_ev p) *
          ∏ j ∈ Finset.univ.filter (fun j : κ => ¬Disjoint ({p} : Finset _) (Dep j)), (1 - x j)⁻¹ ≤
        2 * (h : ℝ) * p_int * (d : ℝ) * (2 * M * (d : ℝ) * (e_G : ℝ) / T) * (D_R : ℝ) ^ t := by
      calc ∑ p : Fin h × Var, c p * prob P_int (B_ev p) *
              ∏ j ∈ Finset.univ.filter (fun j : κ => ¬Disjoint ({p} : Finset _) (Dep j)),
                (1 - x j)⁻¹
          ≤ ∑ p : Fin h × Var, c p * p_int * 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hpb : prob P_int (B_ev p) = p_int :=
              prob_bernoulli_single (fun _ => p_int) (fun _ => hp0.le) (fun _ => hp1) p
            rw [hpb]
            exact mul_le_mul_of_nonneg_left (hfac2 p) (mul_nonneg (hc p (Finset.mem_univ _)) hp0.le)
        _ = 2 * p_int * (d : ℝ) *
              ∑ r : Fin h, ∑ S : Var, ((starTarget J₀ High Low T S.1).card : ℝ) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by dsimp [c]; ring
        _ = 2 * (h : ℝ) * p_int * (d : ℝ) *
              ∑ S : Var, ((starTarget J₀ High Low T S.1).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ 2 * (h : ℝ) * p_int * (d : ℝ) * (((XLow J₀ High Low T).card : ℝ) * (D_R : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left hsum_target (by positivity)
        _ ≤ 2 * (h : ℝ) * p_int * (d : ℝ) * ((2 * M * (d : ℝ) * (e_G : ℝ) / T) * (D_R : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXLow_le (by positivity))
              (by positivity)
        _ = 2 * (h : ℝ) * p_int * (d : ℝ) * (2 * M * (d : ℝ) * (e_G : ℝ) / T) * (D_R : ℝ) ^ t := by
            ring
    exact hsum_bound.trans hcost_bound

/- ### Section 7: Asymptotic Parameters, Coloring Contradiction, and Theorem 8.1 -/

private lemma eventually_const_mul_log_rpow_le (C m p : ℝ) (hm : 0 ≤ m) (hp : 0 < p) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ m ≤ x ^ p := by
  by_cases hm0 : m = 0
  · subst hm0
    have hC1 : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [Filter.eventually_ge_atTop ((max 1 C) ^ p⁻¹),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.rpow_zero, mul_one]
    have hpow : max 1 C ≤ x ^ p := by
      calc max 1 C = ((max 1 C) ^ p⁻¹) ^ p := by
            rw [← Real.rpow_mul hC1.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
        _ ≤ x ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hC1.le _) hx hp.le
    exact (le_max_right 1 C).trans hpow
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hq_pos : 0 < p / m := div_pos hp hm_pos
    have hC1 : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := (max 1 C) ^ (-m⁻¹)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hC1 _
    have ho := (isLittleO_log_rpow_atTop hq_pos).bound hδ_pos
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hbx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hxq_nn : 0 ≤ x ^ (p / m) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hxq_nn] at hbx
    have hpow : (Real.log x) ^ m ≤ (δ * x ^ (p / m)) ^ m :=
      Real.rpow_le_rpow hlog_nn hbx hm_pos.le
    have hδm : δ ^ m = (max 1 C)⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_mul hC1.le, neg_mul, inv_mul_cancel₀ hm_pos.ne', Real.rpow_neg_one]
    have hxm : (x ^ (p / m)) ^ m = x ^ p := by
      rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ p hm_pos.ne']
    rw [Real.mul_rpow hδ_pos.le hxq_nn, hδm, hxm] at hpow
    calc C * (Real.log x) ^ m ≤ max 1 C * (Real.log x) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog_nn _)
      _ ≤ max 1 C * ((max 1 C)⁻¹ * x ^ p) := mul_le_mul_of_nonneg_left hpow hC1.le
      _ = x ^ p := by field_simp [hC1.ne']

private lemma tendsto_log_nat :
    Filter.Tendsto (fun d : ℕ => Real.log (d : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_ll_nat :
    Filter.Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_u_nat :
    Filter.Tendsto (fun d : ℕ => Real.log (Real.log (Real.log (d : ℝ))))
      Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_ll_nat

private lemma eventually_log_rpow_le_nat (C m p : ℝ) (hm : 0 ≤ m) (hp : 0 < p) :
    ∀ᶠ d : ℕ in Filter.atTop, C * (Real.log (d : ℝ)) ^ m ≤ (d : ℝ) ^ p :=
  tendsto_natCast_atTop_atTop.eventually (eventually_const_mul_log_rpow_le C m p hm hp)

private lemma eventually_ll_rpow_le_log (C m p : ℝ) (hm : 0 ≤ m) (hp : 0 < p) :
    ∀ᶠ d : ℕ in Filter.atTop,
      C * (Real.log (Real.log (d : ℝ))) ^ m ≤ (Real.log (d : ℝ)) ^ p :=
  tendsto_log_nat.eventually (eventually_const_mul_log_rpow_le C m p hm hp)

private lemma eventually_u_rpow_le_ll (C m p : ℝ) (hm : 0 ≤ m) (hp : 0 < p) :
    ∀ᶠ d : ℕ in Filter.atTop,
      C * (Real.log (Real.log (Real.log (d : ℝ)))) ^ m ≤ (Real.log (Real.log (d : ℝ))) ^ p :=
  tendsto_ll_nat.eventually (eventually_const_mul_log_rpow_le C m p hm hp)

private lemma eventually_const_le_u (C : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, C ≤ Real.log (Real.log (Real.log (d : ℝ))) :=
  tendsto_u_nat.eventually (Filter.eventually_ge_atTop C)

/-- Canonical `d`-dependent parameter bundle for Section 8 (Theorem 8.1). -/
private noncomputable def incT_exp (A : ℝ) : ℕ := Nat.ceil (32 * (A + 3)) + 1

private noncomputable def incD (A M : ℝ) (d : ℕ) : ℕ :=
  Nat.ceil (16 * M * (d : ℝ) ^ (A + 1))

private noncomputable def incDR (M : ℝ) (d : ℕ) : ℕ :=
  Nat.ceil (32 * M * (d : ℝ) ^ 2)

private noncomputable def incL1 (d : ℕ) : ℕ :=
  Nat.ceil ((Real.log (d : ℝ)) ^ (4 : ℝ))

private noncomputable def incL2 (d : ℕ) : ℕ :=
  Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4))

private noncomputable def incTheta (d : ℕ) : ℝ :=
  96 * Real.log (Real.log (Real.log (d : ℝ))) / Real.log (d : ℝ)

private noncomputable def incEps (d : ℕ) : ℝ :=
  (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 4)

private noncomputable def incS (d : ℕ) : ℕ :=
  Nat.floor (1 / (20 * incEps d))

private noncomputable def incT (M : ℝ) (d : ℕ) : ℝ :=
  (incDR M d : ℝ) * Real.exp (-512 * Real.log (Real.log (Real.log (d : ℝ))))

private noncomputable def incT' (M : ℝ) (d : ℕ) : ℝ :=
  incT M d * (d : ℝ) ^ (-(1 : ℝ) / 16)

private noncomputable def incPblk (A M : ℝ) (d : ℕ) : ℝ :=
  32 * Real.log (incD A M d : ℝ) / (incTheta d * (d : ℝ))

private noncomputable def incPs (A M : ℝ) (d : ℕ) : ℝ :=
  1024 * Real.log ((incD A M d : ℝ) + 1) / ((incEps d) ^ 2 * (d : ℝ))

private noncomputable def incPint (A M : ℝ) (d : ℕ) : ℝ :=
  (1 / 64) * incT M d / (32 * M * (d : ℝ) ^ 2 * (incDR M d : ℝ) ^ (incT_exp A))

/-- All `d`-only parameter inequalities needed across Sections 2–7 for Theorem 8.1. -/
private structure IncParamBounds (A B' M τ K : ℝ) (d₀_prop d : ℕ) : Prop where
  hd16 : 16 ≤ d
  hd_prop : d₀_prop ≤ d
  hexp1_le : Real.exp 1 ≤ (d : ℝ)
  hL1 : 1 ≤ Real.log (d : ℝ)
  hLL1 : 1 ≤ Real.log (Real.log (d : ℝ))
  hU1 : 1 ≤ Real.log (Real.log (Real.log (d : ℝ)))
  hLtau : 1 ≤ (Real.log (d : ℝ)) ^ τ
  hceil6_le : 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) ≤ (d : ℝ)
  hD_pos : 1 ≤ incD A M d
  hDR_pos : 0 < incDR M d
  hD_lb : 16 * M * (d : ℝ) ^ (A + 1) ≤ (incD A M d : ℝ)
  hD_ub : (incD A M d : ℝ) ≤ 17 * M * (d : ℝ) ^ (A + 1)
  hdA_le_D : (d : ℝ) ^ A ≤ (incD A M d : ℝ)
  hDR_lb : 32 * M * (d : ℝ) ^ 2 ≤ (incDR M d : ℝ)
  hDR_ub : (incDR M d : ℝ) ≤ 33 * M * (d : ℝ) ^ 2
  hL1_pos : 1 ≤ incL1 d
  hL1_le_d4 : incL1 d ≤ d / 4
  h2L1_le : 2 * incL1 d ≤ d
  hL1_le_L2 : incL1 d ≤ incL2 d
  hL2_pos : 1 ≤ incL2 d
  h2L2_le : 2 * incL2 d ≤ d
  hL1_ub : (incL1 d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ (4 : ℝ)
  hL2_ub : (incL2 d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4)
  hTheta_pos : 0 < incTheta d
  hTheta_le : incTheta d ≤ 1 / 4
  hTheta_d : 2 ≤ incTheta d * (d : ℝ) / 6
  hEps_pos : 0 < incEps d
  hEps_le : incEps d ≤ 1 / 5
  hRho1_lt : (1 / 4 : ℝ) < 1 - 5 * incEps d
  hS_ge2 : 2 ≤ incS d
  h5EpsS : 5 * incEps d * (incS d : ℝ) ≤ 1 / 4
  hT_pos : 0 < incT M d
  hT_le : incT M d ≤ (incDR M d : ℝ)
  hT_t : 8 * (incT_exp A : ℝ) ≤ incT M d
  hT'0 : 0 ≤ incT' M d
  hT'T : incT' M d ≤ incT M d
  hT'q : (incL2 d : ℝ) ≤ incT' M d
  hT'rho : (d : ℝ) ^ (-(1 : ℝ) / 8) < incT' M d / (incDR M d : ℝ)
  hPblk_pos : 0 ≤ incPblk A M d
  hPblk_le1 : incPblk A M d ≤ 1
  hPs_pos : 0 < incPs A M d
  hPs_le1 : incPs A M d ≤ 1
  hPint_pos : 0 < incPint A M d
  hPint_le1 : incPint A M d ≤ 1
  -- Strip bounds
  hlog48 : Real.log (48 * M * (d : ℝ)) ≤ (d : ℝ)
  hlog4D : (2 / (d : ℝ)) * Real.log (4 * (incD A M d : ℝ)) ≤ 1
  hstrip1_u : Real.log (Real.log (Real.log (d : ℝ))) + K + Real.log (66 * M) + 6 ≤
    (τ / 64) * Real.log (Real.log (d : ℝ))
  hstrip2_u : K + Real.log (66 * M) + 4 ≤ 3 * Real.log (Real.log (Real.log (d : ℝ)))
  hstrip3_pref :
    (2 / (d : ℝ)) * ((incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) +
      Real.log ((d : ℝ) + 1)) ≤ 1
  hstrip3_u : K + Real.log (66 * M) + 5 ≤ 7 * Real.log (Real.log (Real.log (d : ℝ)))
  -- Block-rich LLL bounds
  hcap_d :
    4 * B' * M * incPblk A M d * Real.log (d : ℝ) * (d : ℝ) *
      (1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
        1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ))) ≤ 1 / 16
  hblk_poly : 2 * (d : ℝ) * ((incL2 d : ℝ) ^ 2) ≤ (incD A M d : ℝ)
  hD_ge12 : 12 ≤ incD A M d
  -- Adaptive sampling bounds
  hfail_prob :
    Real.exp (-(incPs A M d * (d : ℝ))) +
    2 * Real.exp (-((incPs A M d * (d : ℝ) / 16) ^ 2 /
      (2 * (incPs A M d * (d : ℝ)) + incPs A M d * (d : ℝ) / 16))) +
    (1 + (d * incD A M d : ℝ)) *
      (2 * Real.exp (-((incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) +
          incEps d * incPs A M d * ((d : ℝ) / 4) / 4)))) ≤ incPs A M d
  hsurv_ps : 12 * incPs A M d ≤ 1 / 16
  hsurv_th : 2 * incTheta d / incEps d ≤ 1 / 16
  hd32 : 32 ≤ d
  -- Intersection LLL bounds
  hTheta_half : Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ) ≤ 1 / 2
  hbad_small :
    ((incDR M d * incD A M d : ℕ) : ℝ) * (incT' M d) ^ (incT_exp A) ≤
      (1 / 2) * (incT M d / 8) ^ (incT_exp A)
  hgamma_pow :
    ((incT_exp A : ℝ) *
      (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ))) ^ 32 *
      (incL1 d : ℝ) ≤ 1
  halpha_lb :
    (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) ≤
      (min (1 / 2) (incPint A M d *
        (((incT M d / 8) ^ (incT_exp A)) / (2 * ((incT_exp A).factorial : ℝ))) / 2)) ^ 32
  hu_d : 2 * incTheta d / incEps d + 1 / (d : ℝ) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) / 4
  hE_scale : 128 * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) ^ ((1 : ℝ) / 8)
  hlll_z : 13 * incPs A M d * Real.log (8 * (incD A M d : ℝ) ^ 2) ≤
    (1 / 4) * (d : ℝ) ^ (-(5 : ℝ) / 8)
  hlll_q_log :
    Real.log (104 * (incL2 d : ℝ) * (incDR M d : ℝ)) + 2 * Real.log (d : ℝ) ≤
      (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)
  hlll_dep_log :
    Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ (incT_exp A)) + Real.log (d : ℝ) ≤
      (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)
  hd_e1 : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 8)

private structure BasicIncBounds (A M τ : ℝ) (d₀_prop d : ℕ) : Prop where
  hd16 : 16 ≤ d
  hd_prop : d₀_prop ≤ d
  hd32 : 32 ≤ d
  hexp1 : Real.exp 1 ≤ (d : ℝ)
  hL1 : 1 ≤ Real.log (d : ℝ)
  hLL1 : 1 ≤ Real.log (Real.log (d : ℝ))
  hU1 : 1 ≤ Real.log (Real.log (Real.log (d : ℝ)))
  hLtau : 1 ≤ (Real.log (d : ℝ)) ^ τ
  hceil6 : 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) ≤ (d : ℝ)
  hD_ge12 : 12 ≤ incD A M d
  hDR_pos : 0 < incDR M d
  hD_lb : 16 * M * (d : ℝ) ^ (A + 1) ≤ (incD A M d : ℝ)
  hD_ub : (incD A M d : ℝ) ≤ 17 * M * (d : ℝ) ^ (A + 1)
  hdA_le_D : (d : ℝ) ^ A ≤ (incD A M d : ℝ)
  hDR_lb : 32 * M * (d : ℝ) ^ 2 ≤ (incDR M d : ℝ)
  hDR_ub : (incDR M d : ℝ) ≤ 33 * M * (d : ℝ) ^ 2
  hL1_pos : 1 ≤ incL1 d
  hL1_le_d4 : incL1 d ≤ d / 4
  h2L1_le : 2 * incL1 d ≤ d
  hL1_le_L2 : incL1 d ≤ incL2 d
  hL2_pos : 1 ≤ incL2 d
  h2L2_le : 2 * incL2 d ≤ d
  hL1_ub : (incL1 d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ (4 : ℝ)
  hL2_ub : (incL2 d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4)
  hlogD_ub : Real.log (incD A M d : ℝ) ≤ (A + 2 + Real.log (17 * M)) * Real.log (d : ℝ)
  hlogD1_ub : Real.log ((incD A M d : ℝ) + 1) ≤ (A + 2 + Real.log (18 * M)) * Real.log (d : ℝ)
  hlog4D_ub : Real.log (4 * (incD A M d : ℝ)) ≤ (68 * M + 4 * (A + 2)) * Real.log (d : ℝ)

private lemma eventually_basic_inc_params (A M τ : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ d : ℕ in Filter.atTop, BasicIncBounds A M τ d₀_prop d := by
  have h1 : ∀ᶠ d : ℕ in Filter.atTop, max 32 (max 16 d₀_prop) ≤ d :=
    Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ d : ℕ in Filter.atTop, Real.exp 1 ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  have h3 : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ Real.log (d : ℝ) :=
    tendsto_log_nat.eventually (Filter.eventually_ge_atTop 1)
  have h4 : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ Real.log (Real.log (d : ℝ)) :=
    tendsto_ll_nat.eventually (Filter.eventually_ge_atTop 1)
  have h5 : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ Real.log (Real.log (Real.log (d : ℝ))) :=
    eventually_const_le_u 1
  have h6 : ∀ᶠ d : ℕ in Filter.atTop, 4 * (Real.log (d : ℝ)) ^ (6 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) :=
    eventually_log_rpow_le_nat 4 6 1 (by norm_num) zero_lt_one
  have h7 : ∀ᶠ d : ℕ in Filter.atTop, 2 * (Real.log (d : ℝ)) ^ (4 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
    eventually_log_rpow_le_nat 2 4 (1 / 4) (by norm_num) (by norm_num)
  have h8 : ∀ᶠ d : ℕ in Filter.atTop, 16 * (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ (1 : ℝ) :=
    eventually_log_rpow_le_nat 16 0 (3 / 4) le_rfl (by norm_num) |>.mono fun d hd => by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        rw [Real.rpow_zero, mul_one] at hd
        calc 16 * (d : ℝ) ^ ((1 : ℝ) / 4)
            ≤ (d : ℝ) ^ ((3 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hdp.le _)
          _ = (d : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hdp]; norm_num
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with d hd1 hd2 hL1 hLL1 hU1 h6d h7d h8d
  have hd16 : 16 ≤ d := le_trans (le_trans (le_max_left 16 d₀_prop) (le_max_right 32 _)) hd1
  have hd_prop : d₀_prop ≤ d :=
    le_trans (le_trans (le_max_right 16 d₀_prop) (le_max_right 32 _)) hd1
  have hd32 : 32 ≤ d := le_trans (le_max_left 32 _) hd1
  have hdp : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hLtau : 1 ≤ (Real.log (d : ℝ)) ^ τ := Real.one_le_rpow hL1 hτ.le
  have hceil6 : 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) ≤ (d : ℝ) := by
    have hnn : 0 ≤ (Real.log (d : ℝ)) ^ 6 := pow_nonneg (by linarith) 6
    have hcl : (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) ≤ (Real.log (d : ℝ)) ^ 6 + 1 :=
      (Nat.ceil_lt_add_one hnn).le
    have hge1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 6 := one_le_pow₀ hL1
    have h6n : 4 * (Real.log (d : ℝ)) ^ 6 ≤ (d : ℝ) := by
      have hr : (Real.log (d : ℝ)) ^ (6 : ℝ) = (Real.log (d : ℝ)) ^ 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hr, Real.rpow_one] at h6d
      exact h6d
    calc 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ)
        ≤ 2 * ((Real.log (d : ℝ)) ^ 6 + 1) := mul_le_mul_of_nonneg_left hcl (by norm_num)
      _ ≤ 4 * (Real.log (d : ℝ)) ^ 6 := by linarith only [hge1]
      _ ≤ (d : ℝ) := h6n
  have hD_lb : 16 * M * (d : ℝ) ^ (A + 1) ≤ (incD A M d : ℝ) := Nat.le_ceil _
  have hD_ub : (incD A M d : ℝ) ≤ 17 * M * (d : ℝ) ^ (A + 1) := by
    dsimp only [incD]
    have hcl := (Nat.ceil_lt_add_one (a := 16 * M * (d : ℝ) ^ (A + 1)) (by positivity)).le
    have hge1 : (1 : ℝ) ≤ M * (d : ℝ) ^ (A + 1) := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ (A + 1) := Real.one_le_rpow hd1r (by linarith)
      nlinarith
    linarith
  have hdA_le_D : (d : ℝ) ^ A ≤ (incD A M d : ℝ) := by
    have h1a : (d : ℝ) ^ A ≤ (d : ℝ) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le hd1r (by linarith)
    have hpos : 0 ≤ (d : ℝ) ^ (A + 1) := by positivity
    nlinarith
  have hD_ge12 : 12 ≤ incD A M d := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ (A + 1) := Real.one_le_rpow hd1r (by linarith)
    have : (12 : ℝ) ≤ (incD A M d : ℝ) := by nlinarith
    exact_mod_cast this
  have hDR_lb : 32 * M * (d : ℝ) ^ 2 ≤ (incDR M d : ℝ) := Nat.le_ceil _
  have hDR_ub : (incDR M d : ℝ) ≤ 33 * M * (d : ℝ) ^ 2 := by
    dsimp only [incDR]
    have hcl := (Nat.ceil_lt_add_one (a := 32 * M * (d : ℝ) ^ 2) (by positivity)).le
    have hge1 : (1 : ℝ) ≤ M * (d : ℝ) ^ 2 := by nlinarith
    linarith
  have hDR_pos : 0 < incDR M d := by
    have : (0 : ℝ) < (incDR M d : ℝ) := by nlinarith
    exact_mod_cast this
  have hL1_ge1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ (4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL1_pos : 1 ≤ incL1 d := by
    have : (1 : ℝ) ≤ (incL1 d : ℝ) := hL1_ge1.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hL1_ub : (incL1 d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ (4 : ℝ) := by
    dsimp only [incL1]
    have hcl := (Nat.ceil_lt_add_one (a := (Real.log (d : ℝ)) ^ (4 : ℝ)) (by linarith)).le
    linarith
  have hd14_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hd1r (by norm_num)
  have hL2_pos : 1 ≤ incL2 d := by
    have : (1 : ℝ) ≤ (incL2 d : ℝ) := hd14_ge1.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hL2_ub : (incL2 d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [incL2]
    have hcl := (Nat.ceil_lt_add_one (a := (d : ℝ) ^ ((1 : ℝ) / 4)) (by linarith)).le
    linarith
  have hL1_le_L2 : incL1 d ≤ incL2 d := by
    have : (incL1 d : ℝ) ≤ (incL2 d : ℝ) := hL1_ub.trans (h7d.trans (Nat.le_ceil _))
    exact_mod_cast this
  have h8L2_le_d : 8 * incL2 d ≤ d := by
    rw [Real.rpow_one] at h8d
    have : (8 * incL2 d : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hD_rpos : (0 : ℝ) < (incD A M d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_ub : Real.log (incD A M d : ℝ) ≤ (A + 2 + Real.log (17 * M)) * Real.log (d : ℝ) := by
    have hlog17_nn : 0 ≤ Real.log (17 * M) := Real.log_nonneg (by linarith)
    calc Real.log (incD A M d : ℝ) ≤ Real.log (17 * M * (d : ℝ) ^ (A + 1)) :=
          Real.log_le_log hD_rpos hD_ub
      _ = Real.log (17 * M) + (A + 1) * Real.log (d : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hdp]
      _ ≤ (A + 2 + Real.log (17 * M)) * Real.log (d : ℝ) := by nlinarith
  have hlogD1_ub :
      Real.log ((incD A M d : ℝ) + 1) ≤ (A + 2 + Real.log (18 * M)) * Real.log (d : ℝ) := by
    have hlog18_nn : 0 ≤ Real.log (18 * M) := Real.log_nonneg (by linarith)
    have hD1_ub : (incD A M d : ℝ) + 1 ≤ 18 * M * (d : ℝ) ^ (A + 1) := by
      have : (1 : ℝ) ≤ M * (d : ℝ) ^ (A + 1) := by
        have := Real.one_le_rpow hd1r (by linarith : (0 : ℝ) ≤ A + 1); nlinarith
      linarith
    calc Real.log ((incD A M d : ℝ) + 1) ≤ Real.log (18 * M * (d : ℝ) ^ (A + 1)) :=
          Real.log_le_log (by linarith) hD1_ub
      _ = Real.log (18 * M) + (A + 1) * Real.log (d : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hdp]
      _ ≤ (A + 2 + Real.log (18 * M)) * Real.log (d : ℝ) := by nlinarith
  have hlog4D_ub :
      Real.log (4 * (incD A M d : ℝ)) ≤ (68 * M + 4 * (A + 2)) * Real.log (d : ℝ) := by
    have h4D : 4 * (incD A M d : ℝ) ≤ 68 * M * (d : ℝ) ^ (A + 1) := by linarith
    have hlog68 : Real.log (68 * M) ≤ 68 * M :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc Real.log (4 * (incD A M d : ℝ)) ≤ Real.log (68 * M * (d : ℝ) ^ (A + 1)) :=
          Real.log_le_log (by positivity) h4D
      _ = Real.log (68 * M) + (A + 1) * Real.log (d : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hdp]
      _ ≤ (68 * M + 4 * (A + 2)) * Real.log (d : ℝ) := by nlinarith
  exact ⟨hd16, hd_prop, hd32, hd2, hL1, hLL1, hU1, hLtau, hceil6, hD_ge12, hDR_pos,
    hD_lb, hD_ub, hdA_le_D, hDR_lb, hDR_ub, hL1_pos, by omega, by omega, hL1_le_L2,
    hL2_pos, by omega, hL1_ub, hL2_ub, hlogD_ub, hlogD1_ub, hlog4D_ub⟩

private lemma inc_fail_prob_le {A M : ℝ} {d : ℕ} (hA : 1 ≤ A) (hd16 : 16 ≤ d)
    (hD_ge12 : 12 ≤ incD A M d) (hdA_le_D : (d : ℝ) ^ A ≤ (incD A M d : ℝ))
    (hEps_pos : 0 < incEps d) (hEps_le10 : incEps d ≤ 1 / 10) :
    Real.exp (-(incPs A M d * (d : ℝ))) +
    2 * Real.exp (-((incPs A M d * (d : ℝ) / 16) ^ 2 /
      (2 * (incPs A M d * (d : ℝ)) + incPs A M d * (d : ℝ) / 16))) +
    (1 + (d * incD A M d : ℝ)) *
      (2 * Real.exp (-((incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) +
          incEps d * incPs A M d * ((d : ℝ) / 4) / 4)))) ≤ incPs A M d := by
  have hdp : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hD1_pos : (0 : ℝ) < (incD A M d : ℝ) + 1 := by positivity
  have hD1_ge13 : (13 : ℝ) ≤ (incD A M d : ℝ) + 1 := by
    exact_mod_cast (by omega : 13 ≤ incD A M d + 1)
  have hlogD1_ge1 : (1 : ℝ) ≤ Real.log ((incD A M d : ℝ) + 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((incD A M d : ℝ) + 1) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hPs_pos : 0 < incPs A M d := by dsimp only [incPs]; positivity
  have hps_lb : ((incD A M d : ℝ) + 1)⁻¹ ≤ incPs A M d := by
    have hd_le_D : (d : ℝ) ≤ (incD A M d : ℝ) + 1 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ A := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd1r hA
      linarith
    have h2 : 1 / (d : ℝ) ≤ incPs A M d := by
      dsimp only [incPs]
      have heps2 : (incEps d) ^ 2 ≤ 1 := by nlinarith
      rw [div_le_div_iff₀ hdp (by positivity)]
      nlinarith
    exact (inv_anti₀ hdp hd_le_D).trans (by simpa [one_div] using h2)
  have h_e2psd : (incEps d) ^ 2 * incPs A M d * (d : ℝ) =
      1024 * Real.log ((incD A M d : ℝ) + 1) := by
    dsimp only [incPs]; field_simp [hEps_pos.ne', hdp.ne']
  have h_psd_ge : 1024 * Real.log ((incD A M d : ℝ) + 1) ≤ incPs A M d * (d : ℝ) := by
    have heps2 : (incEps d) ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ incPs A M d * (d : ℝ) := by positivity
    nlinarith
  have hexp5 : Real.exp (-5 * Real.log ((incD A M d : ℝ) + 1)) =
      (((incD A M d : ℝ) + 1) ^ 5)⁻¹ := by
    rw [show (-5 * Real.log ((incD A M d : ℝ) + 1)) =
          -(((5 : ℕ) : ℝ) * Real.log ((incD A M d : ℝ) + 1)) by norm_num,
      Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hD1_pos 5)]
  have ht3_exp : 5 * Real.log ((incD A M d : ℝ) + 1) ≤
      (incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) + incEps d * incPs A M d * ((d : ℝ) / 4) / 4) := by
    set μ : ℝ := incPs A M d * ((d : ℝ) / 4)
    have hμ_pos : 0 < μ := by positivity
    have hmu_eq : incEps d * incPs A M d * ((d : ℝ) / 4) = incEps d * μ := by
      dsimp only [μ]; ring
    rw [hmu_eq]
    have hden_le : 2 * μ + incEps d * μ / 4 ≤ 3 * μ := by nlinarith only [hμ_pos, hEps_le10]
    have hnum_eq : (incEps d * μ / 4) ^ 2 = (incEps d) ^ 2 * μ ^ 2 / 16 := by ring
    have h1 : (incEps d) ^ 2 * μ / 48 ≤ (incEps d * μ / 4) ^ 2 / (2 * μ + incEps d * μ / 4) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), hnum_eq]
      nlinarith only [hden_le, mul_nonneg (sq_nonneg (incEps d)) (sq_nonneg μ),
        mul_nonneg (sq_nonneg (incEps d)) hμ_pos.le]
    have h2 : (incEps d) ^ 2 * μ / 48 = (1024 / 192) * Real.log ((incD A M d : ℝ) + 1) := by
      dsimp only [μ]; linarith only [h_e2psd]
    linarith only [h1, h2, hlogD1_ge1]
  have ht3 : (1 + (d * incD A M d : ℝ)) *
      (2 * Real.exp (-((incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) +
          incEps d * incPs A M d * ((d : ℝ) / 4) / 4)))) ≤ incPs A M d / 3 := by
    have hle_e : Real.exp (-((incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) +
          incEps d * incPs A M d * ((d : ℝ) / 4) / 4))) ≤
        (((incD A M d : ℝ) + 1) ^ 5)⁻¹ := by
      rw [← hexp5]; exact Real.exp_le_exp.mpr (by linarith only [ht3_exp])
    have hfac : (1 + (d * incD A M d : ℝ)) * 2 ≤ 4 * ((incD A M d : ℝ) + 1) ^ 2 := by
      have hd_le : (d : ℝ) ≤ (incD A M d : ℝ) + 1 := by
        have : (d : ℝ) ≤ (d : ℝ) ^ A := by
          simpa using Real.rpow_le_rpow_of_exponent_le hd1r hA
        linarith only [this, hdA_le_D]
      nlinarith only [hd_le, hdp, hD1_ge13]
    calc (1 + (d * incD A M d : ℝ)) * (2 * Real.exp _)
        = ((1 + (d * incD A M d : ℝ)) * 2) * Real.exp _ := by ring
      _ ≤ (4 * ((incD A M d : ℝ) + 1) ^ 2) * (((incD A M d : ℝ) + 1) ^ 5)⁻¹ :=
          mul_le_mul hfac hle_e (Real.exp_pos _).le (by positivity)
      _ = 4 / ((incD A M d : ℝ) + 1) ^ 3 := by field_simp [hD1_pos.ne']
      _ ≤ ((incD A M d : ℝ) + 1)⁻¹ / 3 := by
          rw [div_le_div_iff₀ (pow_pos hD1_pos 3) (by norm_num)]
          have hinv : ((incD A M d : ℝ) + 1)⁻¹ * ((incD A M d : ℝ) + 1) ^ 3 =
              ((incD A M d : ℝ) + 1) ^ 2 := by field_simp [hD1_pos.ne']
          rw [hinv]; nlinarith only [hD1_ge13]
      _ ≤ incPs A M d / 3 := by linarith only [hps_lb]
  have ht2 : 2 * Real.exp (-((incPs A M d * (d : ℝ) / 16) ^ 2 /
      (2 * (incPs A M d * (d : ℝ)) + incPs A M d * (d : ℝ) / 16))) ≤ incPs A M d / 3 := by
    set μ := incPs A M d * (d : ℝ)
    have hμ_pos : 0 < μ := by positivity
    have hexp : (μ / 16) ^ 2 / (2 * μ + μ / 16) = μ / 528 := by field_simp [hμ_pos.ne']; ring
    have hμ_huge : 100000 * Real.log ((incD A M d : ℝ) + 1) ≤ μ := by
      have h100 : (100 : ℝ) * (incEps d) ^ 2 ≤ 1 := by nlinarith only [hEps_pos, hEps_le10]
      have := mul_le_mul_of_nonneg_right h100 hμ_pos.le
      have h_eq : (incEps d) ^ 2 * μ = 1024 * Real.log ((incD A M d : ℝ) + 1) := by
        dsimp only [μ]; linarith only [h_e2psd]
      linarith only [this, h_eq, hlogD1_ge1]
    rw [hexp]
    calc 2 * Real.exp (-(μ / 528))
        ≤ 2 * (((incD A M d : ℝ) + 1) ^ 5)⁻¹ := by
          rw [← hexp5]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hμ_huge, hlogD1_ge1])) (by norm_num)
      _ ≤ ((incD A M d : ℝ) + 1)⁻¹ / 3 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hD1_pos 5) (by norm_num)]
          have hinv : ((incD A M d : ℝ) + 1)⁻¹ * ((incD A M d : ℝ) + 1) ^ 5 =
              ((incD A M d : ℝ) + 1) ^ 4 := by field_simp [hD1_pos.ne']
          have hpow4 : (13 : ℝ) ^ 4 ≤ ((incD A M d : ℝ) + 1) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hD1_ge13 4
          rw [hinv]; linarith only [hpow4]
      _ ≤ incPs A M d / 3 := by linarith only [hps_lb]
  have ht1 : Real.exp (-(incPs A M d * (d : ℝ))) ≤ incPs A M d / 3 := by
    calc Real.exp (-(incPs A M d * (d : ℝ)))
        ≤ (((incD A M d : ℝ) + 1) ^ 5)⁻¹ := by
          rw [← hexp5]; exact Real.exp_le_exp.mpr (by linarith only [h_psd_ge, hlogD1_ge1])
      _ ≤ ((incD A M d : ℝ) + 1)⁻¹ / 3 := by
          rw [div_eq_mul_inv, ← one_div, div_le_iff₀ (pow_pos hD1_pos 5)]
          have : ((incD A M d : ℝ) + 1)⁻¹ * (3 : ℝ)⁻¹ * ((incD A M d : ℝ) + 1) ^ 5 =
              ((incD A M d : ℝ) + 1) ^ 4 / 3 := by field_simp [hD1_pos.ne']
          have hpow4 : (13 : ℝ) ^ 4 ≤ ((incD A M d : ℝ) + 1) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hD1_ge13 4
          rw [this]; linarith only [hpow4]
      _ ≤ incPs A M d / 3 := by linarith only [hps_lb]
  linarith only [ht1, ht2, ht3]

private noncomputable def incClll (A M : ℝ) : ℝ :=
  8 + 4 * (incT_exp A : ℝ) + (incT_exp A : ℝ) * Real.log (33 * M) +
    Real.log (208 * 33 * M) + Real.log (128 : ℝ) +
    200000 * (A + 2 + Real.log (18 * M)) ^ 2

private structure SecParamPart1A (A M : ℝ) (d : ℕ) : Prop where
  hTheta_pos : 0 < incTheta d
  hTheta_le : incTheta d ≤ 1 / 4
  hTheta_d : 2 ≤ incTheta d * (d : ℝ) / 6
  hEps_pos : 0 < incEps d
  hEps_le : incEps d ≤ 1 / 5
  hEps_inv : (incEps d)⁻¹ = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4)
  hRho1_lt : (1 / 4 : ℝ) < 1 - 5 * incEps d
  hS_ge2 : 2 ≤ incS d
  h5EpsS : 5 * incEps d * (incS d : ℝ) ≤ 1 / 4
  hSm1_lb : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) / 40 ≤ ((incS d - 1 : ℕ) : ℝ)
  hS_inv : 1 / (20 * incEps d) = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) / 20
  hT_pos : 0 < incT M d
  hT_le : incT M d ≤ (incDR M d : ℝ)
  hT_t : 8 * (incT_exp A : ℝ) ≤ incT M d
  hT'0 : 0 ≤ incT' M d
  hT'T : incT' M d ≤ incT M d
  hT'q : (incL2 d : ℝ) ≤ incT' M d
  hT'rho : (d : ℝ) ^ (-(1 : ℝ) / 8) < incT' M d / (incDR M d : ℝ)
  hPblk_pos : 0 ≤ incPblk A M d
  hPblk_le1 : incPblk A M d ≤ 1
  hPs_pos : 0 < incPs A M d
  hPs_le1 : incPs A M d ≤ 1
  hPs_ub : incPs A M d ≤
    1024 * (A + 2 + Real.log (18 * M)) * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) / (d : ℝ)
  hPint_pos : 0 < incPint A M d
  hPint_le1 : incPint A M d ≤ 1
  hfail_prob :
    Real.exp (-(incPs A M d * (d : ℝ))) +
    2 * Real.exp (-((incPs A M d * (d : ℝ) / 16) ^ 2 /
      (2 * (incPs A M d * (d : ℝ)) + incPs A M d * (d : ℝ) / 16))) +
    (1 + (d * incD A M d : ℝ)) *
      (2 * Real.exp (-((incEps d * incPs A M d * ((d : ℝ) / 4) / 4) ^ 2 /
        (2 * (incPs A M d * ((d : ℝ) / 4)) +
          incEps d * incPs A M d * ((d : ℝ) / 4) / 4)))) ≤ incPs A M d
  hsurv_ps : 12 * incPs A M d ≤ 1 / 16
  hsurv_th : 2 * incTheta d / incEps d ≤ 1 / 16

private structure SecParamPart1A1 (A M : ℝ) (d : ℕ) : Prop where
  hTheta_pos : 0 < incTheta d
  hTheta_le : incTheta d ≤ 1 / 4
  hTheta_d : 2 ≤ incTheta d * (d : ℝ) / 6
  hEps_pos : 0 < incEps d
  hEps_le10 : incEps d ≤ 1 / 10
  hEps_le : incEps d ≤ 1 / 5
  hEps_inv : (incEps d)⁻¹ = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4)
  hRho1_lt : (1 / 4 : ℝ) < 1 - 5 * incEps d
  hS_ge2 : 2 ≤ incS d
  h5EpsS : 5 * incEps d * (incS d : ℝ) ≤ 1 / 4
  hSm1_lb : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) / 40 ≤ ((incS d - 1 : ℕ) : ℝ)
  hS_inv : 1 / (20 * incEps d) = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) / 20
  hT_pos : 0 < incT M d
  hT_le : incT M d ≤ (incDR M d : ℝ)
  hT_t : 8 * (incT_exp A : ℝ) ≤ incT M d
  hT'0 : 0 ≤ incT' M d
  hT'T : incT' M d ≤ incT M d
  hT'q : (incL2 d : ℝ) ≤ incT' M d
  hT'rho : (d : ℝ) ^ (-(1 : ℝ) / 8) < incT' M d / (incDR M d : ℝ)

private lemma eventually_sec_params_part1A1 (A M τ : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ d : ℕ in Filter.atTop, SecParamPart1A1 A M d := by
  let t : ℕ := incT_exp A
  have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hbas := eventually_basic_inc_params A M τ d₀_prop hA hM hτ
  have hth_ub : ∀ᶠ d : ℕ in Filter.atTop,
      384 * Real.log (Real.log (Real.log (d : ℝ))) ≤ Real.log (d : ℝ) := by
    filter_upwards [eventually_u_rpow_le_ll 384 1 1 zero_le_one zero_lt_one,
      eventually_ll_rpow_le_log 1 1 1 zero_le_one zero_lt_one] with d h1 h2
    simp only [Real.rpow_one, one_mul] at h1 h2; linarith
  have hth_d : ∀ᶠ d : ℕ in Filter.atTop, Real.log (d : ℝ) ≤ (d : ℝ) := by
    filter_upwards [eventually_log_rpow_le_nat 1 1 1 zero_le_one zero_lt_one] with d h
    simpa [Real.rpow_one] using h
  have hL_104 : ∀ᶠ d : ℕ in Filter.atTop, (10 : ℝ) ^ (4 : ℝ) ≤ Real.log (d : ℝ) :=
    tendsto_log_nat.eventually (Filter.eventually_ge_atTop _)
  have hLL512_le_d16 : ∀ᶠ d : ℕ in Filter.atTop,
      2 * (Real.log (Real.log (d : ℝ))) ^ (512 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 16) := by
    filter_upwards [eventually_ll_rpow_le_log 2 512 1 (by norm_num) zero_lt_one,
      eventually_log_rpow_le_nat 1 1 (1 / 16) zero_le_one (by norm_num)] with d h1 h2
    simp only [one_mul, Real.rpow_one] at h1 h2; exact h1.trans h2
  have hd_t : ∀ᶠ d : ℕ in Filter.atTop, 8 * (t : ℝ) ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  have hgamma_u : ∀ᶠ d : ℕ in Filter.atTop,
      (42000 * (t : ℝ)) * Real.log (Real.log (Real.log (d : ℝ))) ≤
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := by
    filter_upwards [eventually_u_rpow_le_ll (42000 * (t : ℝ)) 1 1 zero_le_one zero_lt_one,
      eventually_ll_rpow_le_log 1 1 (1 / 8) zero_le_one (by norm_num)] with d h1 h2
    simp only [Real.rpow_one, one_mul] at h1 h2; exact h1.trans h2
  filter_upwards [hbas, hth_ub, hth_d, hL_104, hLL512_le_d16, hd_t, hgamma_u]
    with d hB hth_ub' hth_d' heps_ub' hLL512' hd_t' hgamma_u'
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set U : ℝ := Real.log LL
  have hdp : (0 : ℝ) < (d : ℝ) := by have := hB.hd16; positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 1 ≤ d)
  have hL1 : 1 ≤ L := hB.hL1
  have hLL1 : 1 ≤ LL := hB.hLL1
  have hU1 : 1 ≤ U := hB.hU1
  have hDR_rpos : (0 : ℝ) < (incDR M d : ℝ) := Nat.cast_pos.mpr hB.hDR_pos
  have hTheta_pos : 0 < incTheta d := by dsimp only [incTheta]; positivity
  have hTheta_le : incTheta d ≤ 1 / 4 := by
    dsimp only [incTheta]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < L)]
    linarith
  have hTheta_d : 2 ≤ incTheta d * (d : ℝ) / 6 := by
    dsimp only [incTheta]
    have h1 : 16 * L ≤ 16 * (d : ℝ) := by linarith
    have h2 : 16 * (d : ℝ) ≤ 16 * U * (d : ℝ) := by nlinarith
    have h3 : 2 * L ≤ 16 * U * (d : ℝ) := by linarith
    have h4 : 2 ≤ 16 * U * (d : ℝ) / L := (le_div_iff₀ (by linarith : 0 < L)).mpr h3
    calc (2 : ℝ) ≤ 16 * U * (d : ℝ) / L := h4
      _ = 96 * U / L * (d : ℝ) / 6 := by ring
  have hEps_pos : 0 < incEps d := Real.rpow_pos_of_pos (by linarith) _
  have hL14_ge10 : (10 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) heps_ub' (by norm_num)
  have hEps_inv : (incEps d)⁻¹ = L ^ ((1 : ℝ) / 4) := by
    dsimp only [incEps]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), inv_inv]
  have hEps_le10 : incEps d ≤ 1 / 10 := by
    have : 10 ≤ (incEps d)⁻¹ := by rw [hEps_inv]; exact hL14_ge10
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) this
    simpa [one_div] using this
  have hEps_le : incEps d ≤ 1 / 5 := by linarith
  have hRho1_lt : (1 / 4 : ℝ) < 1 - 5 * incEps d := by linarith
  have hS_inv : 1 / (20 * incEps d) = L ^ ((1 : ℝ) / 4) / 20 := by
    rw [div_eq_mul_inv, mul_inv, ← hEps_inv]; ring
  have hL18_ge : 40000 * (t : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by
    have : 40000 * (t : ℝ) * 1 ≤ 42000 * (t : ℝ) * U := by nlinarith
    linarith
  have hL14_ge : 40000 ≤ L ^ ((1 : ℝ) / 4) := by
    have h1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 8) := Real.one_le_rpow hL1 (by norm_num)
    have hsq : L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 8) * L ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    nlinarith
  have hS_ge2 : 2 ≤ incS d := by
    dsimp only [incS]
    rw [hS_inv]
    exact Nat.le_floor (by norm_num; linarith)
  have h5EpsS : 5 * incEps d * (incS d : ℝ) ≤ 1 / 4 := by
    have hfl : (incS d : ℝ) ≤ 1 / (20 * incEps d) := Nat.floor_le (by positivity)
    calc 5 * incEps d * (incS d : ℝ) ≤ 5 * incEps d * (1 / (20 * incEps d)) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
      _ = 1 / 4 := by field_simp [hEps_pos.ne']; ring
  have hSm1_lb : L ^ ((1 : ℝ) / 4) / 40 ≤ ((incS d - 1 : ℕ) : ℝ) := by
    have hfl : 1 / (20 * incEps d) - 1 < (incS d : ℝ) := Nat.sub_one_lt_floor _
    rw [hS_inv] at hfl
    have hcast : ((incS d - 1 : ℕ) : ℝ) = (incS d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ incS d), Nat.cast_one]
    rw [hcast]; linarith
  have hexp_U : Real.exp (-512 * U) = (LL ^ (512 : ℝ))⁻¹ := by
    rw [show (-512 * U) = -(512 * U) by ring, Real.exp_neg]
    congr 1; dsimp only [U]
    rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < LL)]
  have hLL512_pos : 0 < LL ^ (512 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hT_pos : 0 < incT M d := by dsimp only [incT]; positivity
  have hT_le : incT M d ≤ (incDR M d : ℝ) := by
    dsimp only [incT]
    exact mul_le_of_le_one_right hDR_rpos.le (Real.exp_le_one_iff.mpr (by linarith only [hU1]))
  have hT_lb_d : (d : ℝ) ^ ((31 : ℝ) / 16) ≤ incT M d := by
    dsimp only [incT]; rw [hexp_U]
    have h1 : (d : ℝ) ^ ((31 : ℝ) / 16) * (d : ℝ) ^ ((1 : ℝ) / 16) = (d : ℝ) ^ 2 := by
      rw [← Real.rpow_add hdp, show ((31 : ℝ) / 16 + 1 / 16) = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h2 : (d : ℝ) ^ ((31 : ℝ) / 16) * LL ^ (512 : ℝ) ≤ (incDR M d : ℝ) := by
      have hLL_le : LL ^ (512 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 16) := by
        linarith only [hLL512', hLL512_pos]
      calc (d : ℝ) ^ ((31 : ℝ) / 16) * LL ^ (512 : ℝ)
          ≤ (d : ℝ) ^ ((31 : ℝ) / 16) * (d : ℝ) ^ ((1 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hLL_le (by positivity)
        _ = (d : ℝ) ^ 2 := h1
        _ ≤ 32 * M * (d : ℝ) ^ 2 := by nlinarith only [hM, sq_nonneg (d : ℝ)]
        _ ≤ (incDR M d : ℝ) := hB.hDR_lb
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hLL512_pos).mpr h2
  have hT_t : 8 * (t : ℝ) ≤ incT M d := by
    have : (d : ℝ) ≤ (d : ℝ) ^ ((31 : ℝ) / 16) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hd1r (show (1 : ℝ) ≤ 31 / 16 by norm_num)
    linarith only [hd_t', this, hT_lb_d]
  have hT'0 : 0 ≤ incT' M d := by dsimp only [incT']; positivity
  have hT'T : incT' M d ≤ incT M d := by
    dsimp only [incT']
    have hle1 : (d : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 := by
      rw [show (-(1 : ℝ) / 16) = -((1 : ℝ) / 16) by ring, Real.rpow_neg hdp.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd1r (by norm_num))
    exact mul_le_of_le_one_right hT_pos.le hle1
  have hT'q : (incL2 d : ℝ) ≤ incT' M d := by
    have h1 : (d : ℝ) ^ ((15 : ℝ) / 8) ≤ incT' M d := by
      dsimp only [incT']
      calc (d : ℝ) ^ ((15 : ℝ) / 8)
          = (d : ℝ) ^ ((31 : ℝ) / 16) * (d : ℝ) ^ (-(1 : ℝ) / 16) := by
            rw [← Real.rpow_add hdp]; norm_num
        _ ≤ incT M d * (d : ℝ) ^ (-(1 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right hT_lb_d (by positivity)
    have h2 : 2 * (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ ((15 : ℝ) / 8) := by
      have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((13 : ℝ) / 8) := by
        have h1d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 2 ≤ d)
        exact h1d.trans (by
          simpa using Real.rpow_le_rpow_of_exponent_le hd1r (show (1 : ℝ) ≤ 13 / 8 by norm_num))
      calc 2 * (d : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (d : ℝ) ^ ((13 : ℝ) / 8) * (d : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (d : ℝ) ^ ((15 : ℝ) / 8) := by rw [← Real.rpow_add hdp]; norm_num
    linarith only [hB.hL2_ub, h1, h2]
  have hT'rho : (d : ℝ) ^ (-(1 : ℝ) / 8) < incT' M d / (incDR M d : ℝ) := by
    dsimp only [incT', incT]
    rw [mul_assoc, mul_div_cancel_left₀ _ hDR_rpos.ne', hexp_U]
    have h1 : (d : ℝ) ^ (-(1 : ℝ) / 8) =
        ((d : ℝ) ^ ((1 : ℝ) / 16))⁻¹ * (d : ℝ) ^ (-(1 : ℝ) / 16) := by
      rw [← Real.rpow_neg hdp.le, ← Real.rpow_add hdp]; norm_num
    rw [h1]
    have hstrict : LL ^ (512 : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 16) := by
      linarith only [hLL512', hLL512_pos]
    exact mul_lt_mul_of_pos_right (inv_strictAnti₀ hLL512_pos hstrict) (by positivity)
  exact ⟨hTheta_pos, hTheta_le, hTheta_d, hEps_pos, hEps_le10, hEps_le, hEps_inv, hRho1_lt,
    hS_ge2, h5EpsS, hSm1_lb, hS_inv, hT_pos, hT_le, hT_t, hT'0, hT'T, hT'q, hT'rho⟩

private lemma eventually_sec_params_part1A (A B' M τ : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hB' : 1 ≤ B') (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ d : ℕ in Filter.atTop, SecParamPart1A A M d := by
  let t : ℕ := incT_exp A
  have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hbas := eventually_basic_inc_params A M τ d₀_prop hA hM hτ
  have hp1 := eventually_sec_params_part1A1 A M τ d₀_prop hA hM hτ
  have hcap_d1 : ∀ᶠ d : ℕ in Filter.atTop,
      100000 * B' * M * (A + 2 + Real.log (17 * M)) ≤ Real.log (d : ℝ) :=
    tendsto_log_nat.eventually (Filter.eventually_ge_atTop _)
  have hC_D :=
    eventually_log_rpow_le_nat (68 * M + 4 * (A + 2)) 4 (1 / 8) (by norm_num) (by norm_num)
  have hu_u : ∀ᶠ d : ℕ in Filter.atTop,
      (4000 : ℝ) * Real.log (Real.log (Real.log (d : ℝ))) ≤
        (Real.log (d : ℝ)) ^ ((5 : ℝ) / 8) := by
    filter_upwards [eventually_u_rpow_le_ll 4000 1 1 zero_le_one zero_lt_one,
      eventually_ll_rpow_le_log 1 1 (5 / 8) zero_le_one (by norm_num)] with d h1 h2
    simp only [Real.rpow_one, one_mul] at h1 h2; exact h1.trans h2
  have hlll_bd :=
    eventually_log_rpow_le_nat (4 * max 1 (incClll A M)) 3 (3 / 8) (by norm_num) (by norm_num)
  filter_upwards [hbas, hp1, hcap_d1, hC_D, hu_u, hlll_bd]
    with d hB h1 hcap_d1' hC_D' hu_u' hlll_bd'
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set U : ℝ := Real.log LL
  have hdp : (0 : ℝ) < (d : ℝ) := by have := hB.hd16; positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 1 ≤ d)
  have hL1 : 1 ≤ L := hB.hL1
  have hU1 : 1 ≤ U := hB.hU1
  have hD_pos : 1 ≤ incD A M d := by have := hB.hD_ge12; omega
  have hDR_rpos : (0 : ℝ) < (incDR M d : ℝ) := Nat.cast_pos.mpr hB.hDR_pos
  have hTheta_pos := h1.hTheta_pos
  have hEps_pos := h1.hEps_pos
  have hEps_le10 := h1.hEps_le10
  have hEps_inv := h1.hEps_inv
  have hT_pos := h1.hT_pos
  have hT_le := h1.hT_le
  have hL2_le_L4 : L ^ (2 : ℝ) ≤ L ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hPblk_pos : 0 ≤ incPblk A M d := by
    dsimp only [incPblk]
    have : 0 ≤ Real.log (incD A M d : ℝ) := Real.log_nonneg (by exact_mod_cast hD_pos)
    positivity
  have hPblk_le1 : incPblk A M d ≤ 1 := by
    dsimp only [incPblk, incTheta]
    have hlog17_nn : 0 ≤ Real.log (17 * M) := Real.log_nonneg (by linarith only [hM])
    have h1 : 32 * Real.log (incD A M d : ℝ) ≤ 32 * (A + 2 + Real.log (17 * M)) * L := by
      linarith only [hB.hlogD_ub]
    have hLsq_eq : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    have hL4_d18 : L ^ (4 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
      have hge1 : (1 : ℝ) ≤ 68 * M + 4 * (A + 2) := by linarith only [hM, hA]
      have hL4_nn : 0 ≤ L ^ (4 : ℝ) := Real.rpow_nonneg (by linarith only [hL1]) _
      exact le_trans (by simpa using mul_le_mul_of_nonneg_right hge1 hL4_nn) hC_D'
    have h2 : (A + 2 + Real.log (17 * M)) * L ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
      have ha_le : A + 2 + Real.log (17 * M) ≤ L := by
        have hbm : (1 : ℝ) ≤ B' * M := by nlinarith only [hB', hM]
        nlinarith only [hcap_d1', hbm, hA, hlog17_nn]
      have hsq : (A + 2 + Real.log (17 * M)) * L ≤ L ^ (2 : ℝ) := by
        rw [hLsq_eq]; nlinarith only [ha_le, hL1]
      linarith only [hsq, hL2_le_L4, hL4_d18]
    have hden_pos : 0 < 96 * U / L * (d : ℝ) := by positivity
    rw [div_le_one hden_pos]
    have h4 : 32 * Real.log (incD A M d : ℝ) * L ≤ 96 * U * (d : ℝ) := by
      have hL2 : L ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
        have hlsq : L ≤ L ^ (2 : ℝ) := by rw [hLsq_eq]; nlinarith only [hL1]
        linarith only [hlsq, hL2_le_L4, hL4_d18]
      have hd14 : (d : ℝ) ^ ((1 : ℝ) / 8) * (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) := by
        rw [← Real.rpow_add hdp]
        simpa using Real.rpow_le_rpow_of_exponent_le hd1r
          (show (1 : ℝ) / 8 + 1 / 8 ≤ 1 by norm_num)
      have hprod : (A + 2 + Real.log (17 * M)) * L * L ≤ (d : ℝ) :=
        (mul_le_mul h2 hL2 (by linarith only [hL1]) (by positivity)).trans hd14
      nlinarith only [h1, hprod, hU1, hL1, hdp]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL1] : 0 < L)]
    linarith only [h4]
  have hPs_pos : 0 < incPs A M d := by
    dsimp only [incPs]
    have : 0 < Real.log ((incD A M d : ℝ) + 1) :=
      Real.log_pos (by have : (1 : ℝ) ≤ (incD A M d : ℝ) := by exact_mod_cast hD_pos
                       linarith only [this])
    positivity
  have hEps2_inv : ((incEps d) ^ 2)⁻¹ = L ^ ((1 : ℝ) / 2) := by
    rw [← inv_pow, hEps_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hL1])]
    norm_num
    rfl
  have hPs_ub :
      incPs A M d ≤ 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) / (d : ℝ) := by
    dsimp only [incPs]
    have hpow : L * L ^ ((1 : ℝ) / 2) = L ^ ((3 : ℝ) / 2) := by
      calc L * L ^ ((1 : ℝ) / 2)
          = L ^ (1 : ℝ) * L ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add (by linarith only [hL1]) _ _).symm
        _ = L ^ ((3 : ℝ) / 2) := by norm_num
    have h1 : 1024 * Real.log ((incD A M d : ℝ) + 1) * L ^ ((1 : ℝ) / 2) ≤
        1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB.hlogD1_ub (by norm_num : (0 : ℝ) ≤ 1024))
        (Real.rpow_nonneg (by linarith only [hL1] : 0 ≤ L) ((1 : ℝ) / 2))
      have heq : 1024 * ((A + 2 + Real.log (18 * M)) * L) * L ^ ((1 : ℝ) / 2) =
          1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) := by rw [← hpow]; ring
      linarith only [hm, heq]
    calc 1024 * Real.log ((incD A M d : ℝ) + 1) / ((incEps d) ^ 2 * (d : ℝ))
        = 1024 * Real.log ((incD A M d : ℝ) + 1) * ((incEps d) ^ 2)⁻¹ / (d : ℝ) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (1024 * Real.log ((incD A M d : ℝ) + 1))]
      _ = (1024 * Real.log ((incD A M d : ℝ) + 1) * L ^ ((1 : ℝ) / 2)) / (d : ℝ) := by
          rw [hEps2_inv]
      _ ≤ 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) / (d : ℝ) :=
          div_le_div_of_nonneg_right h1 hdp.le
  have hClll_ge : 200000 * (A + 2 + Real.log (18 * M)) ≤ max 1 (incClll A M) := by
    refine le_trans ?_ (le_max_right 1 (incClll A M))
    dsimp only [incClll]
    have hlog18_nn : 0 ≤ Real.log (18 * M) := Real.log_nonneg (by linarith only [hM])
    have h1 : 0 ≤ Real.log (33 * M) := Real.log_nonneg (by linarith only [hM])
    have h2 : 0 ≤ Real.log (208 * 33 * M) := Real.log_nonneg (by linarith only [hM])
    have h3 : 0 ≤ Real.log (128 : ℝ) := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ (t : ℝ) * Real.log (33 * M) := mul_nonneg (Nat.cast_nonneg _) h1
    have hsq : A + 2 + Real.log (18 * M) ≤ (A + 2 + Real.log (18 * M)) ^ 2 := by
      nlinarith only [hA, hlog18_nn]
    linarith only [h2, h3, h4, hsq, Nat.cast_nonneg (α := ℝ) t]
  have hPs_d38 : 192 * incPs A M d ≤ (d : ℝ) ^ (-(5 : ℝ) / 8) := by
    have hL32_le : L ^ ((3 : ℝ) / 2) ≤ L ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hlog18_nn : 0 ≤ Real.log (18 * M) := Real.log_nonneg (by linarith only [hM])
    have h1 : 192 * 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) ≤
        (d : ℝ) ^ ((3 : ℝ) / 8) := by
      calc 192 * 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)
          ≤ 200000 * (A + 2 + Real.log (18 * M)) * L ^ (3 : ℝ) := by
            have hcoeff : 192 * 1024 * (A + 2 + Real.log (18 * M)) ≤
                200000 * (A + 2 + Real.log (18 * M)) := by nlinarith only [hA, hlog18_nn]
            exact mul_le_mul hcoeff hL32_le (by positivity) (by positivity)
        _ ≤ (4 * max 1 (incClll A M)) * L ^ (3 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hClll_ge, le_max_left 1 (incClll A M)])
              (by positivity)
        _ ≤ (d : ℝ) ^ ((3 : ℝ) / 8) := hlll_bd'
    have h2 : 192 * incPs A M d ≤ (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hPs_ub (by norm_num : (0 : ℝ) ≤ 192)
      calc 192 * incPs A M d
          ≤ (192 * 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)) / (d : ℝ) := by
            have heq : 192 * (1024 * (A + 2 + Real.log (18 * M)) *
                L ^ ((3 : ℝ) / 2) / (d : ℝ)) =
                192 * 1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2) / (d : ℝ) := by ring
            linarith only [hm, heq]
        _ ≤ (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) := div_le_div_of_nonneg_right h1 hdp.le
    have h3 : (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) = (d : ℝ) ^ (-(5 : ℝ) / 8) := by
      calc (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ)
          = (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((3 : ℝ) / 8 - 1) := (Real.rpow_sub hdp _ _).symm
        _ = (d : ℝ) ^ (-(5 : ℝ) / 8) := by norm_num
    rwa [h3] at h2
  have hd_neg58_le1 : (d : ℝ) ^ (-(5 : ℝ) / 8) ≤ 1 := by
    rw [show (-(5 : ℝ) / 8) = -((5 : ℝ) / 8) by ring, Real.rpow_neg hdp.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd1r (by norm_num))
  have hsurv_ps : 12 * incPs A M d ≤ 1 / 16 := by linarith only [hPs_d38, hd_neg58_le1]
  have hPs_le1 : incPs A M d ≤ 1 := by linarith only [hsurv_ps]
  have hPint_pos : 0 < incPint A M d := by dsimp only [incPint]; positivity
  have hPint_le1 : incPint A M d ≤ 1 := by
    dsimp only [incPint]
    have h1 : (1 / 64) * incT M d ≤ (incDR M d : ℝ) := by linarith only [hT_le, hDR_rpos]
    have h2 : (incDR M d : ℝ) ≤ 32 * M * (d : ℝ) ^ 2 * (incDR M d : ℝ) ^ t := by
      have hp1 : (incDR M d : ℝ) ≤ (incDR M d : ℝ) ^ t := by
        calc (incDR M d : ℝ) = (incDR M d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (incDR M d : ℝ) ^ t := pow_le_pow_right₀ (by exact_mod_cast hB.hDR_pos) ht_pos
      have hm1 : (1 : ℝ) ≤ 32 * M * (d : ℝ) ^ 2 := by nlinarith only [hM, hd1r]
      nlinarith only [hp1, hm1, hDR_rpos]
    exact (div_le_one (by positivity)).mpr (h1.trans h2)
  have hfail_prob_bd := inc_fail_prob_le hA hB.hd16 hB.hD_ge12 hB.hdA_le_D hEps_pos hEps_le10
  have hsurv_th : 2 * incTheta d / incEps d ≤ 1 / 16 := by
    have h1 : 2 * incTheta d / incEps d = 192 * U / L ^ ((3 : ℝ) / 4) := by
      dsimp only [incTheta]
      rw [div_eq_mul_inv (2 * (96 * U / L)), hEps_inv]
      have hL34 : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by
        rw [← Real.rpow_add (by linarith only [hL1])]; norm_num
      field_simp [(by linarith only [hL1] : L ≠ 0),
        (Real.rpow_pos_of_pos (by linarith only [hL1] : 0 < L) _).ne']
      nlinarith only [hL34]
    rw [h1, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith only [hL1] : 0 < L) _)]
    have hL58 : L ^ ((5 : ℝ) / 8) ≤ L ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith only [hu_u', hL58, hU1]
  exact ⟨h1.hTheta_pos, h1.hTheta_le, h1.hTheta_d, h1.hEps_pos, h1.hEps_le, h1.hEps_inv,
    h1.hRho1_lt, h1.hS_ge2, h1.h5EpsS, h1.hSm1_lb, h1.hS_inv, h1.hT_pos, h1.hT_le, h1.hT_t,
    h1.hT'0, h1.hT'T, h1.hT'q, h1.hT'rho, hPblk_pos, hPblk_le1, hPs_pos, hPs_le1, hPs_ub,
    hPint_pos, hPint_le1, hfail_prob_bd, hsurv_ps, hsurv_th⟩

private structure SecParamPart1B (A B' M τ K : ℝ) (d : ℕ) : Prop where
  hlog48_bd : Real.log (48 * M * (d : ℝ)) ≤ (d : ℝ)
  hlog4D_bd : (2 / (d : ℝ)) * Real.log (4 * (incD A M d : ℝ)) ≤ 1
  hstrip1_bd :
    Real.log (Real.log (Real.log (d : ℝ))) + K + Real.log (66 * M) + 6 ≤
      (τ / 64) * Real.log (Real.log (d : ℝ))
  hstrip2_bd : K + Real.log (66 * M) + 4 ≤ 3 * Real.log (Real.log (Real.log (d : ℝ)))
  hstrip3_pref_bd :
    (2 / (d : ℝ)) * ((incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) +
      Real.log ((d : ℝ) + 1)) ≤ 1
  hstrip3_bd : K + Real.log (66 * M) + 5 ≤ 7 * Real.log (Real.log (Real.log (d : ℝ)))
  hcap_d_bd :
    4 * B' * M * incPblk A M d * Real.log (d : ℝ) * (d : ℝ) *
      (1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
        1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ))) ≤ 1 / 16
  hblk_poly_bd : 2 * (d : ℝ) * ((incL2 d : ℝ) ^ 2) ≤ (incD A M d : ℝ)

private lemma eventually_sec_params_part1B (A B' M τ K : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hB' : 1 ≤ B') (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ d : ℕ in Filter.atTop, SecParamPart1B A B' M τ K d := by
  have hbas := eventually_basic_inc_params A M τ d₀_prop hA hM hτ
  have hp1a := eventually_sec_params_part1A A B' M τ d₀_prop hA hB' hM hτ
  have hC_D :=
    eventually_log_rpow_le_nat (68 * M + 4 * (A + 2)) 4 (1 / 8) (by norm_num) (by norm_num)
  have hstrip1_u := eventually_u_rpow_le_ll (128 / τ) 1 1 zero_le_one zero_lt_one
  have hstrip1_c : ∀ᶠ d : ℕ in Filter.atTop,
      (128 / τ) * (K + Real.log (66 * M) + 6) ≤ Real.log (Real.log (d : ℝ)) :=
    tendsto_ll_nat.eventually (Filter.eventually_ge_atTop _)
  have hstrip2_u : ∀ᶠ d : ℕ in Filter.atTop,
      K + Real.log (66 * M) + 5 ≤ 3 * Real.log (Real.log (Real.log (d : ℝ))) :=
    (eventually_const_le_u ((K + Real.log (66 * M) + 5) / 3)).mono fun _ h => by linarith
  have hcap_d1 : ∀ᶠ d : ℕ in Filter.atTop,
      100000 * B' * M * (A + 2 + Real.log (17 * M)) ≤ Real.log (d : ℝ) :=
    tendsto_log_nat.eventually (Filter.eventually_ge_atTop _)
  have hlog48 :=
    eventually_log_rpow_le_nat (1 + Real.log (48 * M)) 1 1 zero_le_one zero_lt_one
  filter_upwards [hbas, hp1a, hC_D, hstrip1_u, hstrip1_c, hstrip2_u, hcap_d1, hlog48]
    with d hB h1A hC_D' hstrip1_u' hstrip1_c' hstrip2_u' hcap_d1' hlog48'
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set U : ℝ := Real.log LL
  have hdp : (0 : ℝ) < (d : ℝ) := by have := hB.hd16; positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 1 ≤ d)
  have hL1 : 1 ≤ L := hB.hL1
  have hU1 : 1 ≤ U := hB.hU1
  have hD_pos : 1 ≤ incD A M d := by have := hB.hD_ge12; omega
  have hL2_le_L4 : L ^ (2 : ℝ) ≤ L ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlog48_bd : Real.log (48 * M * (d : ℝ)) ≤ (d : ℝ) := by
    have hlog48_nn : 0 ≤ Real.log (48 * M) := Real.log_nonneg (by linarith)
    rw [Real.log_mul (by positivity) hdp.ne']
    rw [Real.rpow_one, Real.rpow_one] at hlog48'
    nlinarith
  have hlog4D_bd : (2 / (d : ℝ)) * Real.log (4 * (incD A M d : ℝ)) ≤ 1 := by
    have h1 : 2 * Real.log (4 * (incD A M d : ℝ)) ≤ (d : ℝ) := by
      have hL2 : L ≤ L ^ (4 : ℝ) := by
        have : L ≤ L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
        linarith
      have h2d : 2 * (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) := by
        have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((7 : ℝ) / 8) := by
          have : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
            have h16 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
            calc (2 : ℝ) = ((16 : ℝ)) ^ ((1 : ℝ) / 4) := by
                  rw [← h16, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hB.hd16) (by norm_num)
          exact this.trans (Real.rpow_le_rpow_of_exponent_le hd1r (by norm_num))
        calc 2 * (d : ℝ) ^ ((1 : ℝ) / 8)
            ≤ (d : ℝ) ^ ((7 : ℝ) / 8) * (d : ℝ) ^ ((1 : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = (d : ℝ) := by rw [← Real.rpow_add hdp]; norm_num
      have : (68 * M + 4 * (A + 2)) * L ≤ (d : ℝ) ^ ((1 : ℝ) / 8) :=
        (mul_le_mul_of_nonneg_left hL2 (by positivity)).trans hC_D'
      linarith [hB.hlog4D_ub]
    rw [div_mul_eq_mul_div, div_le_one hdp]; linarith
  have hstrip1_bd : U + K + Real.log (66 * M) + 6 ≤ (τ / 64) * LL := by
    rw [Real.rpow_one, Real.rpow_one] at hstrip1_u'
    have h1 : U ≤ (τ / 128) * LL := by
      have := mul_le_mul_of_nonneg_left hstrip1_u' (show (0 : ℝ) ≤ τ / 128 by positivity)
      have heq : (τ / 128) * (128 / τ * U) = U := by field_simp [hτ.ne']
      linarith
    have h2 : K + Real.log (66 * M) + 6 ≤ (τ / 128) * LL := by
      have := mul_le_mul_of_nonneg_left hstrip1_c' (show (0 : ℝ) ≤ τ / 128 by positivity)
      have heq : (τ / 128) * (128 / τ * (K + Real.log (66 * M) + 6)) =
          K + Real.log (66 * M) + 6 := by field_simp [hτ.ne']
      linarith
    linarith
  have hstrip2_bd : K + Real.log (66 * M) + 4 ≤ 3 * U := by linarith
  have hstrip3_bd : K + Real.log (66 * M) + 5 ≤ 7 * U := by linarith
  have hstrip3_pref_bd :
      (2 / (d : ℝ)) * ((incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) +
        Real.log ((d : ℝ) + 1)) ≤ 1 := by
    have hS_ub : (incS d : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
      have hEps_pos := h1A.hEps_pos
      have : (incS d : ℝ) ≤ 1 / (20 * incEps d) := Nat.floor_le (by positivity)
      rw [h1A.hS_inv] at this
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ L) ((1 : ℝ) / 4)]
    have hlogD2 : Real.log ((incD A M d : ℝ) ^ 2 + 1) ≤ 2 * Real.log (4 * (incD A M d : ℝ)) := by
      have h1 : (incD A M d : ℝ) ^ 2 + 1 ≤ (4 * (incD A M d : ℝ)) ^ 2 := by
        have : (1 : ℝ) ≤ (incD A M d : ℝ) := by exact_mod_cast hD_pos
        nlinarith
      calc Real.log ((incD A M d : ℝ) ^ 2 + 1) ≤ Real.log ((4 * (incD A M d : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (4 * (incD A M d : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlogd1 : Real.log ((d : ℝ) + 1) ≤ 2 * L := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 2 ≤ d)
      have hsq : (d : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
      calc Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
    have hL54 : L ^ ((1 : ℝ) / 4) * L ≤ L ^ (2 : ℝ) := by
      calc L ^ ((1 : ℝ) / 4) * L
          = L ^ ((1 : ℝ) / 4) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) / 4 + 1) := (Real.rpow_add (by linarith only [hL1]) _ _).symm
        _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hterm : (incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1) ≤
        3 * (68 * M + 4 * (A + 2)) * L ^ (2 : ℝ) := by
      have hL2_ge : L ≤ L ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith only [hL1]
      have hlogD2_nn : 0 ≤ Real.log ((incD A M d : ℝ) ^ 2 + 1) :=
        Real.log_nonneg (by nlinarith only [sq_nonneg (incD A M d : ℝ)])
      have hlogD2_ub : Real.log ((incD A M d : ℝ) ^ 2 + 1) ≤
          2 * ((68 * M + 4 * (A + 2)) * L) :=
        hlogD2.trans (mul_le_mul_of_nonneg_left hB.hlog4D_ub (by norm_num))
      have hmul1 : (incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) ≤
          L ^ ((1 : ℝ) / 4) * (2 * ((68 * M + 4 * (A + 2)) * L)) :=
        mul_le_mul hS_ub hlogD2_ub hlogD2_nn (Real.rpow_nonneg (by linarith only [hL1]) _)
      have hCpos : 0 ≤ 68 * M + 4 * (A + 2) := by linarith only [hM, hA]
      have hC2 : (2 : ℝ) ≤ 68 * M + 4 * (A + 2) := by linarith only [hM, hA]
      have hL2nn : 0 ≤ L ^ (2 : ℝ) := Real.rpow_nonneg (by linarith only [hL1]) (2 : ℝ)
      calc (incS d : ℝ) * Real.log ((incD A M d : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1)
          ≤ L ^ ((1 : ℝ) / 4) * (2 * ((68 * M + 4 * (A + 2)) * L)) + 2 * L :=
            add_le_add hmul1 hlogd1
        _ = 2 * (68 * M + 4 * (A + 2)) * (L ^ ((1 : ℝ) / 4) * L) + 2 * L := by ring
        _ ≤ 2 * (68 * M + 4 * (A + 2)) * L ^ (2 : ℝ) + 2 * L ^ (2 : ℝ) := by
            nlinarith only [hL54, hL2_ge, hCpos]
        _ ≤ 3 * (68 * M + 4 * (A + 2)) * L ^ (2 : ℝ) := by
            have hC2L := mul_le_mul_of_nonneg_right hC2 hL2nn
            linarith only [hC2L]
    have h6_d : 6 * (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) := by
      have h6le : (6 : ℝ) ≤ (d : ℝ) ^ ((7 : ℝ) / 8) := by
        have h32_78 : (6 : ℝ) ≤ (32 : ℝ) ^ ((7 : ℝ) / 8) := by
          have : (6 : ℝ) ^ (8 : ℝ) ≤ (32 : ℝ) ^ (7 : ℝ) := by norm_num
          calc (6 : ℝ) = ((6 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ ((32 : ℝ) ^ (7 : ℝ)) ^ ((1 : ℝ) / 8) :=
                Real.rpow_le_rpow (by positivity) this (by norm_num)
            _ = (32 : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        exact h32_78.trans
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hB.hd32) (by norm_num))
      calc 6 * (d : ℝ) ^ ((1 : ℝ) / 8)
          ≤ (d : ℝ) ^ ((7 : ℝ) / 8) * (d : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right h6le (by positivity)
        _ = (d : ℝ) := by rw [← Real.rpow_add hdp]; norm_num
    have hCD2 : (68 * M + 4 * (A + 2)) * L ^ (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 8) :=
      (mul_le_mul_of_nonneg_left hL2_le_L4 (by positivity)).trans hC_D'
    rw [div_mul_eq_mul_div, div_le_one hdp]; linarith only [hterm, h6_d, hCD2]
  have hcap_d_bd :
      4 * B' * M * incPblk A M d * L * (d : ℝ) *
        (1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
          1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ))) ≤ 1 / 16 := by
    have hlog17_nn : 0 ≤ Real.log (17 * M) := Real.log_nonneg (by linarith only [hM])
    have hpblk_d : incPblk A M d * (d : ℝ) ≤ (A + 2 + Real.log (17 * M)) * L ^ (2 : ℝ) := by
      dsimp only [incPblk, incTheta]
      have hdiv : 32 * Real.log (incD A M d : ℝ) / (96 * U / L * (d : ℝ)) * (d : ℝ) =
          Real.log (incD A M d : ℝ) * L / (3 * U) := by
        field_simp [hdp.ne', (by linarith only [hL1] : L ≠ 0),
          (by linarith only [hU1] : U ≠ 0)]; ring
      rw [hdiv]
      have h1 : Real.log (incD A M d : ℝ) * L ≤ (A + 2 + Real.log (17 * M)) * L ^ (2 : ℝ) := by
        have hLsq_eq : L ^ (2 : ℝ) = L * L := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        rw [hLsq_eq]
        nlinarith only [hB.hlogD_ub, hL1]
      have h2 : Real.log (incD A M d : ℝ) * L / (3 * U) ≤ Real.log (incD A M d : ℝ) * L :=
        div_le_self (mul_nonneg (Real.log_nonneg (by exact_mod_cast hD_pos))
          (by linarith only [hL1])) (by linarith only [hU1])
      exact h2.trans h1
    have hinv1 : 1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) ≤ 4 / L ^ (4 : ℝ) := by
      have hL1_lb : L ^ (4 : ℝ) ≤ (incL1 d : ℝ) := Nat.le_ceil _
      have hL1_rpos : (0 : ℝ) < (incL1 d : ℝ) := Nat.cast_pos.mpr hB.hL1_pos
      have hL4_pos : (0 : ℝ) < L ^ (4 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hL1]) _
      rw [div_le_div_iff₀ (by positivity) hL4_pos]; linarith only [hL1_lb]
    have hinv2 : 1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ)) ≤ 1 / L ^ (4 : ℝ) := by
      have hL2_lb : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (incL2 d : ℝ) := Nat.le_ceil _
      have hprod : (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ) := by
        calc (d : ℝ) ^ ((1 : ℝ) / 8)
            = (d : ℝ) ^ (-(1 : ℝ) / 8) * (d : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_add hdp]; norm_num
          _ ≤ (d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ) :=
              mul_le_mul_of_nonneg_left hL2_lb (by positivity)
      have hL4_le_d18 : L ^ (4 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
        have hge1 : (1 : ℝ) ≤ 68 * M + 4 * (A + 2) := by linarith only [hM, hA]
        have hL4nn : 0 ≤ L ^ (4 : ℝ) := Real.rpow_nonneg (by linarith only [hL1]) (4 : ℝ)
        exact le_trans (by simpa using mul_le_mul_of_nonneg_right hge1 hL4nn) hC_D'
      exact one_div_le_one_div_of_le (by positivity) (hL4_le_d18.trans hprod)
    have hsum_inv : 1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
        1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ)) ≤ 5 / L ^ (4 : ℝ) := by
      have hadd : 4 / L ^ (4 : ℝ) + 1 / L ^ (4 : ℝ) = 5 / L ^ (4 : ℝ) := by ring
      linarith only [hinv1, hinv2, hadd]
    have hL4_eq : L ^ (2 : ℝ) * L / L ^ (4 : ℝ) = 1 / L := by
      have hLne : L ≠ 0 := by linarith only [hL1]
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hLne]
    calc 4 * B' * M * incPblk A M d * L * (d : ℝ) *
          (1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
            1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ)))
        = 4 * B' * M * (incPblk A M d * (d : ℝ)) * L *
          (1 / ((1 / 4 : ℝ) * (incL1 d : ℝ)) +
            1 / ((d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ))) := by ring
      _ ≤ 4 * B' * M * ((A + 2 + Real.log (17 * M)) * L ^ (2 : ℝ)) * L * (5 / L ^ (4 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hpblk_d (by positivity : 0 ≤ 4 * B' * M)
          have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hL1] : 0 ≤ L)
          exact mul_le_mul h2 hsum_inv (by positivity) (by positivity)
      _ = 20 * B' * M * (A + 2 + Real.log (17 * M)) * (L ^ (2 : ℝ) * L / L ^ (4 : ℝ)) := by ring
      _ = 20 * B' * M * (A + 2 + Real.log (17 * M)) / L := by rw [hL4_eq]; ring
      _ ≤ 1 / 16 := by
          have hnn : 0 ≤ B' * M * (A + 2 + Real.log (17 * M)) := by positivity
          rw [div_le_iff₀ (by linarith only [hL1] : 0 < L)]
          linarith only [hcap_d1', hnn]
  have hblk_poly_bd : 2 * (d : ℝ) * ((incL2 d : ℝ) ^ 2) ≤ (incD A M d : ℝ) := by
    have hsq : (incL2 d : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (incL2 d : ℝ) ^ 2 ≤ (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB.hL2_ub 2
      have h2 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (d : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdp.le]; norm_num
      nlinarith only [h1, h2]
    have hd32_le : (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) ^ (A + 1) := by
      calc (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2)
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hdp _ _).symm
        _ ≤ (d : ℝ) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le hd1r (by linarith only [hA])
    calc 2 * (d : ℝ) * (incL2 d : ℝ) ^ 2
        ≤ 2 * (d : ℝ) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * ((d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ 8 * (d : ℝ) ^ (A + 1) := mul_le_mul_of_nonneg_left hd32_le (by norm_num)
      _ ≤ 16 * M * (d : ℝ) ^ (A + 1) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)
      _ ≤ (incD A M d : ℝ) := hB.hD_lb
  exact ⟨hlog48_bd, hlog4D_bd, hstrip1_bd, hstrip2_bd, hstrip3_pref_bd, hstrip3_bd,
    hcap_d_bd, hblk_poly_bd⟩

private structure SecParamPart2 (A M : ℝ) (d : ℕ) : Prop where
  hTheta_half :
    Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ) ≤ 1 / 2
  hbad_small :
    ((incDR M d * incD A M d : ℕ) : ℝ) * (incT' M d) ^ (incT_exp A) ≤
      (1 / 2) * (incT M d / 8) ^ (incT_exp A)
  hgamma_pow :
    ((incT_exp A : ℝ) *
      (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ))) ^ 32 *
      (incL1 d : ℝ) ≤ 1
  halpha_lb :
    (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) ≤
      (min (1 / 2) (incPint A M d *
        (((incT M d / 8) ^ (incT_exp A)) / (2 * ((incT_exp A).factorial : ℝ))) / 2)) ^ 32
  hu_d : 2 * incTheta d / incEps d + 1 / (d : ℝ) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) / 4
  hE_scale : 128 * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) ^ ((1 : ℝ) / 8)
  hlll_z : 13 * incPs A M d * Real.log (8 * (incD A M d : ℝ) ^ 2) ≤
    (1 / 4) * (d : ℝ) ^ (-(5 : ℝ) / 8)
  hlll_q_log :
    Real.log (104 * (incL2 d : ℝ) * (incDR M d : ℝ)) + 2 * Real.log (d : ℝ) ≤
      (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)
  hlll_dep_log :
    Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ (incT_exp A)) + Real.log (d : ℝ) ≤
      (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)
  hd_e1 : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 8)

private lemma eventually_sec_params_part2 (A B' M τ : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hB' : 1 ≤ B') (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ d : ℕ in Filter.atTop, SecParamPart2 A M d := by
  let t : ℕ := incT_exp A
  have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have ht_gt : 32 * (A + 3) < (t : ℝ) := by
    dsimp only [t, incT_exp]; push_cast; linarith [Nat.le_ceil (32 * (A + 3))]
  let c_alpha : ℝ := (1 / 4) * (1 / (64 * 8 ^ t * (t.factorial : ℝ)))
  have hc_alpha_pos : 0 < c_alpha := by
    have : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    dsimp only [c_alpha]; positivity
  have hbas := eventually_basic_inc_params A M τ d₀_prop hA hM hτ
  have hp1a := eventually_sec_params_part1A A B' M τ d₀_prop hA hB' hM hτ
  have hgamma_u : ∀ᶠ d : ℕ in Filter.atTop,
      (42000 * (t : ℝ)) * Real.log (Real.log (Real.log (d : ℝ))) ≤
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := by
    filter_upwards [eventually_u_rpow_le_ll (42000 * (t : ℝ)) 1 1 zero_le_one zero_lt_one,
      eventually_ll_rpow_le_log 1 1 (1 / 8) zero_le_one (by norm_num)] with d h1 h2
    simp only [Real.rpow_one, one_mul] at h1 h2; exact h1.trans h2
  have halpha_ll :=
    eventually_ll_rpow_le_log c_alpha⁻¹ (512 * (t + 1) : ℕ) (1 / 256)
      (Nat.cast_nonneg _) (by norm_num)
  have hbad_d : ∀ᶠ d : ℕ in Filter.atTop,
      2 * 33 * 17 * M ^ 2 * (8 : ℝ) ^ t ≤ (d : ℝ) ^ ((t : ℝ) / 16 - (A + 3)) := by
    have hbad_exp : 0 < (t : ℝ) / 16 - (A + 3) := by linarith
    filter_upwards [eventually_log_rpow_le_nat (2 * 33 * 17 * M ^ 2 * (8 : ℝ) ^ t) 0
      ((t : ℝ) / 16 - (A + 3)) le_rfl hbad_exp] with d h
    simpa [Real.rpow_zero] using h
  have hu_u : ∀ᶠ d : ℕ in Filter.atTop,
      (2000 : ℝ) * Real.log (Real.log (Real.log (d : ℝ))) ≤
        (Real.log (d : ℝ)) ^ ((5 : ℝ) / 8) := by
    filter_upwards [eventually_u_rpow_le_ll 2000 1 1 zero_le_one zero_lt_one,
      eventually_ll_rpow_le_log 1 1 (5 / 8) zero_le_one (by norm_num)] with d h1 h2
    simp only [Real.rpow_one, one_mul] at h1 h2; exact h1.trans h2
  have hE_sc := eventually_log_rpow_le_nat 128 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  have hlll_bd :=
    eventually_log_rpow_le_nat (4 * max 1 (incClll A M)) 3 (3 / 8) (by norm_num) (by norm_num)
  filter_upwards [hbas, hp1a, hgamma_u, halpha_ll, hbad_d, hu_u, hE_sc, hlll_bd]
    with d hB h1A hgamma_u' halpha_ll' hbad_d' hu_u' hE_sc' hlll_bd'
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set U : ℝ := Real.log LL
  have hdp : (0 : ℝ) < (d : ℝ) := by have := hB.hd16; positivity
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hB.hd16; omega : 1 ≤ d)
  have hL1 : 1 ≤ L := hB.hL1
  have hLL1 : 1 ≤ LL := hB.hLL1
  have hU1 : 1 ≤ U := hB.hU1
  have hD_pos : 1 ≤ incD A M d := by have := hB.hD_ge12; omega
  have hD_rpos : (0 : ℝ) < (incD A M d : ℝ) := Nat.cast_pos.mpr hD_pos
  have hDR_rpos : (0 : ℝ) < (incDR M d : ℝ) := Nat.cast_pos.mpr hB.hDR_pos
  have hL18_ge : 40000 * (t : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by
    have : 40000 * (t : ℝ) * 1 ≤ 42000 * (t : ℝ) * U := by
      have htU : (t : ℝ) * 1 ≤ (t : ℝ) * U := mul_le_mul_of_nonneg_left hU1 (Nat.cast_nonneg _)
      linarith only [htU, Nat.cast_nonneg (α := ℝ) t, hU1]
    linarith only [this, hgamma_u']
  have hexp_U : Real.exp (-512 * U) = (LL ^ (512 : ℝ))⁻¹ := by
    rw [show (-512 * U) = -(512 * U) by ring, Real.exp_neg]
    congr 1; dsimp only [U]
    rw [mul_comm, ← Real.rpow_def_of_pos (by linarith only [hLL1] : 0 < LL)]
  have hlog2DRT : Real.log (2 * (incDR M d : ℝ) / incT M d) = Real.log 2 + 512 * U := by
    dsimp only [incT]
    have h1 : 2 * (incDR M d : ℝ) / ((incDR M d : ℝ) * Real.exp (-512 * U)) =
        2 * Real.exp (512 * U) := by
      field_simp [hDR_rpos.ne', (Real.exp_pos _).ne']
      rw [← Real.exp_add]; simp
    rw [h1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog2DRT_le : Real.log (2 * (incDR M d : ℝ) / incT M d) ≤ 513 * U := by
    rw [hlog2DRT]; linarith only [Real.log_two_lt_d9, hU1]
  have hTheta_half :
      Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hSm1_pos : (0 : ℝ) < ((incS d - 1 : ℕ) : ℝ) := by
      have := h1A.hS_ge2; exact Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hSm1_pos]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    have h513 : 513 * U ≤ L ^ ((1 : ℝ) / 8) := by
      have h1 : 513 * U ≤ 42000 * (t : ℝ) * U := by nlinarith only [ht1, hU1]
      linarith only [h1, hgamma_u']
    have hL18_le : L ^ ((1 : ℝ) / 8) ≤ L ^ ((1 : ℝ) / 4) / 40000 := by
      have hsq : L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 8) * L ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_add (by linarith only [hL1])]; norm_num
      have h40k : (40000 : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by nlinarith only [hL18_ge, ht1]
      have hL18_nn : 0 ≤ L ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith only [hL1]) _
      nlinarith only [hsq, h40k, hL18_nn]
    linarith only [hlog2DRT_le, h513, hL18_le, h1A.hSm1_lb]
  have hbad_small :
      ((incDR M d * incD A M d : ℕ) : ℝ) * (incT' M d) ^ t ≤
        (1 / 2) * (incT M d / 8) ^ t := by
    have hT'_pow : (incT' M d) ^ t = (incT M d) ^ t * (d : ℝ) ^ (-((t : ℝ) / 16)) := by
      dsimp only [incT']
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 : ℝ) / 16)) t, ← Real.rpow_mul hdp.le]
      congr 2; ring
    have hDRD : ((incDR M d * incD A M d : ℕ) : ℝ) ≤ 33 * 17 * M ^ 2 * (d : ℝ) ^ (A + 3) := by
      push_cast
      have h1 : (incDR M d : ℝ) * (incD A M d : ℝ) ≤
          (33 * M * (d : ℝ) ^ 2) * (17 * M * (d : ℝ) ^ (A + 1)) :=
        mul_le_mul hB.hDR_ub hB.hD_ub (by positivity) (by positivity)
      have h2 : (d : ℝ) ^ 2 * (d : ℝ) ^ (A + 1) = (d : ℝ) ^ (A + 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hdp]; congr 1; norm_num; ring
      have h3 : (33 * M * (d : ℝ) ^ 2) * (17 * M * (d : ℝ) ^ (A + 1)) =
          33 * 17 * M ^ 2 * ((d : ℝ) ^ 2 * (d : ℝ) ^ (A + 1)) := by ring
      rw [h3, h2] at h1; exact h1
    have hcoeff : 2 * 33 * 17 * M ^ 2 * (8 : ℝ) ^ t * (d : ℝ) ^ (A + 3) ≤
        (d : ℝ) ^ ((t : ℝ) / 16) := by
      calc 2 * 33 * 17 * M ^ 2 * (8 : ℝ) ^ t * (d : ℝ) ^ (A + 3)
          ≤ (d : ℝ) ^ ((t : ℝ) / 16 - (A + 3)) * (d : ℝ) ^ (A + 3) :=
            mul_le_mul_of_nonneg_right hbad_d' (by positivity)
        _ = (d : ℝ) ^ ((t : ℝ) / 16) := by rw [← Real.rpow_add hdp]; ring_nf
    have hprod : ((incDR M d * incD A M d : ℕ) : ℝ) * (d : ℝ) ^ (-((t : ℝ) / 16)) ≤
        (1 / 2) * ((8 : ℝ) ^ t)⁻¹ := by
      rw [Real.rpow_neg hdp.le]
      have hdt_pos : 0 < (d : ℝ) ^ ((t : ℝ) / 16) := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hdt_pos]
      have h1 : ((incDR M d * incD A M d : ℕ) : ℝ) * (2 * (8 : ℝ) ^ t) ≤
          (d : ℝ) ^ ((t : ℝ) / 16) := by
        calc ((incDR M d * incD A M d : ℕ) : ℝ) * (2 * (8 : ℝ) ^ t)
            ≤ (33 * 17 * M ^ 2 * (d : ℝ) ^ (A + 3)) * (2 * (8 : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_right hDRD (by positivity)
          _ = 2 * 33 * 17 * M ^ 2 * (8 : ℝ) ^ t * (d : ℝ) ^ (A + 3) := by ring
          _ ≤ (d : ℝ) ^ ((t : ℝ) / 16) := hcoeff
      have h2 : (1 / 2) * ((8 : ℝ) ^ t)⁻¹ * (d : ℝ) ^ ((t : ℝ) / 16) =
          (d : ℝ) ^ ((t : ℝ) / 16) / (2 * (8 : ℝ) ^ t) := by ring
      rw [h2, le_div_iff₀ (by positivity)]; exact h1
    rw [hT'_pow, div_pow]
    calc ((incDR M d * incD A M d : ℕ) : ℝ) * ((incT M d) ^ t * (d : ℝ) ^ (-((t : ℝ) / 16)))
        = (((incDR M d * incD A M d : ℕ) : ℝ) * (d : ℝ) ^ (-((t : ℝ) / 16))) *
            (incT M d) ^ t := by ring
      _ ≤ ((1 / 2) * ((8 : ℝ) ^ t)⁻¹) * (incT M d) ^ t :=
          mul_le_mul_of_nonneg_right hprod (pow_nonneg h1A.hT_pos.le t)
      _ = (1 / 2) * ((incT M d) ^ t / (8 : ℝ) ^ t) := by ring
  have hgamma_pow :
      ((t : ℝ) * (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ))) ^ 32 *
        (incL1 d : ℝ) ≤ 1 := by
    have hSm1_pos : (0 : ℝ) < ((incS d - 1 : ℕ) : ℝ) := by
      have := h1A.hS_ge2; exact Nat.cast_pos.mpr (by omega)
    have hrat : (t : ℝ) * (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ)) ≤
        (1 / 2) * L ^ (-(1 : ℝ) / 8) := by
      have h1 : (t : ℝ) * Real.log (2 * (incDR M d : ℝ) / incT M d) ≤ 513 * (t : ℝ) * U := by
        have hm := mul_le_mul_of_nonneg_left hlog2DRT_le (Nat.cast_nonneg (α := ℝ) t)
        linarith only [hm]
      rw [← mul_div_assoc (t : ℝ), div_le_iff₀ hSm1_pos]
      have h2 : 513 * (t : ℝ) * U ≤ (1 / 80) * L ^ ((1 : ℝ) / 8) := by
        have hnn : 0 ≤ (t : ℝ) * U := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hU1])
        linarith only [hgamma_u', hnn]
      have h3 : (1 / 2) * L ^ (-(1 : ℝ) / 8) * (L ^ ((1 : ℝ) / 4) / 40) =
          (1 / 80) * L ^ ((1 : ℝ) / 8) := by
        have : L ^ (-(1 : ℝ) / 8) * L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add (by linarith only [hL1])]; norm_num
        linarith only [this]
      have h4 : (1 / 2) * L ^ (-(1 : ℝ) / 8) * (L ^ ((1 : ℝ) / 4) / 40) ≤
          (1 / 2) * L ^ (-(1 : ℝ) / 8) * ((incS d - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1A.hSm1_lb (by positivity)
      linarith only [h1, h2, h3, h4]
    have hpow32 : ((t : ℝ) *
        (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ))) ^ 32 ≤
        ((1 / 2) * L ^ (-(1 : ℝ) / 8)) ^ 32 := by
      refine pow_le_pow_left₀ ?_ hrat 32
      have : 0 ≤ Real.log (2 * (incDR M d : ℝ) / incT M d) := by rw [hlog2DRT]; positivity
      positivity
    have hpow_eq : ((1 / 2 : ℝ) * L ^ (-(1 : ℝ) / 8)) ^ 32 = (1 / 2) ^ 32 * (L ^ (4 : ℝ))⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (-(1 : ℝ) / 8)) 32,
        ← Real.rpow_mul (by linarith only [hL1])]
      norm_num
    calc ((t : ℝ) * (Real.log (2 * (incDR M d : ℝ) / incT M d) / ((incS d - 1 : ℕ) : ℝ))) ^ 32 *
          (incL1 d : ℝ)
        ≤ ((1 / 2) ^ 32 * (L ^ (4 : ℝ))⁻¹) * (2 * L ^ (4 : ℝ)) := by
          rw [← hpow_eq]
          exact mul_le_mul hpow32 hB.hL1_ub (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 2) ^ 31 := by
          have hL4ne : L ^ (4 : ℝ) ≠ 0 :=
            (Real.rpow_pos_of_pos (by linarith only [hL1] : 0 < L) _).ne'
          field_simp [hL4ne]
      _ ≤ 1 := by norm_num
  have halpha_lb :
      L ^ (-(1 : ℝ) / 8) ≤
        (min (1 / 2) (incPint A M d *
          (((incT M d / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)) ^ 32 := by
    have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hterm_ge : c_alpha * (LL ^ ((512 * (t + 1) : ℕ) : ℝ))⁻¹ ≤
        incPint A M d * (((incT M d / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2 := by
      dsimp only [incPint, incT, c_alpha]; rw [hexp_U]
      have hpow_t : ((incDR M d : ℝ) * (LL ^ (512 : ℝ))⁻¹ / 8) ^ t =
          (incDR M d : ℝ) ^ t * ((LL ^ (512 : ℝ))⁻¹) ^ t / (8 : ℝ) ^ t := by
        rw [div_pow, mul_pow]
      rw [hpow_t]
      have hLL_pow : (LL ^ (512 : ℝ))⁻¹ * ((LL ^ (512 : ℝ))⁻¹) ^ t =
          (LL ^ ((512 * (t + 1) : ℕ) : ℝ))⁻¹ := by
        rw [inv_pow, ← mul_inv, ← pow_succ']
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hLL1])]
        congr 1; push_cast; ring
      have hratio : (1 : ℝ) ≤ (incDR M d : ℝ) / (32 * M * (d : ℝ) ^ 2) :=
        (one_le_div (by positivity)).mpr hB.hDR_lb
      have hMne : M ≠ 0 := by linarith only [hM]
      have hsimp :
          (1 / 64) * ((incDR M d : ℝ) * (LL ^ (512 : ℝ))⁻¹) /
              (32 * M * (d : ℝ) ^ 2 * (incDR M d : ℝ) ^ t) *
            ((incDR M d : ℝ) ^ t * ((LL ^ (512 : ℝ))⁻¹) ^ t / (8 : ℝ) ^ t /
              (2 * (t.factorial : ℝ))) / 2 =
          ((incDR M d : ℝ) / (32 * M * (d : ℝ) ^ 2)) *
            ((1 / 4) * (1 / (64 * (8 : ℝ) ^ t * (t.factorial : ℝ))) *
              ((LL ^ (512 : ℝ))⁻¹ * ((LL ^ (512 : ℝ))⁻¹) ^ t)) := by
        field_simp [hDR_rpos.ne', hdp.ne', hMne, hfact_pos.ne']; ring
      rw [hsimp, hLL_pow]
      have hnn : 0 ≤ (1 / 4 : ℝ) * (1 / (64 * (8 : ℝ) ^ t * (t.factorial : ℝ))) *
          (LL ^ ((512 * (t + 1) : ℕ) : ℝ))⁻¹ := by positivity
      simpa using mul_le_mul_of_nonneg_right hratio hnn
    have hL256 : L ^ (-(1 : ℝ) / 256) ≤ c_alpha * (LL ^ ((512 * (t + 1) : ℕ) : ℝ))⁻¹ := by
      rw [show (-(1 : ℝ) / 256) = -((1 : ℝ) / 256) by ring, Real.rpow_neg (by linarith only [hL1]),
        ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hL1]) _)
          (Real.rpow_pos_of_pos (by linarith only [hLL1]) _), one_mul]
      have hmul := mul_le_mul_of_nonneg_left halpha_ll' hc_alpha_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hc_alpha_pos.ne', one_mul] at hmul
      linarith only [hmul]
    have hL256_half : L ^ (-(1 : ℝ) / 256) ≤ 1 / 2 := by
      have h2_256 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 256) := by
        have h2 : (2 : ℝ) ≤ c_alpha⁻¹ := by
          dsimp only [c_alpha]
          have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ t := one_le_pow₀ (by norm_num)
          have hf1 : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
          rw [mul_inv, one_div, inv_inv, one_div, inv_inv]
          have h8f : (1 : ℝ) ≤ (8 : ℝ) ^ t * (t.factorial : ℝ) := by nlinarith only [h1, hf1]
          linarith only [h8f]
        have h3 : (1 : ℝ) ≤ LL ^ ((512 * (t + 1) : ℕ) : ℝ) :=
          Real.one_le_rpow hLL1 (Nat.cast_nonneg _)
        have hprod := mul_le_mul h2 h3 (by norm_num) (by positivity)
        linarith only [hprod, halpha_ll']
      rw [show (-(1 : ℝ) / 256) = -((1 : ℝ) / 256) by ring, Real.rpow_neg (by linarith only [hL1])]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2_256
      simpa [one_div] using this
    have hmin_ge : L ^ (-(1 : ℝ) / 256) ≤
        min (1 / 2) (incPint A M d * (((incT M d / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2) :=
      le_min hL256_half (hL256.trans hterm_ge)
    calc L ^ (-(1 : ℝ) / 8) = (L ^ (-(1 : ℝ) / 256)) ^ 32 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hL1])]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hmin_ge 32
  have hu_d : 2 * incTheta d / incEps d + 1 / (d : ℝ) ≤ L ^ (-(1 : ℝ) / 8) / 4 := by
    have h1 : 2 * incTheta d / incEps d ≤ L ^ (-(1 : ℝ) / 8) / 8 := by
      have heq : 2 * incTheta d / incEps d = 192 * U / L ^ ((3 : ℝ) / 4) := by
        dsimp only [incTheta]
        rw [div_eq_mul_inv (2 * (96 * U / L)), h1A.hEps_inv]
        have hL34 : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by
          rw [← Real.rpow_add (by linarith only [hL1])]; norm_num
        field_simp [(by linarith only [hL1] : L ≠ 0),
          (Real.rpow_pos_of_pos (by linarith only [hL1] : 0 < L) _).ne']
        nlinarith only [hL34]
      rw [heq, show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg (by linarith only [hL1]),
        div_eq_mul_inv (L ^ ((1 : ℝ) / 8))⁻¹, ← mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos (by linarith only [hL1]) _)]
      have hmul : (L ^ ((1 : ℝ) / 8) * 8)⁻¹ * L ^ ((3 : ℝ) / 4) = L ^ ((5 : ℝ) / 8) / 8 := by
        rw [mul_inv, mul_comm (L ^ ((1 : ℝ) / 8))⁻¹, mul_assoc,
          ← Real.rpow_neg (by linarith only [hL1]), ← Real.rpow_add (by linarith only [hL1])]
        norm_num; ring
      rw [hmul]; linarith only [hu_u', hU1]
    have h2 : 1 / (d : ℝ) ≤ L ^ (-(1 : ℝ) / 8) / 8 := by
      rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg (by linarith only [hL1]),
        div_eq_mul_inv (L ^ ((1 : ℝ) / 8))⁻¹, ← mul_inv, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h8 : L ^ ((1 : ℝ) / 8) * 8 ≤ 128 * L ^ ((1 : ℝ) / 8) := by
        linarith only [Real.rpow_nonneg (by linarith only [hL1] : 0 ≤ L) ((1 : ℝ) / 8)]
      have hd18 : (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd1r (show (1 : ℝ) / 8 ≤ 1 by norm_num)
      linarith only [h8, hE_sc', hd18]
    linarith only [h1, h2]
  have hlll_z : 13 * incPs A M d * Real.log (8 * (incD A M d : ℝ) ^ 2) ≤
      (1 / 4) * (d : ℝ) ^ (-(5 : ℝ) / 8) := by
    have hlog18_nn : 0 ≤ Real.log (18 * M) := Real.log_nonneg (by linarith)
    have hlog8 : Real.log 8 ≤ 3 := by
      have h1 : (8 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
      have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      calc Real.log 8 ≤ Real.log ((Real.exp 1) ^ 3) := Real.log_le_log (by norm_num) (h1.trans h2)
        _ = 3 := by rw [Real.log_pow, Real.log_exp]; norm_num
    have hlog17_le18 : Real.log (17 * M) ≤ Real.log (18 * M) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog8D2' : Real.log (8 * (incD A M d : ℝ) ^ 2) ≤
        3 * (A + 2 + Real.log (18 * M)) * L := by
      rw [Real.log_mul (by norm_num) (pow_pos hD_rpos 2).ne', Real.log_pow]
      push_cast; nlinarith only [hB.hlogD_ub, hlog8, hlog17_le18, hL1, hA, hlog18_nn]
    have hL52 : L ^ ((3 : ℝ) / 2) * L ≤ L ^ (3 : ℝ) := by
      calc L ^ ((3 : ℝ) / 2) * L
          = L ^ ((3 : ℝ) / 2) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ ((3 : ℝ) / 2 + 1) := (Real.rpow_add (by linarith only [hL1]) _ _).symm
        _ ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hC_sq : 13 * 1024 * 3 * (A + 2 + Real.log (18 * M)) ^ 2 ≤ max 1 (incClll A M) := by
      refine le_trans ?_ (le_max_right 1 (incClll A M))
      dsimp only [incClll]
      have h1 : 0 ≤ Real.log (33 * M) := Real.log_nonneg (by linarith only [hM])
      have h2 : 0 ≤ Real.log (208 * 33 * M) := Real.log_nonneg (by linarith only [hM])
      have h3 : 0 ≤ Real.log (128 : ℝ) := Real.log_nonneg (by norm_num)
      have h4 : 0 ≤ (t : ℝ) * Real.log (33 * M) := mul_nonneg (Nat.cast_nonneg _) h1
      linarith only [h2, h3, h4, sq_nonneg (A + 2 + Real.log (18 * M)),
        Nat.cast_nonneg (α := ℝ) t]
    have hnum : 13 * (1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)) *
        (3 * (A + 2 + Real.log (18 * M)) * L) ≤ (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8) := by
      calc 13 * (1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)) *
            (3 * (A + 2 + Real.log (18 * M)) * L)
          = (13 * 1024 * 3 * (A + 2 + Real.log (18 * M)) ^ 2) *
              (L ^ ((3 : ℝ) / 2) * L) := by ring
        _ ≤ max 1 (incClll A M) * L ^ (3 : ℝ) :=
            mul_le_mul hC_sq hL52 (by positivity) (by positivity)
        _ ≤ (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8) := by linarith only [hlll_bd']
    have hprod : 13 * incPs A M d * Real.log (8 * (incD A M d : ℝ) ^ 2) ≤
        ((1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)) / (d : ℝ) := by
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_left h1A.hPs_ub (by norm_num : (0 : ℝ) ≤ 13))
        hlog8D2'
        (Real.log_nonneg (by
          have hD1 : (1 : ℝ) ≤ (incD A M d : ℝ) := by exact_mod_cast hD_pos
          nlinarith only [hD1]))
        (by positivity)
      calc 13 * incPs A M d * Real.log (8 * (incD A M d : ℝ) ^ 2)
          ≤ (13 * (1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)) *
              (3 * (A + 2 + Real.log (18 * M)) * L)) / (d : ℝ) := by
            have heq : 13 * (1024 * (A + 2 + Real.log (18 * M)) *
                L ^ ((3 : ℝ) / 2) / (d : ℝ)) * (3 * (A + 2 + Real.log (18 * M)) * L) =
                (13 * (1024 * (A + 2 + Real.log (18 * M)) * L ^ ((3 : ℝ) / 2)) *
                  (3 * (A + 2 + Real.log (18 * M)) * L)) / (d : ℝ) := by ring
            linarith only [h1, heq]
        _ ≤ ((1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)) / (d : ℝ) :=
            div_le_div_of_nonneg_right hnum hdp.le
    have hpow_d : ((1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)) / (d : ℝ) =
        (1 / 4) * (d : ℝ) ^ (-(5 : ℝ) / 8) := by
      rw [mul_div_assoc]; congr 1
      calc (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ)
          = (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((3 : ℝ) / 8 - 1) := (Real.rpow_sub hdp _ _).symm
        _ = (d : ℝ) ^ (-(5 : ℝ) / 8) := by norm_num
    rwa [hpow_d] at hprod
  have hlll_q_log :
      Real.log (104 * (incL2 d : ℝ) * (incDR M d : ℝ)) + 2 * L ≤
        (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8) := by
    have hL2_rpos : (0 : ℝ) < (incL2 d : ℝ) := Nat.cast_pos.mpr hB.hL2_pos
    have hprod : 104 * (incL2 d : ℝ) * (incDR M d : ℝ) ≤
        (208 * 33 * M) * (d : ℝ) ^ (3 : ℝ) := by
      have h1 : (incL2 d : ℝ) ≤ 2 * (d : ℝ) := by
        have hd14 : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hd1r (show (1 : ℝ) / 4 ≤ 1 by norm_num)
        linarith only [hB.hL2_ub, hd14]
      have h2 : (d : ℝ) * (d : ℝ) ^ 2 = (d : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have h3 : 104 * (incL2 d : ℝ) * (incDR M d : ℝ) ≤
          104 * (2 * (d : ℝ)) * (33 * M * (d : ℝ) ^ 2) :=
        mul_le_mul (by linarith only [h1]) hB.hDR_ub (Nat.cast_nonneg _) (by positivity)
      have heq : 104 * (2 * (d : ℝ)) * (33 * M * (d : ℝ) ^ 2) =
          (208 * 33 * M) * ((d : ℝ) * (d : ℝ) ^ 2) := by ring
      rw [heq, h2] at h3; exact h3
    have hlog : Real.log (104 * (incL2 d : ℝ) * (incDR M d : ℝ)) ≤
        Real.log (208 * 33 * M) + 3 * L := by
      calc Real.log (104 * (incL2 d : ℝ) * (incDR M d : ℝ))
          ≤ Real.log ((208 * 33 * M) * (d : ℝ) ^ (3 : ℝ)) :=
            Real.log_le_log (by positivity) hprod
        _ = Real.log (208 * 33 * M) + 3 * L := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hdp]
    have hC1 : Real.log (208 * 33 * M) + 5 ≤ max 1 (incClll A M) := by
      refine le_trans ?_ (le_max_right 1 (incClll A M))
      dsimp only [incClll]
      have h1 : 0 ≤ Real.log (33 * M) := Real.log_nonneg (by linarith only [hM])
      have h2 : 0 ≤ Real.log (128 : ℝ) := Real.log_nonneg (by norm_num)
      have h3 : 0 ≤ (t : ℝ) * Real.log (33 * M) := mul_nonneg (Nat.cast_nonneg _) h1
      linarith only [h2, h3, Nat.cast_nonneg (α := ℝ) t,
        sq_nonneg (A + 2 + Real.log (18 * M))]
    have hL_le : L ≤ L ^ (3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 3 by norm_num)
    have hbd : Real.log (208 * 33 * M) + 5 * L ≤ max 1 (incClll A M) * L ^ (3 : ℝ) := by
      have h208_nn : 0 ≤ Real.log (208 * 33 * M) := Real.log_nonneg (by linarith only [hM])
      nlinarith only [hC1, hL_le, hL1, h208_nn]
    linarith only [hlog, hbd, hlll_bd']
  have hlll_dep_log :
      Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ t) + L ≤
        (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8) := by
    have hL1_rpos : (0 : ℝ) < (incL1 d : ℝ) := Nat.cast_pos.mpr hB.hL1_pos
    have hL1_d : (incL1 d : ℝ) ≤ 2 * (d : ℝ) := by
      have h12 : (incL1 d : ℝ) ≤ (incL2 d : ℝ) := by exact_mod_cast hB.hL1_le_L2
      have hd14 : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd1r (show (1 : ℝ) / 4 ≤ 1 by norm_num)
      linarith only [h12, hB.hL2_ub, hd14]
    have hprod : 2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ t ≤
        128 * (d : ℝ) * (33 * M * (d : ℝ) ^ 2) ^ t := by
      have h1 : (incDR M d : ℝ) ^ t ≤ (33 * M * (d : ℝ) ^ 2) ^ t :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB.hDR_ub t
      exact mul_le_mul (show 2 * 32 * (incL1 d : ℝ) ≤ 128 * (d : ℝ) by linarith only [hL1_d])
        h1 (by positivity) (by positivity)
    have hlog : Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ t) ≤
        Real.log 128 + L + (t : ℝ) * (Real.log (33 * M) + 2 * L) := by
      calc Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ t)
          ≤ Real.log (128 * (d : ℝ) * (33 * M * (d : ℝ) ^ 2) ^ t) :=
            Real.log_le_log (by positivity) hprod
        _ = Real.log 128 + L + (t : ℝ) * (Real.log (33 * M) + 2 * L) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) hdp.ne', Real.log_pow,
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    have hC2 : Real.log 128 + (t : ℝ) * Real.log (33 * M) + 2 * (t : ℝ) + 2 ≤
        max 1 (incClll A M) := by
      refine le_trans ?_ (le_max_right 1 (incClll A M))
      dsimp only [incClll]
      have h208 : 0 ≤ Real.log (208 * 33 * M) := Real.log_nonneg (by linarith only [hM])
      linarith only [h208, Nat.cast_nonneg (α := ℝ) t,
        sq_nonneg (A + 2 + Real.log (18 * M))]
    have hL_le : L ≤ L ^ (3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 3 by norm_num)
    have hbd : Real.log 128 + (t : ℝ) * Real.log (33 * M) + (2 * (t : ℝ) + 2) * L ≤
        max 1 (incClll A M) * L ^ (3 : ℝ) := by
      have h1 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ (t : ℝ) * Real.log (33 * M) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hM]))
      nlinarith only [hC2, hL_le, hL1, h1, h2]
    calc Real.log (2 * 32 * (incL1 d : ℝ) * (incDR M d : ℝ) ^ t) + L
        ≤ (Real.log 128 + L + (t : ℝ) * (Real.log (33 * M) + 2 * L)) + L := by
          linarith only [hlog]
      _ = Real.log 128 + (t : ℝ) * Real.log (33 * M) + (2 * (t : ℝ) + 2) * L := by ring
      _ ≤ max 1 (incClll A M) * L ^ (3 : ℝ) := hbd
      _ ≤ (1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8) := by linarith only [hlll_bd']
  have hd_e1 : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hd1r (by norm_num)
  exact ⟨hTheta_half, hbad_small, hgamma_pow, halpha_lb, hu_d, hE_sc',
    hlll_z, hlll_q_log, hlll_dep_log, hd_e1⟩

private lemma eventually_sec_params (A B' M τ K : ℝ) (d₀_prop : ℕ)
    (hA : 1 ≤ A) (hB' : 1 ≤ B') (hM : 1 ≤ M) (hτ : 0 < τ) (_hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in Filter.atTop, IncParamBounds A B' M τ K d₀_prop d := by
  filter_upwards [eventually_basic_inc_params A M τ d₀_prop hA hM hτ,
    eventually_sec_params_part1A A B' M τ d₀_prop hA hB' hM hτ,
    eventually_sec_params_part1B A B' M τ K d₀_prop hA hB' hM hτ,
    eventually_sec_params_part2 A B' M τ d₀_prop hA hB' hM hτ] with d hB h1A h1B h2
  have hD_pos : 1 ≤ incD A M d := by have := hB.hD_ge12; omega
  exact ⟨hB.hd16, hB.hd_prop, hB.hexp1, hB.hL1, hB.hLL1, hB.hU1, hB.hLtau, hB.hceil6,
    hD_pos, hB.hDR_pos, hB.hD_lb, hB.hD_ub, hB.hdA_le_D, hB.hDR_lb, hB.hDR_ub, hB.hL1_pos,
    hB.hL1_le_d4, hB.h2L1_le, hB.hL1_le_L2, hB.hL2_pos, hB.h2L2_le, hB.hL1_ub, hB.hL2_ub,
    h1A.hTheta_pos, h1A.hTheta_le, h1A.hTheta_d, h1A.hEps_pos, h1A.hEps_le, h1A.hRho1_lt,
    h1A.hS_ge2, h1A.h5EpsS, h1A.hT_pos, h1A.hT_le, h1A.hT_t, h1A.hT'0, h1A.hT'T, h1A.hT'q,
    h1A.hT'rho, h1A.hPblk_pos, h1A.hPblk_le1, h1A.hPs_pos, h1A.hPs_le1, h1A.hPint_pos,
    h1A.hPint_le1, h1B.hlog48_bd, h1B.hlog4D_bd, h1B.hstrip1_bd, h1B.hstrip2_bd,
    h1B.hstrip3_pref_bd, h1B.hstrip3_bd, h1B.hcap_d_bd, h1B.hblk_poly_bd, hB.hD_ge12,
    h1A.hfail_prob, h1A.hsurv_ps, h1A.hsurv_th, hB.hd32, h2.hTheta_half, h2.hbad_small,
    h2.hgamma_pow, h2.halpha_lb, h2.hu_d, h2.hE_scale, h2.hlll_z, h2.hlll_q_log,
    h2.hlll_dep_log, h2.hd_e1⟩

open scoped Classical in
/-- Five-bucket edge-budget contradiction: no copy of `G` can live inside the blue graph
`R_blue`, because every edge of a copy falls into one of five buckets totaling at most
`3 * e(G) / 8 < e(G)`. -/
private lemma blue_copy_budget_contradiction {n N d D D_R ℓ₁ ℓ₂ q t h : ℕ}
    {A B' M T : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n))
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    (hmaxDeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A)
    (hsparse : ∀ U : Finset (Fin n), U.card ≤ d →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B' * Real.log (d : ℝ) * (U.card : ℝ))
    (heG_pos : 0 < G.edgeSet.ncard)
    (H H' J₀ R_blue : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel H'.Adj] [DecidableRel J₀.Adj] [DecidableRel R_blue.Adj]
    (hH'H : H' ≤ H)
    (hm_le : (H.edgeSet.ncard : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ))
    (V_big High Low : Finset (Fin N))
    (hVbig : ∀ x ∈ V_big, D < H.degree x)
    (hHigh : ∀ x ∈ High, D_R < H'.degree x)
    (hD_pos : 0 < D) (hDR_pos : 0 < D_R)
    (hD_lb : 16 * M * (d : ℝ) ^ (A + 1) ≤ (D : ℝ))
    (hDR_lb : 32 * M * (d : ℝ) ^ 2 ≤ (D_R : ℝ))
    (hB'_nn : 0 ≤ B') (hL_nn : 0 ≤ Real.log (d : ℝ)) (hd_pos : 0 < d)
    (h2L1 : 2 * ℓ₁ ≤ d) (h2L2 : 2 * ℓ₂ ≤ d)
    (E₃ : Finset (Sym2 (Fin N))) (hE₃_card : (E₃.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 16)
    (blocks₁ blocks₂ : List (RectBlock N))
    (hblk1 : ∀ b ∈ blocks₁, b.A.card = ℓ₁ ∧ b.B.card = ℓ₁ ∧
      ∀ e ∈ b.edges, ∃ a ∈ b.A, ∃ c ∈ b.B, e = s(a, c))
    (hblk2 : ∀ b ∈ blocks₂, b.A.card = ℓ₂ ∧ b.B.card = ℓ₂ ∧
      ∀ e ∈ b.edges, ∃ a ∈ b.A, ∃ c ∈ b.B, e = s(a, c))
    (ω₁ : Fin blocks₁.length ⊕ Fin blocks₂.length → Bool)
    (hω₁_cap :
      let capOf : Fin blocks₁.length ⊕ Fin blocks₂.length → ℝ := fun i =>
        match i with
        | Sum.inl _ => 2 * B' * Real.log (d : ℝ) * (ℓ₁ : ℝ)
        | Sum.inr _ => 2 * B' * Real.log (d : ℝ) * (ℓ₂ : ℝ)
      (∑ i : Fin blocks₁.length ⊕ Fin blocks₂.length, if ω₁ i = true then capOf i else 0) ≤
        (G.edgeSet.ncard : ℝ) / 16)
    (ω₂ : Fin h × { S // S ∈ starVarSet J₀ High Low T q t } → Bool)
    (hω₂_cap :
      (∑ p : Fin h × { S // S ∈ starVarSet J₀ High Low T q t },
        if ω₂ p = true then (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ) else 0) ≤
        (G.edgeSet.ncard : ℝ) / 16)
    (hRblue_cover : ∀ x y : Fin N, R_blue.Adj x y →
      x ∈ V_big ∨ y ∈ V_big ∨
      (x ∈ High ∧ y ∈ High) ∨
      s(x, y) ∈ E₃ ∨
      (∃ i : Fin blocks₁.length ⊕ Fin blocks₂.length, ω₁ i = true ∧
        s(x, y) ∈ (match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]).edges) ∨
      (x ∈ High ∧ ∃ p : Fin h × { S // S ∈ starVarSet J₀ High Low T q t },
        ω₂ p = true ∧ y ∈ starTarget J₀ High Low T p.2.1) ∨
      (y ∈ High ∧ ∃ p : Fin h × { S // S ∈ starVarSet J₀ High Low T q t },
        ω₂ p = true ∧ x ∈ starTarget J₀ High Low T p.2.1)) :
    ¬G.IsContained R_blue := by
  rintro ⟨ψ⟩
  let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
  let blkOf : ι → RectBlock N := fun i =>
    match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
  let capOf : ι → ℝ := fun i =>
    match i with
    | Sum.inl _ => 2 * B' * Real.log (d : ℝ) * (ℓ₁ : ℝ)
    | Sum.inr _ => 2 * B' * Real.log (d : ℝ) * (ℓ₂ : ℝ)
  let Var := { S // S ∈ starVarSet J₀ High Low T q t }
  let e_G := G.edgeSet.ncard
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hsumH : (∑ x : Fin N, (H.degree x : ℝ)) ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := by
    have h2e : 2 * H.edgeSet.ncard = ∑ x : Fin N, H.degree x :=
      two_mul_edgeSet_ncard_eq_sum_degree H
    have hcast : (∑ x : Fin N, (H.degree x : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast h2e.symm
    linarith
  let B₁ := (copyEdges ψ).filter (fun e => ∃ x ∈ V_big, x ∈ e)
  let B₂ := (copyEdges ψ).filter (fun e => ∃ r ∈ R, ψ r ∈ High ∧ ψ r ∈ e)
  let B₃ := (copyEdges ψ) ∩ E₃
  let B₄ := (copyEdges ψ).filter (fun e => ∃ i : ι, ω₁ i = true ∧ e ∈ (blkOf i).edges)
  let B₅ := (copyEdges ψ).filter (fun e =>
    ∃ p : Fin h × Var, ω₂ p = true ∧ ∃ r ∈ R, ψ r ∈ starTarget J₀ High Low T p.2.1 ∧ ψ r ∈ e)
  -- Cover copyEdges ψ by B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅
  have hcover : copyEdges ψ ⊆ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
      have hRuv : R_blue.Adj (ψ u) (ψ v) := ψ.toHom.map_rel huv
      have hsym : Sym2.map ψ s(u, v) = s(ψ u, ψ v) := rfl
      rw [hsym] at he ⊢
      rcases hRblue_cover (ψ u) (ψ v) hRuv with
        hxu | hyv | ⟨hxh, hyh⟩ | hE3 | ⟨i, hωi, hbi⟩ | ⟨hxh, p, hωp, hyp⟩ | ⟨hyh, p, hωp, hxp⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ψ u, hxu, Sym2.mem_mk_left _ _⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ψ v, hyv, Sym2.mem_mk_right _ _⟩)
      · rcases hbip u v huv with ⟨_, hvR⟩ | ⟨huR, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, v, hvR, hyh, Sym2.mem_mk_right _ _⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, u, huR, hxh, Sym2.mem_mk_left _ _⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, hE3⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, i, hωi, hbi⟩))))
      · rcases hbip u v huv with ⟨_, hvR⟩ | ⟨huR, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, p, hωp, v, hvR, hyp, Sym2.mem_mk_right _ _⟩))))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, u, huR, hxh, Sym2.mem_mk_left _ _⟩))
      · rcases hbip u v huv with ⟨_, hvR⟩ | ⟨huR, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, v, hvR, hyh, Sym2.mem_mk_right _ _⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, p, hωp, u, huR, hxp, Sym2.mem_mk_left _ _⟩))))
  -- Bucket 1: |B₁| ≤ e_G / 8
  have hB₁ : (B₁.card : ℝ) ≤ (e_G : ℝ) / 8 := by
    let U_big := Finset.univ.filter (fun u : Fin n => ψ u ∈ V_big)
    have hUbig_le : U_big.card ≤ V_big.card :=
      Finset.card_le_card_of_injOn ψ (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => ψ.injective h)
    have hB1_sub : B₁ ⊆ U_big.biUnion (fun u =>
        (G.neighborFinset u).image (fun v => s(ψ u, ψ v))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, x, hxV, hxe⟩
      rcases Finset.mem_image.mp heC with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
        have hmem : x = ψ u ∨ x = ψ v := Sym2.mem_iff.mp hxe
        rcases hmem with rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV⟩,
            Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV⟩,
            Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm,
              Sym2.eq_swap⟩⟩
    have hB1_nat : B₁.card ≤ ∑ u ∈ U_big, G.degree u := by
      calc B₁.card ≤ (U_big.biUnion fun u =>
              (G.neighborFinset u).image (fun v => s(ψ u, ψ v))).card := Finset.card_le_card hB1_sub
        _ ≤ ∑ u ∈ U_big, ((G.neighborFinset u).image (fun v => s(ψ u, ψ v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ U_big, (G.neighborFinset u).card :=
            Finset.sum_le_sum fun u _ => Finset.card_image_le
        _ = ∑ u ∈ U_big, G.degree u :=
            Finset.sum_congr rfl fun u _ => SimpleGraph.card_neighborFinset_eq_degree G u
    have hVbig_card : (V_big.card : ℝ) * (D : ℝ) ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := by
      calc (V_big.card : ℝ) * (D : ℝ) = ∑ _x ∈ V_big, (D : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ V_big, (H.degree x : ℝ) :=
            Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (hVbig x hx).le
        _ ≤ ∑ x : Fin N, (H.degree x : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Nat.cast_nonneg _
        _ ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := hsumH
    have hB1_r : (B₁.card : ℝ) ≤ (V_big.card : ℝ) * (d : ℝ) ^ A := by
      calc (B₁.card : ℝ) ≤ ∑ u ∈ U_big, (G.degree u : ℝ) := by exact_mod_cast hB1_nat
        _ ≤ ∑ _u ∈ U_big, (d : ℝ) ^ A := Finset.sum_le_sum fun u _ => hmaxDeg u
        _ = (U_big.card : ℝ) * (d : ℝ) ^ A := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V_big.card : ℝ) * (d : ℝ) ^ A :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hUbig_le) (by positivity)
    have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hpow : (d : ℝ) * (d : ℝ) ^ A = (d : ℝ) ^ (A + 1) := by
      calc (d : ℝ) * (d : ℝ) ^ A = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ A := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (1 + A) := (Real.rpow_add hdp 1 A).symm
        _ = (d : ℝ) ^ (A + 1) := by rw [add_comm]
    have hmul : (B₁.card : ℝ) * (D : ℝ) ≤ ((e_G : ℝ) / 8) * (D : ℝ) := by
      calc (B₁.card : ℝ) * (D : ℝ)
          ≤ ((V_big.card : ℝ) * (D : ℝ)) * (d : ℝ) ^ A := by nlinarith
        _ ≤ (2 * M * (d : ℝ) * (e_G : ℝ)) * (d : ℝ) ^ A :=
            mul_le_mul_of_nonneg_right hVbig_card (by positivity)
        _ = (e_G : ℝ) / 8 * (16 * M * ((d : ℝ) * (d : ℝ) ^ A)) := by ring
        _ = (e_G : ℝ) / 8 * (16 * M * (d : ℝ) ^ (A + 1)) := by rw [hpow]
        _ ≤ (e_G : ℝ) / 8 * (D : ℝ) := mul_le_mul_of_nonneg_left hD_lb (by positivity)
    exact le_of_mul_le_mul_right hmul hD_rpos
  -- Bucket 2: |B₂| ≤ e_G / 16
  have hB₂ : (B₂.card : ℝ) ≤ (e_G : ℝ) / 16 := by
    let R_high := R.filter (fun r => ψ r ∈ High)
    have hRh_le : R_high.card ≤ High.card :=
      Finset.card_le_card_of_injOn ψ (fun r hr => (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h => ψ.injective h)
    have hB2_sub : B₂ ⊆ R_high.biUnion (fun r =>
        (G.neighborFinset r).image (fun l => s(ψ r, ψ l))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, r, hrR, hrH, hre⟩
      rcases Finset.mem_image.mp heC with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
        have hmem : ψ r = ψ u ∨ ψ r = ψ v := Sym2.mem_iff.mp hre
        rcases hmem with hru | hrv
        · have hu : r = u := ψ.injective hru; subst hu
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrH⟩,
            Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩⟩
        · have hv : r = v := ψ.injective hrv; subst hv
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrH⟩,
            Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm,
              Sym2.eq_swap⟩⟩
    have hB2_nat : B₂.card ≤ High.card * d := by
      calc B₂.card ≤ (R_high.biUnion fun r =>
              (G.neighborFinset r).image (fun l => s(ψ r, ψ l))).card := Finset.card_le_card hB2_sub
        _ ≤ ∑ r ∈ R_high, ((G.neighborFinset r).image (fun l => s(ψ r, ψ l))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R_high, (G.neighborFinset r).card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
        _ = ∑ r ∈ R_high, d := Finset.sum_congr rfl fun r hr => by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hRdeg r (Finset.mem_filter.mp hr).1]
        _ = R_high.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ High.card * d := Nat.mul_le_mul_right d hRh_le
    have hHigh_card : (High.card : ℝ) * (D_R : ℝ) ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := by
      calc (High.card : ℝ) * (D_R : ℝ) = ∑ _x ∈ High, (D_R : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ High, (H'.degree x : ℝ) :=
            Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (hHigh x hx).le
        _ ≤ ∑ x ∈ High, (H.degree x : ℝ) :=
            Finset.sum_le_sum fun x _ => Nat.cast_le.mpr (Finset.card_le_card fun y hy =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr
                (hH'H ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)))
        _ ≤ ∑ x : Fin N, (H.degree x : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Nat.cast_nonneg _
        _ ≤ 2 * M * (d : ℝ) * (e_G : ℝ) := hsumH
    have hDR_rpos : (0 : ℝ) < (D_R : ℝ) := Nat.cast_pos.mpr hDR_pos
    have hmul : (B₂.card : ℝ) * (D_R : ℝ) ≤ ((e_G : ℝ) / 16) * (D_R : ℝ) := by
      have hB2_r : (B₂.card : ℝ) ≤ (High.card : ℝ) * (d : ℝ) := by exact_mod_cast hB2_nat
      calc (B₂.card : ℝ) * (D_R : ℝ)
          ≤ ((High.card : ℝ) * (D_R : ℝ)) * (d : ℝ) := by nlinarith
        _ ≤ (2 * M * (d : ℝ) * (e_G : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hHigh_card hdp.le
        _ = ((e_G : ℝ) / 16) * (32 * M * (d : ℝ) ^ 2) := by ring
        _ ≤ ((e_G : ℝ) / 16) * (D_R : ℝ) := mul_le_mul_of_nonneg_left hDR_lb (by positivity)
    exact le_of_mul_le_mul_right hmul hDR_rpos
  -- Bucket 3: |B₃| ≤ e_G / 16
  have hB₃ : (B₃.card : ℝ) ≤ (e_G : ℝ) / 16 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hE₃_card
  -- Bucket 4: |B₄| ≤ e_G / 16
  have hB₄ : (B₄.card : ℝ) ≤ (e_G : ℝ) / 16 := by
    have hB4_sub : B₄ ⊆ (Finset.univ.filter (fun i : ι => ω₁ i = true)).biUnion
        (fun i => (copyEdges ψ) ∩ (blkOf i).edges) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, i, hωi, hbi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωi⟩,
        Finset.mem_inter.mpr ⟨heC, hbi⟩⟩
    have hper_i : ∀ i : ι, (((copyEdges ψ) ∩ (blkOf i).edges).card : ℝ) ≤ capOf i := by
      intro i
      let blk := blkOf i
      let U_i := Finset.univ.filter (fun u : Fin n => ψ u ∈ blk.A ∪ blk.B)
      have hblk_spec : ∃ ℓ : ℕ, 2 * ℓ ≤ d ∧ blk.A.card = ℓ ∧ blk.B.card = ℓ ∧
          (∀ e ∈ blk.edges, ∃ a ∈ blk.A, ∃ c ∈ blk.B, e = s(a, c)) ∧
          capOf i = 2 * B' * Real.log (d : ℝ) * (ℓ : ℝ) := by
        cases i with
        | inl j =>
          have hmem : blocks₁[j.1] ∈ blocks₁ := List.getElem_mem j.2
          rcases hblk1 _ hmem with ⟨hA, hB, hE⟩
          exact ⟨ℓ₁, h2L1, hA, hB, hE, rfl⟩
        | inr j =>
          have hmem : blocks₂[j.1] ∈ blocks₂ := List.getElem_mem j.2
          rcases hblk2 _ hmem with ⟨hA, hB, hE⟩
          exact ⟨ℓ₂, h2L2, hA, hB, hE, rfl⟩
      rcases hblk_spec with ⟨ℓ, h2ℓ, hAc, hBc, hEd, hcap⟩
      have hUi_le : U_i.card ≤ 2 * ℓ := by
        calc U_i.card ≤ (blk.A ∪ blk.B).card :=
              Finset.card_le_card_of_injOn ψ (fun u hu => (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h => ψ.injective h)
          _ ≤ blk.A.card + blk.B.card := Finset.card_union_le _ _
          _ = 2 * ℓ := by omega
      have hinter_sub : (copyEdges ψ) ∩ blk.edges ⊆
          (inducedFin G U_i).edgeFinset.image
            (Sym2.map (fun u' : Fin U_i.card => ψ (U_i.orderEmbOfFin rfl u'))) := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heC, heB⟩
        rcases Finset.mem_image.mp heC with ⟨e₀, he₀, rfl⟩
        rcases hEd _ heB with ⟨a, haA, c, hcB, heq⟩
        induction e₀ using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
          have hsym : s(ψ u, ψ v) = s(a, c) := heq
          have hu_in : u ∈ U_i := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Finset.mem_union_left _ haA
            · exact Finset.mem_union_right _ hcB
          have hv_in : v ∈ U_i := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Finset.mem_union_right _ hcB
            · exact Finset.mem_union_left _ haA
          rcases (U_i.orderIsoOfFin rfl).surjective ⟨u, hu_in⟩ with ⟨u', hu'⟩
          rcases (U_i.orderIsoOfFin rfl).surjective ⟨v, hv_in⟩ with ⟨v', hv'⟩
          have hu'_eq : U_i.orderEmbOfFin rfl u' = u := congrArg Subtype.val hu'
          have hv'_eq : U_i.orderEmbOfFin rfl v' = v := congrArg Subtype.val hv'
          refine Finset.mem_image.mpr ⟨s(u', v'), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            change (inducedFin G U_i).Adj u' v'
            rw [inducedFin_adj, hu'_eq, hv'_eq]
            exact huv
          · simp [hu'_eq, hv'_eq]
      have hcard_le : ((copyEdges ψ) ∩ blk.edges).card ≤ (inducedFin G U_i).edgeSet.ncard := by
        calc ((copyEdges ψ) ∩ blk.edges).card
            ≤ ((inducedFin G U_i).edgeFinset.image _).card := Finset.card_le_card hinter_sub
          _ ≤ (inducedFin G U_i).edgeFinset.card := Finset.card_image_le
          _ = (inducedFin G U_i).edgeSet.ncard := by
              rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      calc (((copyEdges ψ) ∩ blk.edges).card : ℝ)
          ≤ ((inducedFin G U_i).edgeSet.ncard : ℝ) := Nat.cast_le.mpr hcard_le
        _ ≤ B' * Real.log (d : ℝ) * (U_i.card : ℝ) := hsparse U_i (hUi_le.trans h2ℓ)
        _ ≤ B' * Real.log (d : ℝ) * ((2 * ℓ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hUi_le) (mul_nonneg hB'_nn hL_nn)
        _ = capOf i := by rw [hcap]; push_cast; ring
    calc (B₄.card : ℝ)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ω₁ i = true),
            (((copyEdges ψ) ∩ (blkOf i).edges).card : ℝ) := by
          have hnat : B₄.card ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ω₁ i = true),
              ((copyEdges ψ) ∩ (blkOf i).edges).card :=
            (Finset.card_le_card hB4_sub).trans Finset.card_biUnion_le
          exact_mod_cast hnat
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ω₁ i = true), capOf i :=
          Finset.sum_le_sum fun i _ => hper_i i
      _ = ∑ i : ι, if ω₁ i = true then capOf i else 0 := by rw [Finset.sum_filter]
      _ ≤ (e_G : ℝ) / 16 := hω₁_cap
  -- Bucket 5: |B₅| ≤ e_G / 16
  have hB₅ : (B₅.card : ℝ) ≤ (e_G : ℝ) / 16 := by
    let Fp (p : Fin h × Var) : Finset (Sym2 (Fin N)) :=
      (R.filter (fun r => ψ r ∈ starTarget J₀ High Low T p.2.1)).biUnion
        (fun r => (G.neighborFinset r).image (fun l => s(ψ r, ψ l)))
    have hB5_sub : B₅ ⊆ (Finset.univ.filter (fun p : Fin h × Var => ω₂ p = true)).biUnion Fp := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, p, hωp, r, hrR, hrT, hre⟩
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωp⟩, ?_⟩
      rcases Finset.mem_image.mp heC with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
        rcases Sym2.mem_iff.mp hre with hru | hrv
        · have hu : r = u := ψ.injective hru; subst hu
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrT⟩,
            Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩⟩
        · have hv : r = v := ψ.injective hrv; subst hv
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrT⟩,
            Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm,
              Sym2.eq_swap⟩⟩
    have hper_p : ∀ p : Fin h × Var,
        ((Fp p).card : ℝ) ≤ (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ) := by
      intro p
      let Rp := R.filter (fun r => ψ r ∈ starTarget J₀ High Low T p.2.1)
      have hRp_le : Rp.card ≤ (starTarget J₀ High Low T p.2.1).card :=
        Finset.card_le_card_of_injOn ψ (fun r hr => (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h => ψ.injective h)
      have hnat : (Fp p).card ≤ d * (starTarget J₀ High Low T p.2.1).card := by
        calc (Fp p).card
            ≤ ∑ r ∈ Rp, ((G.neighborFinset r).image (fun l => s(ψ r, ψ l))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ r ∈ Rp, (G.neighborFinset r).card :=
              Finset.sum_le_sum fun r _ => Finset.card_image_le
          _ = ∑ _r ∈ Rp, d := Finset.sum_congr rfl fun r hr => by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hRdeg r (Finset.mem_filter.mp hr).1]
          _ = Rp.card * d := by rw [Finset.sum_const, smul_eq_mul]
          _ = d * Rp.card := mul_comm _ _
          _ ≤ d * (starTarget J₀ High Low T p.2.1).card := Nat.mul_le_mul_left d hRp_le
      exact_mod_cast hnat
    calc (B₅.card : ℝ)
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin h × Var => ω₂ p = true), ((Fp p).card : ℝ) := by
          have hnat : B₅.card ≤
              ∑ p ∈ Finset.univ.filter (fun p : Fin h × Var => ω₂ p = true), (Fp p).card :=
            (Finset.card_le_card hB5_sub).trans Finset.card_biUnion_le
          exact_mod_cast hnat
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin h × Var => ω₂ p = true),
            (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ) :=
          Finset.sum_le_sum fun p _ => hper_p p
      _ = ∑ p : Fin h × Var,
            if ω₂ p = true then (d : ℝ) * ((starTarget J₀ High Low T p.2.1).card : ℝ) else 0 := by
          rw [Finset.sum_filter]
      _ ≤ (e_G : ℝ) / 16 := hω₂_cap
  -- Sum the 5 buckets: e_G ≤ 3 * e_G / 8 < e_G!
  have htotal : (copyEdges ψ).card ≤ B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by
    calc (copyEdges ψ).card
        ≤ (B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))).card := Finset.card_le_card hcover
      _ ≤ B₁.card + (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))).card := Finset.card_union_le _ _
      _ ≤ B₁.card + (B₂.card + (B₃ ∪ (B₄ ∪ B₅)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ B₁.card + (B₂.card + (B₃.card + (B₄ ∪ B₅).card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ ≤ B₁.card + (B₂.card + (B₃.card + (B₄.card + B₅.card))) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Finset.card_union_le _ _) _) _) _
      _ = B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by omega
  have htotal_r : (e_G : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) +
      (B₄.card : ℝ) + (B₅.card : ℝ) := by
    have hce : (copyEdges ψ).card = e_G := copyEdges_card ψ
    rw [← hce]
    exact_mod_cast htotal
  have heG_rpos : (0 : ℝ) < (e_G : ℝ) := Nat.cast_pos.mpr heG_pos
  linarith

open scoped Classical in
/-- Red-copy contradiction: no copy of `G` can live in `H \ R_blue`, because its restriction to
`C*` lives in `J₁`, avoids all bad strips and block-rich configurations, yields a seed `σ` with
`|M_dom| ≥ b / 2` and `≤ u` exceptions, yet `ω₂` fully blocks `> u` roles in `M_dom`, forcing a
blue star-blocking edge inside the red copy. -/
private lemma red_copy_contradiction {n N d k b f D ℓ₁ s q t h z_max u : ℕ}
    {p_s ε θ ρ₁ T : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L R : Finset (Fin n)) (hdisjLR : Disjoint L R) (hLR : L ∪ R = Finset.univ)
    (hbip : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L))
    (hRdeg : ∀ r ∈ R, G.degree r = d)
    (C : Finset (Fin n)) (hCne : C.Nonempty) (hCk : C.card = k)
    (hCclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C)
    (hCconn : (inducedFin G C).Connected)
    (hCf : (inducedFin G C).edgeSet.ncard = f)
    (hf_pos : 0 < f)
    (hN : 0 < N)
    (H J J₀ J₁ R_blue : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    [DecidableRel R_blue.Adj]
    (hRed_le_J₁ : H \ R_blue ≤ J₁)
    (hJ₀J : J₀ ≤ J) (hJ₁J : J₁ ≤ J) (hJD : ∀ x, J.degree x ≤ D)
    (High Low : Finset (Fin N)) (hdisjHL : Disjoint High Low) (hHL : High ∪ Low = Finset.univ)
    (hJ_low_end : ∀ x y, J.Adj x y → x ∈ Low ∨ y ∈ Low)
    (hnodense1 : ∀ A ⊆ High, A.card = ℓ₁ → ∀ B ⊆ Low, B.card = ℓ₁ →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) < ρ₁ * ((ℓ₁ : ℝ) ^ 2))
    (blocks₁ blocks₂ : List (RectBlock N))
    (hJ_decomp : ∀ x y, J.Adj x y ↔ J₀.Adj x y ∨
      ∃ i : Fin blocks₁.length ⊕ Fin blocks₂.length,
        s(x, y) ∈ (match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]).edges)
    (hJ₀_disj : ∀ x y, J₀.Adj x y →
      ∀ i : Fin blocks₁.length ⊕ Fin blocks₂.length,
        s(x, y) ∉ (match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]).edges)
    (hJ₁_no_bad : ∀ x y, J₁.Adj x y →
      ∀ φ : (inducedFin G C).Copy J,
        IsAnyStripBad G L R J J₀ High Low (blocks₁ ++ blocks₂) d b f s θ T C φ →
        s(x, y) ∉ copyEdges φ)
    (hd : 16 ≤ d) (hℓ₁_pos : 1 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ d / 4)
    (hf_bd : f = b * d)
    (hFR_card : (Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ R)).card = b)
    (hFmin_deg : ∀ v : Fin C.card, d ≤ (inducedFin G C).degree v)
    (hp0 : 0 < p_s) (hp1 : p_s ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 5) (h5εs : 5 * ε * (s : ℝ) ≤ 1 / 4)
    (hρ₁ : ρ₁ < 1 - 5 * ε)
    (hfail_prob :
      Real.exp (-(p_s * (d : ℝ))) +
      2 * Real.exp (-((p_s * (d : ℝ) / 16) ^ 2 / (2 * (p_s * (d : ℝ)) + p_s * (d : ℝ) / 16))) +
      (1 + (d * D : ℝ)) *
        (2 * Real.exp (-((ε * p_s * ((d : ℝ) / 4) / 4) ^ 2 /
          (2 * (p_s * ((d : ℝ) / 4)) + ε * p_s * ((d : ℝ) / 4) / 4)))) ≤ p_s)
    (hz_bound : 6 * (k : ℝ) * p_s ≤ (z_max : ℝ))
    (hu_def : 2 * θ * (b : ℝ) / ε ≤ (u : ℝ))
    (hsurv_budget : (z_max : ℝ) + (b : ℝ) / 32 + (u : ℝ) + (b : ℝ) / 8 ≤ (b : ℝ) / 2)
    (ω₁ : Fin blocks₁.length ⊕ Fin blocks₂.length → Bool)
    (hω₁_avoid :
      let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
      let blkOf : ι → RectBlock N := fun i =>
        match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
      ∀ φ : (inducedFin G C).Copy J₁,
        θ * (f : ℝ) ≤ (((copyEdges φ).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges)).card : ℝ) →
        (((copyEdges φ).filter (fun e =>
          ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card)).card : ℝ) <
          θ * (f : ℝ) / 2 →
        ∃ i : ι, ω₁ i = true ∧ ∃ e ∈ copyEdges φ, e ∈ (blkOf i).edges)
    (hω₁_blue : ∀ i : Fin blocks₁.length ⊕ Fin blocks₂.length, ω₁ i = true →
      ∀ x y, H.Adj x y →
        s(x, y) ∈ (match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]).edges →
        R_blue.Adj x y)
    (ω₂ : Fin h × { S // S ∈ starVarSet J₀ High Low T q t } → Bool)
    (hω₂_avoid :
      let F := inducedFin G C
      let FL := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ L)
      let FR := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ R)
      ∀ σ : SeedCfg C.card N, IsValidSeed F J₁ z_max σ →
        let M_dom := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
        (b : ℝ) / 2 ≤ (M_dom.card : ℝ) →
        ∃ S ⊆ M_dom, u < S.card ∧
          ∀ v ∈ S, FullyBlocked J₀ High Low T ω₂ (candList F FL J₀ High Low ε σ v))
    (hω₂_blue : ∀ p : Fin h × { S // S ∈ starVarSet J₀ High Low T q t }, ω₂ p = true →
      ∀ x y, H.Adj x y → x ∈ High → y ∈ starTarget J₀ High Low T p.2.1 → R_blue.Adj x y) :
    ¬G.IsContained (H \ R_blue) := by
  rintro ⟨ψ_red⟩
  let F := inducedFin G C
  let FL := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ L)
  let FR := Finset.univ.filter (fun v : Fin C.card => C.orderEmbOfFin rfl v ∈ R)
  let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
  let blkOf : ι → RectBlock N := fun i =>
    match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
  -- Restrict ψ_red to F = inducedFin G C
  let φ_red : F.Copy (H \ R_blue) :=
    ⟨⟨fun u => ψ_red (C.orderEmbOfFin rfl u), fun huv => ψ_red.toHom.map_rel huv⟩,
      fun u v h => (C.orderEmbOfFin rfl).injective (ψ_red.injective h)⟩
  let φ : F.Copy J₁ := copyLift hRed_le_J₁ φ_red
  let φJ : F.Copy J := copyLift hJ₁J φ
  -- Step 1: φ avoids all bad strips
  have hnot_bad : ¬IsAnyStripBad G L R J J₀ High Low (blocks₁ ++ blocks₂) d b f s θ T C φJ := by
    intro hbad
    have hce_card : (copyEdges φ).card = f := by rw [copyEdges_card, hCf]
    have hce_ne : (copyEdges φ).Nonempty := Finset.card_pos.mp (by omega)
    rcases hce_ne with ⟨e₀, he₀⟩
    rcases Finset.mem_image.mp he₀ with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ u v =>
      have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
      have hJ₁uv : J₁.Adj (φ u) (φ v) := φ.toHom.map_rel huv
      have hmemJ : s(φ u, φ v) ∈ copyEdges φJ :=
        Finset.mem_image.mpr ⟨s(u, v), he', rfl⟩
      exact hJ₁_no_bad (φ u) (φ v) hJ₁uv φJ hbad hmemJ
  have hnot_ori : ¬IsOrientationBad G L J Low C f φJ := fun h => hnot_bad (Or.inl h)
  have hnot_rep : ¬IsRepeatBad G J (blocks₁ ++ blocks₂) θ C f φJ :=
    fun h => hnot_bad (Or.inr (Or.inl h))
  have hnot_tup : ¬IsTupleBad G L R J J₀ High Low d b s T C φJ :=
    fun h => hnot_bad (Or.inr (Or.inr h))
  -- Step 2: φ has < θ * f edges outside J₀
  have hlow_K : (((copyEdges φ).filter (fun e => e ∉ J₀.edgeFinset)).card : ℝ) < θ * (f : ℝ) := by
    by_contra hge
    push Not at hge
    have hfilt_eq : (copyEdges φ).filter (fun e => e ∉ J₀.edgeFinset) =
        (copyEdges φ).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges) := by
      ext e
      simp only [Finset.mem_filter]
      refine and_congr_right fun he => ?_
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ u v =>
        have hJuv : J.Adj (φ u) (φ v) := hJ₁J (φ.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp he'))
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        constructor
        · intro hnot
          rcases (hJ_decomp (φ u) (φ v)).mp hJuv with h0 | hi
          · exact absurd h0 hnot
          · exact hi
        · rintro ⟨i, hi⟩ h0
          exact hJ₀_disj (φ u) (φ v) h0 i hi
    have hrep_eq : (copyEdges φ).filter (fun e =>
          ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card) =
        (copyEdges φJ).filter (fun e =>
          ∃ blk ∈ blocks₁ ++ blocks₂, e ∈ blk.edges ∧ 2 ≤ ((copyEdges φJ) ∩ blk.edges).card) := by
      have hce_eq : copyEdges φ = copyEdges φJ := rfl
      rw [hce_eq]
      ext e
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨i, hi1, hi2⟩
        cases i with
        | inl j => exact ⟨blocks₁[j.1], List.mem_append_left _ (List.getElem_mem j.2), hi1, hi2⟩
        | inr j => exact ⟨blocks₂[j.1], List.mem_append_right _ (List.getElem_mem j.2), hi1, hi2⟩
      · rintro ⟨blk, hmem, hb1, hb2⟩
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases List.getElem_of_mem h1 with ⟨j, hj, rfl⟩
          exact ⟨Sum.inl ⟨j, hj⟩, hb1, hb2⟩
        · rcases List.getElem_of_mem h2 with ⟨j, hj, rfl⟩
          exact ⟨Sum.inr ⟨j, hj⟩, hb1, hb2⟩
    have hrep_lt : (((copyEdges φ).filter (fun e =>
          ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card)).card : ℝ) <
        θ * (f : ℝ) / 2 := by
      rw [hrep_eq]
      dsimp only [IsRepeatBad] at hnot_rep
      exact lt_of_not_ge hnot_rep
    rw [hfilt_eq] at hge
    rcases hω₁_avoid φ hge hrep_lt with ⟨i, hωi, e, heC, hei⟩
    rcases Finset.mem_image.mp heC with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ u v =>
      have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
      have hRed_uv : (H \ R_blue).Adj (φ u) (φ v) := φ_red.toHom.map_rel huv
      exact hRed_uv.2 (hω₁_blue i hωi (φ u) (φ v) hRed_uv.1 hei)
  -- Step 3: Adaptive sample seed exists
  rcases adaptive_sample_seed_exists G L R hdisjLR hLR hbip hRdeg C hCne hCk hCclosed hCconn hN
      J J₀ J₁ hJ₀J hJ₁J hJD High Low hdisjHL hHL hJ_low_end hnodense1 hd hℓ₁_pos hℓ₁_le hf_bd
      hFR_card hFmin_deg hp0 hp1 hε0 hε1 h5εs hρ₁ hfail_prob hz_bound hu_def hsurv_budget
      φ hnot_ori hnot_tup hlow_K with
    ⟨σ, hσ_valid, hσ_agree, hM_card, hExc_le⟩
  let M_dom := (maxRoleMatching hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1
  -- Step 4: Intersection LLL gives > u fully blocked roles in M_dom
  rcases hω₂_avoid σ hσ_valid hM_card with ⟨S, hS_sub, hu_lt_S, hS_blk⟩
  -- Step 5: Pigeonhole gives v ∈ S with φ v ∈ candList σ v
  have hex_v : ∃ v ∈ S, φ v ∈ candList F FL J₀ High Low ε σ v := by
    by_contra hnone
    push Not at hnone
    have hsub_exc : S ⊆ M_dom.filter (fun v => φ v ∉ candList F FL J₀ High Low ε σ v) :=
      fun v hv => Finset.mem_filter.mpr ⟨hS_sub hv, hnone v hv⟩
    have hle : S.card ≤ u := (Finset.card_le_card hsub_exc).trans hExc_le
    omega
  rcases hex_v with ⟨v, hvS, hφv_cand⟩
  -- Step 6: Extract flagged high neighbor l of v and derive blue edge contradiction
  have hsurv_v : IsSurvRole F FL FR J₀ High Low d ℓ₁ s p_s ε T σ v :=
    (maxRoleMatching_spec hN F FL FR J₀ High Low d ℓ₁ s p_s ε T σ).1.1 v (hS_sub hvS)
  have hflag_pos : 0 < (flaggedHighNbrs F FL High σ v).card := by
    have h1 : (0 : ℝ) < ((flaggedHighNbrs F FL High σ v).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hsurv_v.1.2.2
    exact_mod_cast h1
  rcases Finset.card_pos.mp hflag_pos with ⟨l, hl⟩
  rcases Finset.mem_filter.mp hl with ⟨hlS₀, _, hFlv, w, hwH, hψl⟩
  have hlZ : l ∈ σ.Z := hσ_valid.2.2.2.1 hlS₀
  have hφl_eq : φ l = w := Option.some.inj ((hσ_agree l hlZ).symm.trans hψl)
  rcases hS_blk v hvS (φ v) hφv_cand with ⟨r₀, Svar, hω₂_true, hφv_targ⟩
  have hRed_lv : (H \ R_blue).Adj (φ l) (φ v) := φ_red.toHom.map_rel hFlv
  have hBlue_lv : R_blue.Adj (φ l) (φ v) :=
    hω₂_blue (r₀, Svar) hω₂_true (φ l) (φ v) hRed_lv.1 (hφl_eq ▸ hwH) hφv_targ
  exact hRed_lv.2 hBlue_lv

private lemma inc_strip_num_bound
    (A B' M τ K : ℝ) (d₀_prop d a b k f cardC : ℕ)
    (hM : 1 ≤ M) (_hτ : 0 < τ)
    (hP : IncParamBounds A B' M τ K d₀_prop d)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hk_pos : 0 < k) (hf_pos : 0 < f)
    (hbk : b ≤ k) (hk_le_2b : k ≤ 2 * b) (hf_bd : f = b * d)
    (hab_tau : (a : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (b : ℝ))
    (h𝒞_card : Real.exp ((f : ℝ) * (Real.log (d : ℝ) -
      Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (cardC : ℝ)) :
    let D := incD A M d
    let D_R := incDR M d
    let ℓ₂ := incL2 d
    let θ := incTheta d
    let s := incS d
    let T := incT M d
    let j := Nat.floor (θ * (f : ℝ) / 6)
    0 < j ∧ (3 * (j : ℝ) ≤ θ * (f : ℝ) / 2) ∧ 2 * j < f ∧
    (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
      ((2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) +
      Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) +
      ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T))) ≤
      (cardC : ℝ) / (16 * M * (d : ℝ)) := by
  intro D D_R ℓ₂ θ s T j
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set U : ℝ := Real.log LL
  have hL_pos : 0 < L := by linarith only [hP.hL1]
  have hd_pos : 0 < d := by have := hP.hd16; omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hf_rpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hP.hD_pos
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hP.hD_pos
  have hDR_rpos : (0 : ℝ) < (D_R : ℝ) := Nat.cast_pos.mpr hP.hDR_pos
  have hL2_rpos : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr hP.hL2_pos
  have hdf : (d : ℝ) ≤ (f : ℝ) := by
    have : d ≤ f := by rw [hf_bd]; exact le_mul_of_one_le_left (Nat.zero_le d) hb_pos
    exact_mod_cast this
  have hth_nn : 0 ≤ θ := hP.hTheta_pos.le
  have hthf_nn : 0 ≤ θ * (f : ℝ) / 6 := div_nonneg (mul_nonneg hth_nn hf_rpos.le) (by norm_num)
  have hj_lb : 8 * U * (f : ℝ) / L ≤ (j : ℝ) := by
    have h1 : θ * (f : ℝ) / 6 - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ θ * (f : ℝ) / 6 := by
      have hm := mul_le_mul_of_nonneg_left hdf hth_nn
      linarith only [hP.hTheta_d, hm]
    have h3 : θ * (f : ℝ) / 12 ≤ (j : ℝ) := by linarith only [h1, h2]
    have heq : θ * (f : ℝ) / 12 = 8 * U * (f : ℝ) / L := by dsimp only [θ, incTheta]; ring
    linarith only [h3, heq]
  have hj_pos : 0 < j := by
    have h1 : θ * (f : ℝ) / 6 - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
    have hm := mul_le_mul_of_nonneg_left hdf hth_nn
    have hpos : (0 : ℝ) < (j : ℝ) := by linarith only [h1, hm, hP.hTheta_d]
    exact_mod_cast hpos
  have h3j_le : 3 * (j : ℝ) ≤ θ * (f : ℝ) / 2 := by
    have hfl : (j : ℝ) ≤ θ * (f : ℝ) / 6 := Nat.floor_le hthf_nn
    linarith only [hfl]
  have h2j_lt : 2 * j < f := by
    have hfl : (j : ℝ) ≤ θ * (f : ℝ) / 6 := Nat.floor_le hthf_nn
    have hthf : θ * (f : ℝ) ≤ (1 / 4) * (f : ℝ) :=
      mul_le_mul_of_nonneg_right hP.hTheta_le hf_rpos.le
    have hlt : ((2 * j : ℕ) : ℝ) < (f : ℝ) := by push_cast; linarith only [hfl, hthf, hf_rpos]
    exact_mod_cast hlt
  refine ⟨hj_pos, h3j_le, h2j_lt, ?_⟩
  have hf_eq : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_bd
  have hk_f : (k : ℝ) ≤ 2 * (f : ℝ) / (d : ℝ) := by
    have hk2b : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_le_2b
    rw [hf_eq, show 2 * ((b : ℝ) * (d : ℝ)) / (d : ℝ) = 2 * (b : ℝ) by field_simp [hd_rpos.ne']]
    exact hk2b
  have hbase_log : Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) ≤ L + Real.log (66 * M) := by
    have hrat : ((D_R * k : ℕ) : ℝ) / (f : ℝ) ≤ 66 * M * (d : ℝ) := by
      push_cast
      rw [div_le_iff₀ hf_rpos, hf_eq]
      have hk2b : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_le_2b
      have h1 := mul_le_mul hP.hDR_ub hk2b (Nat.cast_nonneg _) (by positivity)
      have heq : 33 * M * (d : ℝ) ^ 2 * (2 * (b : ℝ)) = 66 * M * (d : ℝ) * ((b : ℝ) * (d : ℝ)) := by
        ring
      linarith only [h1, heq]
    have hnum_pos : (0 : ℝ) < ((D_R * k : ℕ) : ℝ) / (f : ℝ) := by push_cast; positivity
    calc Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ))
        ≤ Real.log (66 * M * (d : ℝ)) := Real.log_le_log hnum_pos hrat
      _ = L + Real.log (66 * M) := by
          rw [Real.log_mul (by positivity) hd_rpos.ne', add_comm]
  have h4D_le : (((4 * D) ^ (k - 1) : ℕ) : ℝ) ≤ Real.exp (f : ℝ) := by
    have h4D1 : (1 : ℝ) ≤ 4 * (D : ℝ) := by linarith only [hD_ge1]
    have h1 : (((4 * D) ^ (k - 1) : ℕ) : ℝ) ≤ (4 * (D : ℝ)) ^ k := by
      push_cast; exact pow_le_pow_right₀ h4D1 (Nat.sub_le k 1)
    have h2 : (4 * (D : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log (4 * (D : ℝ))) := by
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 4 * (D : ℝ) by positivity)]
      rw [← Real.exp_nat_mul]
    have h3 : (k : ℝ) * Real.log (4 * (D : ℝ)) ≤ (f : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (4 * (D : ℝ)) := Real.log_nonneg h4D1
      calc (k : ℝ) * Real.log (4 * (D : ℝ))
          ≤ (2 * (f : ℝ) / (d : ℝ)) * Real.log (4 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_f hlog_nn
        _ = (f : ℝ) * ((2 / (d : ℝ)) * Real.log (4 * (D : ℝ))) := by ring
        _ ≤ (f : ℝ) * 1 := mul_le_mul_of_nonneg_left hP.hlog4D hf_rpos.le
        _ = (f : ℝ) := mul_one _
    exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
  have htarget : Real.exp ((f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ))) ≤
      (cardC : ℝ) / (48 * M * (d : ℝ)) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    exact div_le_div_of_nonneg_right h𝒞_card (by positivity)
  have hlog48_f : Real.log (48 * M * (d : ℝ)) ≤ (f : ℝ) := hP.hlog48.trans hdf
  -- Term 1
  have hT1 : (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
      ((2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) *
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ)))) ≤
      (cardC : ℝ) / (48 * M * (d : ℝ)) := by
    have h2k : (2 : ℝ) ^ k ≤ Real.exp (f : ℝ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := hP.hd16; omega : 2 ≤ d)
      have h2d : (2 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_rpos).mpr hd2
      have hk_f1 : (k : ℝ) ≤ (f : ℝ) := by
        have hkf' : 2 * (f : ℝ) / (d : ℝ) = (2 / (d : ℝ)) * (f : ℝ) := by ring
        calc (k : ℝ) ≤ (2 / (d : ℝ)) * (f : ℝ) := by linarith only [hk_f, hkf']
          _ ≤ 1 * (f : ℝ) := mul_le_mul_of_nonneg_right h2d hf_rpos.le
          _ = (f : ℝ) := one_mul _
      calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (f : ℝ) := Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk_rpos.le
            linarith only [hm, hk_f1, hk_rpos])
    have hf1 : ((f + 1 : ℕ) : ℝ) ≤ Real.exp (f : ℝ) := by
      push_cast; linarith only [Real.add_one_le_exp (f : ℝ)]
    have hka_log : τ * LL ≤ Real.log ((k : ℝ) / (a : ℝ)) := by
      have hka_ge : L ^ τ ≤ (k : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr ha_pos)]
        have hbk_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbk
        linarith only [hab_tau, hbk_r]
      calc τ * LL = Real.log (L ^ τ) := (Real.log_rpow hL_pos τ).symm
        _ ≤ Real.log ((k : ℝ) / (a : ℝ)) := Real.log_le_log (Real.rpow_pos_of_pos hL_pos τ) hka_ge
    have hexp_le : (f : ℝ) + (f : ℝ) + (f : ℝ) +
        ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((k : ℝ) / (a : ℝ))) ≤
        (f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hbase_log hf_rpos.le
      have h2 := mul_le_mul_of_nonneg_left hka_log (show 0 ≤ (f : ℝ) / 64 by positivity)
      have h3 := mul_le_mul_of_nonneg_left hP.hstrip1_u hf_rpos.le
      linarith only [h1, h2, h3, hlog48_f]
    calc (((4 * D) ^ (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ k * ((f + 1 : ℕ) : ℝ) * Real.exp _)
        ≤ Real.exp (f : ℝ) * (Real.exp (f : ℝ) * Real.exp (f : ℝ) * Real.exp _) := by
          refine mul_le_mul h4D_le ?_ (by positivity) (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul h2k hf1 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((f : ℝ) + (f : ℝ) + (f : ℝ) + _) := by
          simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
      _ ≤ (cardC : ℝ) / (48 * M * (d : ℝ)) := htarget
  -- Term 2
  have hT2 : (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
      Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
        (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) ≤
      (cardC : ℝ) / (48 * M * (d : ℝ)) := by
    have hlog_save : L / 2 ≤ Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ))) := by
      have hℓ2_sq : ((ℓ₂ ^ 2 : ℕ) : ℝ) ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
        push_cast
        have h1 : (ℓ₂ : ℝ) ^ 2 ≤ (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hP.hL2_ub 2
        have h2 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (d : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_rpos.le]; norm_num
        nlinarith only [h1, h2]
      have hrat : (d : ℝ) ^ ((1 : ℝ) / 2) ≤
          ((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by push_cast; positivity : 0 < (f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)), hf_eq]
        have hprod : (d : ℝ) ^ ((1 : ℝ) / 2) * ((b : ℝ) * (d : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)) ≤
            4 * (b : ℝ) * (d : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hℓ2_sq
            (show 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * ((b : ℝ) * (d : ℝ)) by positivity)
          have h2 : (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) := by
            rw [← Real.rpow_add hd_rpos]; norm_num
          have heq : (d : ℝ) ^ ((1 : ℝ) / 2) * ((b : ℝ) * (d : ℝ)) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) =
              4 * (b : ℝ) * (d : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
            ring
          rw [heq, h2] at h1
          have heq2 : (d : ℝ) ^ ((1 : ℝ) / 2) * ((b : ℝ) * (d : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)) =
              (d : ℝ) ^ ((1 : ℝ) / 2) * ((b : ℝ) * (d : ℝ)) * ((ℓ₂ ^ 2 : ℕ) : ℝ) := by ring
          linarith only [h1, heq2, show 4 * (b : ℝ) * (d : ℝ) * (d : ℝ) =
            4 * (b : ℝ) * (d : ℝ) ^ 2 by ring]
        have hbk_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbk
        have hDRk : 32 * M * (b : ℝ) * (d : ℝ) ^ 2 ≤ ((D_R * k : ℕ) : ℝ) := by
          push_cast
          have h1 := mul_le_mul hP.hDR_lb hbk_r hb_rpos.le (by positivity)
          linarith only [h1]
        have h4_32 : 4 * (b : ℝ) * (d : ℝ) ^ 2 ≤ 32 * M * (b : ℝ) * (d : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 32 * M by linarith only [hM])
            (show 0 ≤ (b : ℝ) * (d : ℝ) ^ 2 by positivity)
          linarith only [h1]
        linarith only [hprod, h4_32, hDRk]
      calc L / 2 = Real.log ((d : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Real.log_rpow hd_rpos]; ring
        _ ≤ Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ))) :=
            Real.log_le_log (by positivity) hrat
    have hj_save : 4 * U * (f : ℝ) ≤
        (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ))) := by
      calc 4 * U * (f : ℝ) = (8 * U * (f : ℝ) / L) * (L / 2) := by
            field_simp [hL_pos.ne']; ring
        _ ≤ (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ))) :=
            mul_le_mul hj_lb hlog_save (by positivity) (Nat.cast_nonneg _)
    have hexp_le : (f : ℝ) +
        ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          (j : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / ((f : ℝ) * ((ℓ₂ ^ 2 : ℕ) : ℝ)))) ≤
        (f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hbase_log hf_rpos.le
      have h2 := mul_le_mul_of_nonneg_left hP.hstrip2_u hf_rpos.le
      linarith only [h1, h2, hj_save, hlog48_f]
    calc (((4 * D) ^ (k - 1) : ℕ) : ℝ) * Real.exp _
        ≤ Real.exp (f : ℝ) * Real.exp _ := mul_le_mul_of_nonneg_right h4D_le (Real.exp_pos _).le
      _ = Real.exp ((f : ℝ) + _) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
      _ ≤ (cardC : ℝ) / (48 * M * (d : ℝ)) := htarget
  -- Term 3
  have hT3 : (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
      (((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) *
        Real.exp ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T))) ≤
      (cardC : ℝ) / (48 * M * (d : ℝ)) := by
    have hpref3 : ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k) ≤ Real.exp (f : ℝ) := by
      have hbase_pos : (0 : ℝ) < (((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) := by push_cast; positivity
      rw [← Real.exp_log hbase_pos, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hlog_eq : Real.log (((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) =
          (s : ℝ) * Real.log ((D : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1) := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      rw [hlog_eq]
      have hnn : 0 ≤ (s : ℝ) * Real.log ((D : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1) := by
        have h1 : 0 ≤ Real.log ((D : ℝ) ^ 2 + 1) :=
          Real.log_nonneg (by nlinarith only [sq_nonneg (D : ℝ)])
        have h2 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [hd_rpos])
        positivity
      calc (k : ℝ) * ((s : ℝ) * Real.log ((D : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1))
          ≤ (2 * (f : ℝ) / (d : ℝ)) *
              ((s : ℝ) * Real.log ((D : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hk_f hnn
        _ = (f : ℝ) * ((2 / (d : ℝ)) *
              ((s : ℝ) * Real.log ((D : ℝ) ^ 2 + 1) + Real.log ((d : ℝ) + 1))) := by ring
        _ ≤ (f : ℝ) * 1 := mul_le_mul_of_nonneg_left hP.hstrip3_pref hf_rpos.le
        _ = (f : ℝ) := mul_one _
    have hlog_DRT : Real.log ((D_R : ℝ) / T) = 512 * U := by
      dsimp only [T, incT, D_R]
      rw [div_mul_eq_div_div, div_self hDR_rpos.ne', one_div, ← Real.exp_neg, neg_mul, neg_neg,
        Real.log_exp]
    have hexp_le : (f : ℝ) + (f : ℝ) +
        ((f : ℝ) * Real.log (((D_R * k : ℕ) : ℝ) / (f : ℝ)) + 2 * (f : ℝ) -
          ((f : ℝ) / 64) * Real.log ((D_R : ℝ) / T)) ≤
        (f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ)) := by
      rw [hlog_DRT]
      have h1 := mul_le_mul_of_nonneg_left hbase_log hf_rpos.le
      have h2 := mul_le_mul_of_nonneg_left hP.hstrip3_u hf_rpos.le
      linarith only [h1, h2, hlog48_f]
    calc (((4 * D) ^ (k - 1) : ℕ) : ℝ) *
          ((((D ^ 2 + 1) ^ s * (d + 1) : ℕ) : ℝ) ^ k * Real.exp _)
        ≤ Real.exp (f : ℝ) * (Real.exp (f : ℝ) * Real.exp _) :=
          mul_le_mul h4D_le (mul_le_mul_of_nonneg_right hpref3 (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((f : ℝ) + (f : ℝ) + _) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((f : ℝ) * (L - U - K) - Real.log (48 * M * (d : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
      _ ≤ (cardC : ℝ) / (48 * M * (d : ℝ)) := htarget
  have hsum3 : (cardC : ℝ) / (48 * M * (d : ℝ)) + (cardC : ℝ) / (48 * M * (d : ℝ)) +
      (cardC : ℝ) / (48 * M * (d : ℝ)) = (cardC : ℝ) / (16 * M * (d : ℝ)) := by ring
  linarith only [hT1, hT2, hT3, hsum3]

private lemma inc_block_rich_lll_step
    (A B' M τ K : ℝ) (d₀_prop d n N b k f : ℕ)
    (hB'1 : 1 ≤ B') (hM : 1 ≤ M)
    (hP : IncParamBounds A B' M τ K d₀_prop d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Cstar : Finset (Fin n)) (hCs_conn : (inducedFin G Cstar).Connected)
    (hCs_k : Cstar.card = k) (hCs_f : (inducedFin G Cstar).edgeSet.ncard = f)
    (hb_pos : 0 < b) (hk_le_2b : k ≤ 2 * b) (hf_bd : f = b * d)
    (H J J_mid J₁ : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel J.Adj]
    [DecidableRel J_mid.Adj] [DecidableRel J₁.Adj]
    (hJH : J ≤ H) (hJmid_le : J_mid ≤ J) (hJ₁D : ∀ x : Fin N, J₁.degree x ≤ incD A M d)
    (hm_le : (H.edgeSet.ncard : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ))
    (blocks₁ blocks₂ : List (RectBlock N))
    (hblk1_edges : ∀ blk ∈ blocks₁, blk.edges ⊆ J.edgeFinset ∧
      (1 / 4 : ℝ) * (incL1 d : ℝ) ^ 2 ≤ (blk.edges.card : ℝ))
    (hblk2_edges : ∀ blk ∈ blocks₂, blk.edges ⊆ J_mid.edgeFinset ∧
      (d : ℝ) ^ (-(1 : ℝ) / 8) * (incL2 d : ℝ) ^ 2 ≤ (blk.edges.card : ℝ))
    (hblk1_sz : ∀ blk ∈ blocks₁, blk.edges.card ≤ (incL2 d) ^ 2)
    (hblk2_sz : ∀ blk ∈ blocks₂, blk.edges.card ≤ (incL2 d) ^ 2)
    (hpw1 : blocks₁.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges)
    (hpw2 : blocks₂.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges)
    (hpw_all : (blocks₁ ++ blocks₂).Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) :
    let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
    let blkOf : ι → RectBlock N := fun i =>
      match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
    let capOf : ι → ℝ := fun i =>
      match i with
      | Sum.inl _ => 2 * B' * Real.log (d : ℝ) * (incL1 d : ℝ)
      | Sum.inr _ => 2 * B' * Real.log (d : ℝ) * (incL2 d : ℝ)
    ∃ ω₁ : ι → Bool,
      (∀ φ : (inducedFin G Cstar).Copy J₁,
        incTheta d * (f : ℝ) ≤
          (((copyEdges φ).filter (fun e => ∃ i : ι, e ∈ (blkOf i).edges)).card : ℝ) →
        (((copyEdges φ).filter (fun e =>
          ∃ i : ι, e ∈ (blkOf i).edges ∧ 2 ≤ ((copyEdges φ) ∩ (blkOf i).edges).card)).card : ℝ) <
          incTheta d * (f : ℝ) / 2 →
        ∃ i : ι, ω₁ i = true ∧ ∃ e ∈ copyEdges φ, e ∈ (blkOf i).edges) ∧
      (∑ i : ι, if ω₁ i = true then capOf i else 0) ≤ (G.edgeSet.ncard : ℝ) / 16 := by
  let D := incD A M d
  let ℓ₁ := incL1 d
  let ℓ₂ := incL2 d
  let ρ₁ : ℝ := 1 / 4
  let ρ₂ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 8)
  let θ := incTheta d
  let p_blk := incPblk A M d
  have hd_pos : 0 < d := by have := hP.hd16; omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; positivity
  have hdisj_all :
      let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
      let blkOf : ι → RectBlock N := fun i =>
        match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
      ∀ i₁ i₂ : ι, i₁ ≠ i₂ → Disjoint (blkOf i₁).edges (blkOf i₂).edges := by
    intro ι blkOf i₁ i₂ hne
    have hpw_idx := List.pairwise_iff_getElem.mp hpw_all
    have hlen : (blocks₁ ++ blocks₂).length = blocks₁.length + blocks₂.length := List.length_append
    cases i₁ with
    | inl j₁ =>
      cases i₂ with
      | inl j₂ =>
        have hjne : j₁.1 ≠ j₂.1 := fun h => hne (congrArg Sum.inl (Fin.ext h))
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have h := hpw_idx j₁.1 j₂.1 (by omega) (by omega) hlt
          rw [List.getElem_append_left j₁.2, List.getElem_append_left j₂.2] at h
          exact h
        · have h := hpw_idx j₂.1 j₁.1 (by omega) (by omega) hgt
          rw [List.getElem_append_left j₂.2, List.getElem_append_left j₁.2] at h
          exact Disjoint.symm h
      | inr j₂ =>
        have hlt : j₁.1 < blocks₁.length + j₂.1 := by omega
        have h := hpw_idx j₁.1 (blocks₁.length + j₂.1) (by omega) (by omega) hlt
        rw [List.getElem_append_left j₁.2,
          List.getElem_append_right (Nat.le_add_right _ _)] at h
        simpa [blkOf] using h
    | inr j₁ =>
      cases i₂ with
      | inl j₂ =>
        have hlt : j₂.1 < blocks₁.length + j₁.1 := by omega
        have h := hpw_idx j₂.1 (blocks₁.length + j₁.1) (by omega) (by omega) hlt
        rw [List.getElem_append_left j₂.2,
          List.getElem_append_right (Nat.le_add_right _ _)] at h
        exact Disjoint.symm (by simpa [blkOf] using h)
      | inr j₂ =>
        have hjne : j₁.1 ≠ j₂.1 := fun h => hne (congrArg Sum.inr (Fin.ext h))
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · simpa [blkOf, List.getElem_append_right (Nat.le_add_right _ _)] using
            hpw_idx (blocks₁.length + j₁.1) (blocks₁.length + j₂.1)
              (by omega) (by omega) (by omega)
        · exact Disjoint.symm (by
            simpa [blkOf, List.getElem_append_right (Nat.le_add_right _ _)] using
              hpw_idx (blocks₁.length + j₂.1) (blocks₁.length + j₁.1)
                (by omega) (by omega) (by omega))
  have hblocks_len_bound : ∀ (ℓ : ℕ) (ρ : ℝ) (blks : List (RectBlock N)),
      1 ≤ ℓ → 0 < ρ →
      (∀ blk ∈ blks, blk.edges ⊆ H.edgeFinset ∧ ρ * (ℓ : ℝ) ^ 2 ≤ (blk.edges.card : ℝ)) →
      (blks.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) →
      (blks.length : ℝ) * (2 * B' * Real.log (d : ℝ) * (ℓ : ℝ)) ≤
        2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ * (ℓ : ℝ)) := by
    intro ℓ ρ blks hℓ hρ hspec hpw
    have hdisj_sum : ∀ l : List (RectBlock N),
        (l.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) →
        (∀ blk ∈ l, blk.edges ⊆ H.edgeFinset) →
        (l.map (fun blk => blk.edges.card)).sum ≤ H.edgeFinset.card := by
      have hdisj_fold : ∀ (s : Finset (Sym2 (Fin N))) (l : List (RectBlock N)),
          (∀ x ∈ l, Disjoint s x.edges) →
          Disjoint s (l.foldr (fun (x : RectBlock N) (acc : Finset (Sym2 (Fin N))) =>
            x.edges ∪ acc) ∅) := by
        intro s l
        induction l with
        | nil => intro _; simp
        | cons c tl ih =>
          intro hall
          exact Finset.disjoint_union_right.mpr
            ⟨hall c List.mem_cons_self, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
      have hcard_fold : ∀ l : List (RectBlock N),
          (l.Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges) →
          (l.map (fun blk => blk.edges.card)).sum =
            (l.foldr (fun (b : RectBlock N) (acc : Finset (Sym2 (Fin N))) =>
              b.edges ∪ acc) ∅).card := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons b tl ih =>
          intro hp
          rw [List.pairwise_cons] at hp
          have hd := hdisj_fold b.edges tl hp.1
          simp only [List.map_cons, List.sum_cons, List.foldr_cons,
            Finset.card_union_of_disjoint hd, ih hp.2]
      have hsub_fold : ∀ l : List (RectBlock N),
          (∀ blk ∈ l, blk.edges ⊆ H.edgeFinset) →
          l.foldr (fun (b : RectBlock N) (acc : Finset (Sym2 (Fin N))) => b.edges ∪ acc) ∅ ⊆
            H.edgeFinset := by
        intro l
        induction l with
        | nil => intro _; exact Finset.empty_subset _
        | cons b tl ih =>
          intro hsub'
          exact Finset.union_subset (hsub' b List.mem_cons_self)
            (ih fun x hx => hsub' x (List.mem_cons_of_mem _ hx))
      intro l hpw' hsub'
      rw [hcard_fold l hpw']
      exact Finset.card_le_card (hsub_fold l hsub')
    have hsum_ge : (blks.length : ℝ) * (ρ * (ℓ : ℝ) ^ 2) ≤
        ((blks.map (fun blk => blk.edges.card)).sum : ℕ) := by
      clear hdisj_sum hpw
      induction blks with
      | nil => simp
      | cons b tl ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have h1 := (hspec b List.mem_cons_self).2
        have h2 := ih (fun x hx => hspec x (List.mem_cons_of_mem _ hx))
        linarith only [h1, h2]
    have hsum_le : (((blks.map (fun blk => blk.edges.card)).sum : ℕ) : ℝ) ≤
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
      have h1 : (blks.map (fun blk => blk.edges.card)).sum ≤ H.edgeSet.ncard := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        exact hdisj_sum blks hpw (fun b hb => (hspec b hb).1)
      exact (Nat.cast_le.mpr h1).trans hm_le
    have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have hlen_le : (blks.length : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) / (ρ * (ℓ : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (hsum_ge.trans hsum_le)
    have hL_nn : 0 ≤ Real.log (d : ℝ) := by linarith only [hP.hL1]
    calc (blks.length : ℝ) * (2 * B' * Real.log (d : ℝ) * (ℓ : ℝ))
        ≤ (M * (d : ℝ) * (G.edgeSet.ncard : ℝ) / (ρ * (ℓ : ℝ) ^ 2)) *
            (2 * B' * Real.log (d : ℝ) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = 2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ * (ℓ : ℝ)) := by
          field_simp [hρ.ne', hℓ_rpos.ne']
  have hblocks1_card := hblocks_len_bound ℓ₁ ρ₁ blocks₁ hP.hL1_pos (by norm_num)
    (fun blk hb => ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hJH (SimpleGraph.mem_edgeFinset.mp ((hblk1_edges blk hb).1 he))),
      (hblk1_edges blk hb).2⟩) hpw1
  have hblocks2_card := hblocks_len_bound ℓ₂ ρ₂ blocks₂ hP.hL2_pos hρ₂_pos
    (fun blk hb => ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono (hJmid_le.trans hJH)
        (SimpleGraph.mem_edgeFinset.mp ((hblk2_edges blk hb).1 he))),
      (hblk2_edges blk hb).2⟩) hpw2
  have hcap_bound :
      2 * p_blk *
        (2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)) +
         2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ₂ * (ℓ₂ : ℝ))) ≤
        (G.edgeSet.ncard : ℝ) / 16 := by
    have hfac : 2 * p_blk *
        (2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ₁ * (ℓ₁ : ℝ)) +
         2 * B' * Real.log (d : ℝ) * (M * (d : ℝ) * (G.edgeSet.ncard : ℝ)) / (ρ₂ * (ℓ₂ : ℝ))) =
        (4 * B' * M * p_blk * Real.log (d : ℝ) * (d : ℝ) *
          (1 / (ρ₁ * (ℓ₁ : ℝ)) + 1 / (ρ₂ * (ℓ₂ : ℝ)))) * (G.edgeSet.ncard : ℝ) := by ring
    rw [hfac]
    have hm := mul_le_mul_of_nonneg_right hP.hcap_d (Nat.cast_nonneg (α := ℝ) G.edgeSet.ncard)
    dsimp only [p_blk, ρ₁, ρ₂, ℓ₁, ℓ₂]
    linarith only [hm]
  have hprob_exp : 16 * (b : ℝ) * Real.log (D : ℝ) ≤ p_blk * (θ * (f : ℝ) / 2) := by
    have hf_eq : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_bd
    have hth_ne : θ ≠ 0 := hP.hTheta_pos.ne'
    dsimp only [p_blk, incPblk]
    rw [hf_eq]
    have heq : 32 * Real.log (D : ℝ) / (θ * (d : ℝ)) * (θ * ((b : ℝ) * (d : ℝ)) / 2) =
        16 * (b : ℝ) * Real.log (D : ℝ) := by field_simp [hd_rpos.ne', hth_ne]; ring
    linarith only [heq]
  have hlogD_ge1 : (1 : ℝ) ≤ Real.log (D : ℝ) := by
    have hD12 : (12 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hP.hD_ge12
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 1)
          (by linarith only [hD12, Real.exp_one_lt_d9])
  have hcount_blk : ((f * ℓ₂ ^ 2 * (2 * D ^ (Cstar.card - 2)) : ℕ) : ℝ) ≤
      Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)) := by
    have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hP.hD_pos
    have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by have := hP.hD_ge12; omega : 2 ≤ D)
    have hDk : (D : ℝ) ^ (Cstar.card - 2) ≤ (D : ℝ) ^ (2 * b) :=
      pow_le_pow_right₀ (by linarith only [hD_ge2]) (by omega)
    have hb_le_Db : (b : ℝ) ≤ (D : ℝ) ^ b := by
      have h1 : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hD_ge2 b)
    have h2fL2 : 2 * (f : ℝ) * ((ℓ₂ : ℝ) ^ 2) ≤ (D : ℝ) ^ (2 * b) := by
      have hf_eq : (f : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast hf_bd
      have hD_le_Db : (D : ℝ) ≤ (D : ℝ) ^ b := by
        calc (D : ℝ) = (D : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (D : ℝ) ^ b := pow_le_pow_right₀ (by linarith only [hD_ge2]) hb_pos
      calc 2 * (f : ℝ) * ((ℓ₂ : ℝ) ^ 2) = (b : ℝ) * (2 * (d : ℝ) * ((ℓ₂ : ℝ) ^ 2)) := by
            rw [hf_eq]; ring
        _ ≤ (D : ℝ) ^ b * (D : ℝ) :=
            mul_le_mul hb_le_Db hP.hblk_poly (by positivity) (by positivity)
        _ ≤ (D : ℝ) ^ b * (D : ℝ) ^ b := mul_le_mul_of_nonneg_left hD_le_Db (by positivity)
        _ = (D : ℝ) ^ (2 * b) := by rw [← pow_add, two_mul]
    have hpow_exp : (D : ℝ) ^ (4 * b) = Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hD_rpos]
      rw [← Real.exp_nat_mul]
      push_cast; ring_nf
    rw [← hpow_exp]
    push_cast
    calc (f : ℝ) * (ℓ₂ : ℝ) ^ 2 * (2 * (D : ℝ) ^ (Cstar.card - 2))
        = (2 * (f : ℝ) * (ℓ₂ : ℝ) ^ 2) * (D : ℝ) ^ (Cstar.card - 2) := by ring
      _ ≤ (D : ℝ) ^ (2 * b) * (D : ℝ) ^ (2 * b) :=
          mul_le_mul h2fL2 hDk (by positivity) (by positivity)
      _ = (D : ℝ) ^ (4 * b) := by rw [← pow_add]; congr 1; omega
  have hq_half : Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ)) ≤ 1 / 4 := by
    have h1 : Real.log 4 ≤ 4 * (b : ℝ) * Real.log (D : ℝ) := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        have h2 : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 2
        calc Real.log 4 ≤ Real.log ((Real.exp 1) ^ 2) := Real.log_le_log (by norm_num) (h4.trans h2)
          _ = 2 := by rw [Real.log_pow, Real.log_exp]; norm_num
      nlinarith only [hb1, hlogD_ge1, hlog4]
    calc Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ))
        ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hdep_exp : 2 * (f : ℝ) * Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ)) ≤ 1 := by
    have h2f_le : 2 * (f : ℝ) ≤ Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (ℓ₂ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hP.hL2_pos)
      have h2 : (1 : ℝ) ≤ (D : ℝ) ^ (Cstar.card - 2) := one_le_pow₀ (by exact_mod_cast hP.hD_pos)
      have h12 : (1 : ℝ) ≤ (ℓ₂ : ℝ) ^ 2 * (D : ℝ) ^ (Cstar.card - 2) := by nlinarith only [h1, h2]
      have h3 : 2 * (f : ℝ) ≤ ((f * ℓ₂ ^ 2 * (2 * D ^ (Cstar.card - 2)) : ℕ) : ℝ) := by
        push_cast
        have hm := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 * (f : ℝ) by positivity)
        linarith only [hm]
      exact h3.trans hcount_blk
    have hneg : Real.exp (-4 * (b : ℝ) * Real.log (D : ℝ)) =
        (Real.exp (4 * (b : ℝ) * Real.log (D : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h2f_le
  have h8b : 1 ≤ 8 * (b : ℝ) * Real.log (D : ℝ) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith only [hb1, hlogD_ge1]
  exact block_rich_lll_avoidance (inducedFin G Cstar) hCs_conn hCs_f J₁ hJ₁D blocks₁ blocks₂
    hblk1_sz hblk2_sz hdisj_all hblocks1_card hblocks2_card hP.hPblk_pos hP.hPblk_le1
    (by linarith only [hB'1]) (by linarith only [hP.hL1]) hcap_bound hprob_exp hcount_blk
    hq_half hdep_exp h8b

private lemma inc_intersection_lll_step
    (A B' M τ K : ℝ) (d₀_prop d N kC b k eG : ℕ)
    (hM : 1 ≤ M) (hP : IncParamBounds A B' M τ K d₀_prop d)
    (hN : 0 < N) (hkC : kC = k)
    (F : SimpleGraph (Fin kC)) [DecidableRel F.Adj]
    (FL FR : Finset (Fin kC))
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (High Low : Finset (Fin N))
    (hFD : ∀ x, F.degree x ≤ incD A M d) (hJ₀D : ∀ x, J₀.degree x ≤ incD A M d)
    (hJ₁D : ∀ x, J₁.degree x ≤ incD A M d) (hJ₀_low_deg : ∀ y ∈ Low, J₀.degree y ≤ incDR M d)
    (hFR_card : FR.card = b)
    (hnodense2 : ∀ A ⊆ High, A.card = incL2 d → ∀ B ⊆ Low, B.card = incL2 d →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) <
        (d : ℝ) ^ (-(1 : ℝ) / 8) * ((incL2 d : ℝ) ^ 2))
    (hsum_low_deg : (∑ x ∈ Low, (High.filter (J₀.Adj x)).card : ℝ) ≤
      2 * M * (d : ℝ) * (eG : ℝ))
    (hb_pos : 0 < b) (hd_le_b : d ≤ b) (hk_pos : 0 < k) (hk_le_2b : k ≤ 2 * b) :
    let z_max := Nat.ceil (6 * (k : ℝ) * incPs A M d)
    let u := Nat.ceil (2 * incTheta d * (b : ℝ) / incEps d)
    ((z_max : ℝ) + (b : ℝ) / 32 + (u : ℝ) + (b : ℝ) / 8 ≤ (b : ℝ) / 2) ∧
    ∃ ω₂ : Fin 32 × { S // S ∈ starVarSet J₀ High Low (incT M d) (incL2 d) (incT_exp A) } → Bool,
      (∀ σ : SeedCfg kC N, IsValidSeed F J₁ z_max σ →
        let M_dom := (maxRoleMatching hN F FL FR J₀ High Low d (incL1 d) (incS d) (incPs A M d)
          (incEps d) (incT M d) σ).1
        (b : ℝ) / 2 ≤ (M_dom.card : ℝ) →
        ∃ S ⊆ M_dom, u < S.card ∧
          ∀ v ∈ S, FullyBlocked J₀ High Low (incT M d) ω₂
            (candList F FL J₀ High Low (incEps d) σ v)) ∧
      (∑ p : Fin 32 × { S // S ∈ starVarSet J₀ High Low (incT M d) (incL2 d) (incT_exp A) },
        if ω₂ p = true then
          (d : ℝ) * ((starTarget J₀ High Low (incT M d) p.2.1).card : ℝ)
        else 0) ≤ (eG : ℝ) / 16 := by
  intro z_max u
  let D := incD A M d
  let D_R := incDR M d
  let ℓ₁ := incL1 d
  let ℓ₂ := incL2 d
  let q := ℓ₂
  let t := incT_exp A
  let h : ℕ := 32
  let ρ₂ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 8)
  let θ := incTheta d
  let ε := incEps d
  let s := incS d
  let T := incT M d
  let T' := incT' M d
  let p_s := incPs A M d
  let p_int := incPint A M d
  have hd_pos : 0 < d := by have := hP.hd16; omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith only [hP.hL1]
  have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; positivity
  have hz_pos : 1 ≤ z_max := by
    have hps_pos := hP.hPs_pos
    exact Nat.ceil_pos.mpr (by positivity)
  have hth_nn : 0 ≤ 2 * θ * (b : ℝ) / ε :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP.hTheta_pos.le) hb_rpos.le) hP.hEps_pos.le
  have hu_ub : (u : ℝ) ≤ 2 * θ * (b : ℝ) / ε + 1 := (Nat.ceil_lt_add_one hth_nn).le
  have hsurv_budget : (z_max : ℝ) + (b : ℝ) / 32 + (u : ℝ) + (b : ℝ) / 8 ≤ (b : ℝ) / 2 := by
    have hz_ub : (z_max : ℝ) ≤ 12 * (b : ℝ) * p_s + 1 := by
      have h1 := (Nat.ceil_lt_add_one (a := 6 * (k : ℝ) * p_s)
        (mul_nonneg (mul_nonneg (by norm_num) hk_rpos.le) hP.hPs_pos.le)).le
      have hk2b : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_le_2b
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk2b (by norm_num : (0 : ℝ) ≤ 6))
        hP.hPs_pos.le
      linarith only [h1, hm]
    have h1b : (1 : ℝ) ≤ (b : ℝ) / 32 := by
      have h32b : (32 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans hP.hd32 hd_le_b)
      linarith only [h32b]
    have hps_b : 12 * (b : ℝ) * p_s ≤ (b : ℝ) / 16 := by
      have hm := mul_le_mul_of_nonneg_right hP.hsurv_ps hb_rpos.le
      linarith only [hm]
    have hth_b : 2 * θ * (b : ℝ) / ε ≤ (b : ℝ) / 16 := by
      have heq : 2 * θ * (b : ℝ) / ε = (2 * θ / ε) * (b : ℝ) := by ring
      have hm := mul_le_mul_of_nonneg_right hP.hsurv_th hb_rpos.le
      linarith only [heq, hm]
    linarith only [hz_ub, hu_ub, h1b, hps_b, hth_b]
  refine ⟨hsurv_budget, ?_⟩
  set α : ℝ := min (1 / 2) (p_int * (((T / 8) ^ t) / (2 * (t.factorial : ℝ))) / 2)
  have hu_le : (u : ℝ) ≤ α ^ h * ((b : ℝ) / 2) / 2 := by
    have h1_le : (1 : ℝ) ≤ (1 / (d : ℝ)) * (b : ℝ) := by
      rw [one_div, inv_mul_eq_div, one_le_div hd_rpos]; exact_mod_cast hd_le_b
    have h2 : (u : ℝ) ≤ (2 * θ / ε + 1 / (d : ℝ)) * (b : ℝ) := by
      have heq : (2 * θ / ε + 1 / (d : ℝ)) * (b : ℝ) =
          2 * θ * (b : ℝ) / ε + (1 / (d : ℝ)) * (b : ℝ) := by ring
      linarith only [hu_ub, h1_le, heq]
    have h3 : (2 * θ / ε + 1 / (d : ℝ)) * (b : ℝ) ≤
        ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) / 4) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right hP.hu_d hb_rpos.le
    have h4 : ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) / 4) * (b : ℝ) ≤ α ^ h * ((b : ℝ) / 2) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hP.halpha_lb hb_rpos.le
      linarith only [hm]
    exact h2.trans (h3.trans h4)
  set E_half : ℝ := α ^ h * ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ))
  have hE_lb : (b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) ≤ E_half := by
    have hq2_ub : ((q ^ 2 : ℕ) : ℝ) ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      push_cast
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP.hL2_ub 2
      have h2 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (d : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_rpos.le]; norm_num
      nlinarith only [h1, h2]
    have hden_ub : 32 * ((q ^ 2 : ℕ) : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) ≤
        (d : ℝ) ^ ((5 : ℝ) / 8) := by
      calc 32 * ((q ^ 2 : ℕ) : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8)
          ≤ 32 * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := by
            have hm := mul_le_mul_of_nonneg_right hq2_ub
              (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 8))
            linarith only [hm]
        _ = (d : ℝ) ^ ((1 : ℝ) / 2) * (128 * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8)) := by ring
        _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_left hP.hE_scale (by positivity)
        _ = (d : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hd_rpos]; norm_num
    have hL_neg : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) = ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 8))⁻¹ := by
      rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hL_pos.le]
    have hd_neg : (d : ℝ) ^ (-(5 : ℝ) / 8) = ((d : ℝ) ^ ((5 : ℝ) / 8))⁻¹ := by
      rw [show (-(5 : ℝ) / 8) = -((5 : ℝ) / 8) by ring, Real.rpow_neg hd_rpos.le]
    have hq2_pos : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hP.hL2_pos 2)
    have hL8_pos : (0 : ℝ) < (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hL_pos _
    have hstep : (b : ℝ) * ((d : ℝ) ^ ((5 : ℝ) / 8))⁻¹ ≤
        (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) * ((b : ℝ) / 2) / (16 * ((q ^ 2 : ℕ) : ℝ)) := by
      rw [hL_neg]
      have heq : ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 8))⁻¹ * ((b : ℝ) / 2) /
          (16 * ((q ^ 2 : ℕ) : ℝ)) =
          (b : ℝ) * (32 * ((q ^ 2 : ℕ) : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8))⁻¹ := by
        field_simp [hq2_pos.ne', hL8_pos.ne']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden_ub) hb_rpos.le
    rw [hd_neg]
    exact hstep.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP.halpha_lb (by positivity)) (by positivity))
  have hE_ge1 : 1 ≤ E_half := by
    have h1 : (d : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) = (d : ℝ) ^ ((3 : ℝ) / 8) := by
      calc (d : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((1 : ℝ) + -(5 : ℝ) / 8) := (Real.rpow_add hd_rpos _ _).symm
        _ = (d : ℝ) ^ ((3 : ℝ) / 8) := by norm_num
    have h2 : (d : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) ≤ (b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le_b) (by positivity)
    linarith only [h1, h2, hE_lb, hP.hd_e1]
  have hz_ub13 : (z_max : ℝ) ≤ 13 * (b : ℝ) * p_s := by
    have h1 := (Nat.ceil_lt_add_one (a := 6 * (k : ℝ) * p_s)
      (mul_nonneg (mul_nonneg (by norm_num) hk_rpos.le) hP.hPs_pos.le)).le
    have hk2b : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_le_2b
    have h1_le_bps : (1 : ℝ) ≤ (b : ℝ) * p_s := by
      have hlogD1_ge1 : (1 : ℝ) ≤ Real.log ((D : ℝ) + 1) := by
        have hD12 : (12 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hP.hD_ge12
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((D : ℝ) + 1) := Real.log_le_log (Real.exp_pos 1)
              (by linarith only [hD12, Real.exp_one_lt_d9])
      have hdp_s : (1 : ℝ) ≤ (d : ℝ) * p_s := by
        dsimp only [p_s, incPs]
        have heps2 : ε ^ 2 ≤ 1 := by nlinarith only [hP.hEps_pos, hP.hEps_le]
        have heps2_pos : 0 < ε ^ 2 := sq_pos_of_pos hP.hEps_pos
        rw [mul_div_assoc', one_le_div (mul_pos heps2_pos hd_rpos)]
        have hm1 : ε ^ 2 * (d : ℝ) ≤ 1 * (d : ℝ) := mul_le_mul_of_nonneg_right heps2 hd_rpos.le
        have hm2 : (d : ℝ) * 1 ≤ (d : ℝ) * (1024 * Real.log ((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlogD1_ge1]) hd_rpos.le
        linarith only [hm1, hm2]
      have hdb : (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast hd_le_b
      exact hdp_s.trans (mul_le_mul_of_nonneg_right hdb hP.hPs_pos.le)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk2b (by norm_num : (0 : ℝ) ≤ 6))
      hP.hPs_pos.le
    linarith only [h1, hm, h1_le_bps]
  have hlogb_le : Real.log (b : ℝ) ≤ ((b : ℝ) / (d : ℝ)) * Real.log (d : ℝ) :=
    log_le_ratio_mul_log hP.hexp1_le (by exact_mod_cast hd_le_b)
  have hbd_ge1 : (1 : ℝ) ≤ (b : ℝ) / (d : ℝ) :=
    (one_le_div hd_rpos).mpr (by exact_mod_cast hd_le_b)
  have hbd_pow : ((b : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((3 : ℝ) / 8) =
      (b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    calc (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ)
        = (d : ℝ) ^ ((3 : ℝ) / 8) / (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((3 : ℝ) / 8 - 1) := (Real.rpow_sub hd_rpos _ _).symm
      _ = (d : ℝ) ^ (-(5 : ℝ) / 8) := by norm_num
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hP.hL2_pos
  have hDR_rpos : (0 : ℝ) < (D_R : ℝ) := Nat.cast_pos.mpr hP.hDR_pos
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hP.hD_pos
  have hL1_rpos : (0 : ℝ) < (ℓ₁ : ℝ) := Nat.cast_pos.mpr hP.hL1_pos
  have hkC_rpos : (0 : ℝ) < (kC : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_rpos : (0 : ℝ) < (z_max : ℝ) := Nat.cast_pos.mpr hz_pos
  have hq_log_sum :
      Real.log (4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ)) ≤
        (1 / 2) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by
    have hprod_le : 4 * ((q * D_R * kC * z_max : ℕ) : ℝ) ≤
        (104 * (q : ℝ) * (D_R : ℝ)) * (b : ℝ) ^ 2 := by
      push_cast; rw [hkC]
      have hk2b : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_le_2b
      have hz13b : (z_max : ℝ) ≤ 13 * (b : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hP.hPs_le1 (show 0 ≤ 13 * (b : ℝ) by positivity)
        linarith only [hz_ub13, hm]
      have h1 : (k : ℝ) * (z_max : ℝ) ≤ (2 * (b : ℝ)) * (13 * (b : ℝ)) :=
        mul_le_mul hk2b hz13b (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (q : ℝ) * (D_R : ℝ) by positivity)
      linarith only [h2]
    have hsplit : 4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) =
        (4 * ((q * D_R * kC * z_max : ℕ) : ℝ)) * ((8 * (D : ℝ) ^ 2) ^ z_max) := by
      push_cast; ring
    rw [hsplit, Real.log_mul (by push_cast; positivity) (by positivity), Real.log_pow]
    have h1 : Real.log (4 * ((q * D_R * kC * z_max : ℕ) : ℝ)) ≤
        (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by
      calc Real.log (4 * ((q * D_R * kC * z_max : ℕ) : ℝ))
          ≤ Real.log ((104 * (q : ℝ) * (D_R : ℝ)) * (b : ℝ) ^ 2) :=
            Real.log_le_log (by push_cast; positivity) hprod_le
        _ = Real.log (104 * (q : ℝ) * (D_R : ℝ)) + 2 * Real.log (b : ℝ) := by
            rw [Real.log_mul (by positivity) (pow_pos hb_rpos 2).ne', Real.log_pow]; norm_num
        _ ≤ ((b : ℝ) / (d : ℝ)) *
              (Real.log (104 * (q : ℝ) * (D_R : ℝ)) + 2 * Real.log (d : ℝ)) := by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hP.hL2_pos
            have hDR1 : (1 : ℝ) ≤ (D_R : ℝ) := by exact_mod_cast hP.hDR_pos
            have hlog_nn : 0 ≤ Real.log (104 * (q : ℝ) * (D_R : ℝ)) :=
              Real.log_nonneg (by nlinarith only [hq1, hDR1])
            nlinarith only [hlogb_le, hbd_ge1, hlog_nn]
        _ ≤ ((b : ℝ) / (d : ℝ)) * ((1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hP.hlll_q_log (by positivity)
        _ = (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by rw [← hbd_pow]; ring
    have h2 : (z_max : ℝ) * Real.log (8 * (D : ℝ) ^ 2) ≤
        (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hP.hD_pos
      have hlog_nn : 0 ≤ Real.log (8 * (D : ℝ) ^ 2) :=
        Real.log_nonneg (by nlinarith only [hD1])
      calc (z_max : ℝ) * Real.log (8 * (D : ℝ) ^ 2)
          ≤ (13 * (b : ℝ) * p_s) * Real.log (8 * (D : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hz_ub13 hlog_nn
        _ = (b : ℝ) * (13 * p_s * Real.log (8 * (D : ℝ) ^ 2)) := by ring
        _ ≤ (b : ℝ) * ((1 / 4) * (d : ℝ) ^ (-(5 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hP.hlll_z hb_rpos.le
        _ = (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by ring
    linarith only [h1, h2]
  have hpos2 : (0 : ℝ) < 4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) := by
    push_cast; positivity
  have hlll_q :
      ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_half) ≤ 1 / 4 := by
    have hle : 4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) ≤ Real.exp E_half := by
      rw [← Real.exp_log hpos2]
      have hbd_nn : 0 ≤ (b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) :=
        mul_nonneg hb_rpos.le (Real.rpow_pos_of_pos hd_rpos _).le
      exact Real.exp_le_exp.mpr (by linarith only [hq_log_sum, hE_lb, hbd_nn])
    have hmul : 4 * (((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) *
        Real.exp (-E_half)) ≤ 1 := by
      calc 4 * (((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_half))
          = (4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ)) *
              Real.exp (-E_half) := by ring
        _ ≤ Real.exp E_half * Real.exp (-E_half) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith only [hmul]
  have hlll_dep :
      2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) *
        (((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_half)) ≤
        E_half := by
    have hdep_log : Real.log (2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ)) ≤
        (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by
      have heq : 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) =
          (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) * (b : ℝ) := by
        dsimp only [h]; push_cast; ring
      rw [heq, Real.log_mul (by positivity) hb_rpos.ne']
      have hL1_1 : (1 : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast hP.hL1_pos
      have hDR_t : (1 : ℝ) ≤ (D_R : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast hP.hDR_pos)
      have hlog_nn : 0 ≤ Real.log (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) :=
        Real.log_nonneg (by nlinarith only [hL1_1, hDR_t])
      calc Real.log (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) + Real.log (b : ℝ)
          ≤ ((b : ℝ) / (d : ℝ)) *
              (Real.log (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) + Real.log (d : ℝ)) := by
            have hm1 : Real.log (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) ≤
                ((b : ℝ) / (d : ℝ)) * Real.log (2 * 32 * (ℓ₁ : ℝ) * (D_R : ℝ) ^ t) := by
              simpa using mul_le_mul_of_nonneg_right hbd_ge1 hlog_nn
            rw [mul_add]; exact add_le_add hm1 hlogb_le
        _ ≤ ((b : ℝ) / (d : ℝ)) * ((1 / 4) * (d : ℝ) ^ ((3 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hP.hlll_dep_log (by positivity)
        _ = (1 / 4) * ((b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8)) := by rw [← hbd_pow]; ring
    have hpos1 : (0 : ℝ) < 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) := by
      dsimp only [h]; push_cast; positivity
    have hprod_le : (2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ)) *
        ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) ≤ Real.exp E_half := by
      have h1 : (2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ)) *
          (4 * ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ)) ≤
          Real.exp E_half := by
        rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, ← Real.exp_add]
        have hpos_bd : 0 ≤ (b : ℝ) * (d : ℝ) ^ (-(5 : ℝ) / 8) := by positivity
        exact Real.exp_le_exp.mpr (by linarith only [hdep_log, hq_log_sum, hE_lb, hpos_bd])
      nlinarith only [h1, hpos1, hpos2]
    have hle1 : 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) *
        (((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_half)) ≤
        1 := by
      calc 2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ) *
            (((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ) * Real.exp (-E_half))
          = ((2 * ((h * b * ℓ₁ * D_R ^ t : ℕ) : ℝ)) *
              ((q * D_R * kC * z_max * (8 * D ^ 2) ^ z_max : ℕ) : ℝ)) *
              Real.exp (-E_half) := by ring
        _ ≤ Real.exp E_half * Real.exp (-E_half) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    exact hle1.trans hE_ge1
  have hcost_bound :
      2 * (h : ℝ) * p_int * (d : ℝ) * (2 * M * (d : ℝ) * (eG : ℝ) / T) *
        (D_R : ℝ) ^ t ≤ (eG : ℝ) / 16 := by
    dsimp only [p_int, incPint, h]
    have hTne : T ≠ 0 := hP.hT_pos.ne'
    have hMne : M ≠ 0 := by linarith only [hM]
    have hval : 2 * (32 : ℝ) * ((1 / 64) * T / (32 * M * (d : ℝ) ^ 2 * (D_R : ℝ) ^ t)) *
        (d : ℝ) * (2 * M * (d : ℝ) * (eG : ℝ) / T) * (D_R : ℝ) ^ t = (eG : ℝ) / 16 := by
      field_simp [hTne, hDR_rpos.ne', hMne, hd_rpos.ne']; ring
    linarith only [hval]
  exact intersection_lll_avoidance hN F FL FR J₀ J₁ High Low hFD hJ₀D hJ₁D hJ₀_low_deg hFR_card
    hnodense2 hsum_low_deg (by omega) hb_pos hP.hD_pos hP.hDR_pos hP.hS_ge2 hP.hL2_pos
    (Nat.succ_le_succ (Nat.zero_le _)) (by norm_num) hz_pos hP.hT_pos (by linarith only [hP.hT_le])
    hP.hT_t hP.hT'0 hP.hT'T hP.hT'q hρ₂_pos.le hP.hT'rho hP.hPs_pos
    (show incEps d < 1 / 4 by linarith only [hP.hEps_le])
    hP.hPint_pos hP.hPint_le1 hP.hTheta_half
    (by simpa [Nat.cast_mul, incT_exp] using hP.hbad_small) hP.hgamma_pow hu_le hlll_q hlll_dep
    hcost_bound

open scoped Classical in
/-- **Theorem 8.1** (Incidence targets of exact right degree):
For any constants `A ≥ 1`, `B > 0`, `M ≥ 1`, `τ > 0`, and sufficiently large `d`, every bipartite
graph `G = (L ∪ R, E)` with exact right degree `d`, left minimum degree at least `d (log d)^τ`,
maximum degree at most `d^A`, and small-set sparsity `e_G(U) ≤ B log d |U|` for `|U| ≤ d` satisfies
`R̂(G) > M d e(G)`, parameterized by Proposition 6.2 (`hprop62`). -/
theorem incidence_exact_right_degree_sizeRamsey
    (hprop62 :
      ∀ A M B : ℝ, 1 ≤ A → 1 ≤ M → 1 ≤ B →
        ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 16 ≤ d₀ ∧
          ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            d₀ ≤ d → 0 < n →
            (∀ v : Fin n, d ≤ G.degree v) →
            (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
            (∀ U : Finset (Fin n),
              (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) →
              ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
            (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) →
            ∃ (k a : ℕ) (𝒞 : Finset (Finset (Fin n))),
              (∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
                (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
                C.card = k ∧ (inducedFin G C).edgeSet.ncard = a) ∧
              (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
                IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂)) ∧
              Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
                Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (𝒞.card : ℝ))
    (A B M τ : ℝ) (hA : 1 ≤ A) (_hB : 0 < B) (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (L R : Finset (Fin n)),
        d₀ ≤ d → 0 < n →
        Disjoint L R → L ∪ R = Finset.univ →
        (∀ u v : Fin n, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) →
        (∀ r ∈ R, G.degree r = d) →
        (∀ l ∈ L, (d : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (G.degree l : ℝ)) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ A) →
        (∀ U : Finset (Fin n), U.card ≤ d →
          ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  let B' : ℝ := max 1 B
  have hB'1 : 1 ≤ B' := le_max_left 1 B
  have hBB' : B ≤ B' := le_max_right 1 B
  rcases hprop62 A M B' hA hM hB'1 with ⟨K, hK, d₀_prop, hd₀_prop, hprop⟩
  rcases Filter.eventually_atTop.mp (eventually_sec_params A B' M τ K d₀_prop hA hB'1 hM hτ hK)
    with ⟨d₀_raw, hd₀_raw⟩
  refine ⟨max 16 d₀_raw, le_max_left _ _, ?_⟩
  intro d n G _ L R hd_ge hn hdisjLR hLR hbip hRdeg hLdeg hmaxDeg hsparse
  have hP : IncParamBounds A B' M τ K d₀_prop d :=
    hd₀_raw d (le_trans (le_max_right 16 d₀_raw) hd_ge)
  by_contra hnot_gt
  push Not at hnot_gt
  -- Step 1: Verify hypotheses of Proposition 6.2 (`hprop62`)
  have hminDeg : ∀ v : Fin n, d ≤ G.degree v := by
    intro v
    have hv : v ∈ L ∪ R := by rw [hLR]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvL | hvR
    · have h1 : (d : ℝ) ≤ (d : ℝ) * (Real.log (d : ℝ)) ^ τ := by
        have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith [hP.hLtau]
      have h2 : (d : ℝ) ≤ (G.degree v : ℝ) := h1.trans (hLdeg v hvL)
      exact_mod_cast h2
    · exact (hRdeg v hvR).symm.le
  have hsparse' : ∀ U : Finset (Fin n), U.card ≤ d →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B' * Real.log (d : ℝ) * (U.card : ℝ) := by
    intro U hU
    calc ((inducedFin G U).edgeSet.ncard : ℝ)
        ≤ B * Real.log (d : ℝ) * (U.card : ℝ) := hsparse U hU
      _ ≤ B' * Real.log (d : ℝ) * (U.card : ℝ) := by
          have hnn : 0 ≤ Real.log (d : ℝ) * (U.card : ℝ) := by
            have := hP.hL1; positivity
          nlinarith
  have hsparse62 : ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B' * Real.log (d : ℝ) * (U.card : ℝ) := by
    intro U hU
    have hUd : U.card ≤ d := by exact_mod_cast (hU.trans hP.hceil6_le)
    exact hsparse' U hUd
  rcases hprop d n G hP.hd_prop hn hminDeg hmaxDeg hsparse62 hnot_gt with
    ⟨k, f, 𝒞, h𝒞, h𝒞_noniso, h𝒞_card⟩
  have h𝒞_ne : 𝒞.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (𝒞.card : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h𝒞_card
    exact_mod_cast this
  -- Extract component statistics (a, b, f = b*d, a + b = k, b ≥ d)
  obtain ⟨C₀, hC₀⟩ := h𝒞_ne
  rcases h𝒞 C₀ hC₀ with ⟨hC₀ne, _, hC₀cl, hC₀k, hC₀f⟩
  have hstats := bipartite_comp_stats hdisjLR hLR hbip hRdeg hLdeg hP.hd16 hP.hLtau hC₀ne hC₀cl
  rcases hstats with ⟨hFLR_disj, hFLR_un, _, _, hf_bd0, hab_tau, ha1, hd_le_b, ha_le_b, _⟩
  let FL₀ := Finset.univ.filter (fun u : Fin C₀.card => C₀.orderEmbOfFin rfl u ∈ L)
  let FR₀ := Finset.univ.filter (fun u : Fin C₀.card => C₀.orderEmbOfFin rfl u ∈ R)
  let a : ℕ := FL₀.card
  let b : ℕ := FR₀.card
  change 1 ≤ a at ha1
  change d ≤ b at hd_le_b
  change a ≤ b at ha_le_b
  change (a : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (b : ℝ) at hab_tau
  have hka : a + b = k := by
    have h1 : FL₀.card + FR₀.card = (FL₀ ∪ FR₀).card :=
      (Finset.card_union_of_disjoint hFLR_disj).symm
    rw [hFLR_un, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans hC₀k
  have hd_pos : 0 < d := by have := hP.hd16; omega
  have hf_bd : f = b * d := by rw [← hC₀f]; exact hf_bd0
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hk_pos : 0 < k := by omega
  have hf_pos : 0 < f := by rw [hf_bd]; exact Nat.mul_pos hb_pos hd_pos
  have hak : a ≤ k := by omega
  have hbk : b ≤ k := by omega
  have hk_le_2b : k ≤ 2 * b := by omega
  have heG_pos : 0 < G.edgeSet.ncard := by
    have h2e : 2 * G.edgeSet.ncard = ∑ v : Fin n, G.degree v :=
      two_mul_edgeSet_ncard_eq_sum_degree G
    have hv0 : d ≤ ∑ v : Fin n, G.degree v :=
      (hminDeg ⟨0, hn⟩).trans (Finset.single_le_sum (f := fun v : Fin n => G.degree v)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    omega
  -- Step 2: Minimum size-Ramsey host graph H and degree-pruned hierarchy H', High, Low, J, J₀
  rcases exists_min_sizeRamsey_host G with ⟨N, H, hH_edges, hRamsey⟩
  have hm_le : (H.edgeSet.ncard : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
    rw [hH_edges]; exact hnot_gt
  have hN : 0 < N := by
    rcases hRamsey ⊥ bot_le with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
    · exact Fin.pos (ψ ⟨0, hn⟩)
    · exact Fin.pos (ψ ⟨0, hn⟩)
  let D : ℕ := incD A M d
  let D_R : ℕ := incDR M d
  let ℓ₁ : ℕ := incL1 d
  let ℓ₂ : ℕ := incL2 d
  let q : ℕ := ℓ₂
  let t : ℕ := incT_exp A
  let h : ℕ := 32
  let ρ₁ : ℝ := 1 / 4
  let ρ₂ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 8)
  let θ : ℝ := incTheta d
  let ε : ℝ := incEps d
  let s : ℕ := incS d
  let T : ℝ := incT M d
  let T' : ℝ := incT' M d
  let p_blk : ℝ := incPblk A M d
  let p_s : ℝ := incPs A M d
  let p_int : ℝ := incPint A M d
  let j : ℕ := Nat.floor (θ * (f : ℝ) / 6)
  let z_max : ℕ := Nat.ceil (6 * (k : ℝ) * p_s)
  let u : ℕ := Nat.ceil (2 * θ * (b : ℝ) / ε)
  let V_big : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => D < H.degree x)
  let E₁ : Finset (Sym2 (Fin N)) := H.edgeFinset.filter (fun e => ∃ x ∈ V_big, x ∈ e)
  let H' : SimpleGraph (Fin N) := deleteEdges H E₁
  have hH'H : H' ≤ H := deleteEdges_le H E₁
  have hH'_deg : ∀ x : Fin N, H'.degree x ≤ D := by
    intro x
    by_cases hx : x ∈ V_big
    · have hemp : H'.neighborFinset x = ∅ := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hadj
        exact hadj.2 (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hadj.1, x, hx, Sym2.mem_mk_left x y⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]
      exact Nat.zero_le D
    · have hle : H.degree x ≤ D := le_of_not_gt (fun hgt => hx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hgt⟩))
      exact (Finset.card_le_card fun y hy =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hH'H ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans hle
  let High : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => D_R < H'.degree x)
  let Low : Finset (Fin N) := Finset.univ \ High
  have hdisjHL : Disjoint High Low := Finset.disjoint_sdiff
  have hHL : High ∪ Low = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ High)
  let E₂ : Finset (Sym2 (Fin N)) := H'.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ High)
  let J : SimpleGraph (Fin N) := deleteEdges H' E₂
  have hJH' : J ≤ H' := deleteEdges_le H' E₂
  have hJH : J ≤ H := hJH'.trans hH'H
  have hJ_deg : ∀ x : Fin N, J.degree x ≤ D := fun x =>
    (Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJH' ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans (hH'_deg x)
  have hlow_deg : ∀ x ∈ Low, J.degree x ≤ D_R := by
    intro x hx
    have hnotH : x ∉ High := (Finset.mem_sdiff.mp hx).2
    have hH'le : H'.degree x ≤ D_R :=
      le_of_not_gt fun hgt => hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    exact (Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJH' ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans hH'le
  have hJ_low_end : ∀ x y : Fin N, J.Adj x y → x ∈ Low ∨ y ∈ Low := by
    intro x y hadj
    by_contra hnot
    push Not at hnot
    have hxH : x ∈ High := by
      by_contra h; exact hnot.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hyH : y ∈ High := by
      by_contra h; exact hnot.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    exact hadj.2 (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj.1,
      fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hxH, hyH]⟩)
  -- Step 3: Two-stage greedy rectangle extraction on J
  rcases greedy_extract_blocks High Low hdisjHL ℓ₁ hP.hL1_pos ρ₁ (by norm_num)
      J.edgeFinset.card J rfl with
    ⟨blocks₁, J_mid, _, hJmid_le, hblk1_spec, hpw1, hJ_mid_decomp, hJmid_disj, hnodense1_mid⟩
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; positivity
  rcases greedy_extract_blocks High Low hdisjHL ℓ₂ hP.hL2_pos ρ₂ hρ₂_pos
      J_mid.edgeFinset.card J_mid rfl with
    ⟨blocks₂, J₀, _, hJ₀_le_mid, hblk2_spec, hpw2, hJmid_J0_decomp, hJ₀_disj2, hnodense2⟩
  have hJ₀J : J₀ ≤ J := hJ₀_le_mid.trans hJmid_le
  have hnodense1 : ∀ A ⊆ High, A.card = ℓ₁ → ∀ B ⊆ Low, B.card = ℓ₁ →
      ((∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card : ℕ) : ℝ) < ρ₁ * ((ℓ₁ : ℝ) ^ 2) := by
    intro A hA hAc B hB hBc
    have hle : ∑ y ∈ B, (A.filter (fun x => J₀.Adj x y)).card ≤
        ∑ y ∈ B, (A.filter (fun x => J_mid.Adj x y)).card :=
      Finset.sum_le_sum fun y _ => Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hJ₀_le_mid (Finset.mem_filter.mp hx).2⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hnodense1_mid A hA hAc B hB hBc)
  have hpw_all : (blocks₁ ++ blocks₂).Pairwise fun b₁ b₂ => Disjoint b₁.edges b₂.edges := by
    rw [List.pairwise_append]
    refine ⟨hpw1, hpw2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
    rw [Finset.disjoint_left]
    intro e he1 he2
    have he_mid : e ∈ J_mid.edgeFinset := (hblk2_spec b₂ hb₂).2.2.2.2.1 he2
    induction e using Sym2.ind with | _ x y =>
      exact hJmid_disj x y (SimpleGraph.mem_edgeFinset.mp he_mid) b₁ hb₁ he1
  have hblk_edges_le : ∀ (ℓ : ℕ) (blk : RectBlock N),
      blk.A.card = ℓ → blk.B.card = ℓ →
      (∀ e ∈ blk.edges, ∃ a ∈ blk.A, ∃ c ∈ blk.B, e = s(a, c)) → blk.edges.card ≤ ℓ ^ 2 := by
    intro ℓ blk hAc hBc hEd
    have hsub : blk.edges ⊆ (blk.A ×ˢ blk.B).image (fun p => s(p.1, p.2)) := by
      intro e he
      rcases hEd e he with ⟨a₀, ha₀, c₀, hc₀, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₀, c₀), Finset.mem_product.mpr ⟨ha₀, hc₀⟩, rfl⟩
    calc blk.edges.card ≤ ((blk.A ×ˢ blk.B).image fun p => s(p.1, p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (blk.A ×ˢ blk.B).card := Finset.card_image_le
      _ = ℓ * ℓ := by rw [Finset.card_product, hAc, hBc]
      _ = ℓ ^ 2 := (sq ℓ).symm
  have hblk1_sz : ∀ blk ∈ blocks₁, blk.edges.card ≤ ℓ₂ ^ 2 := fun blk hb =>
    (hblk_edges_le ℓ₁ blk (hblk1_spec blk hb).2.2.1 (hblk1_spec blk hb).2.2.2.1
      (hblk1_spec blk hb).2.2.2.2.2.1).trans (Nat.pow_le_pow_left hP.hL1_le_L2 2)
  have hblk2_sz : ∀ blk ∈ blocks₂, blk.edges.card ≤ ℓ₂ ^ 2 := fun blk hb =>
    hblk_edges_le ℓ₂ blk (hblk2_spec blk hb).2.2.1 (hblk2_spec blk hb).2.2.2.1
      (hblk2_spec blk hb).2.2.2.2.2.1
  have hblk_all_sz : ∀ blk ∈ blocks₁ ++ blocks₂, blk.edges.card ≤ ℓ₂ ^ 2 := fun blk hb => by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hblk1_sz blk h1
    · exact hblk2_sz blk h2
  -- Step 4: Verify strip bounds & apply `exists_good_component_and_badSupp`
  rcases inc_strip_num_bound A B' M τ K d₀_prop d a b k f 𝒞.card hM hτ hP
      ha_pos hb_pos hk_pos hf_pos hbk hk_le_2b hf_bd hab_tau h𝒞_card with
    ⟨hj_pos, h3j_le, h2j_lt, hstrip_num⟩
  rcases exists_good_component_and_badSupp G L R hdisjLR hLR hbip hRdeg hLdeg hP.hd16 hP.hLtau
      H J J₀ hJH hJ₀J High Low hdisjHL hJ_deg hlow_deg hJ_low_end (blocks₁ ++ blocks₂) hpw_all
      hblk_all_sz (by linarith) hP.hDR_pos ha_pos hk_pos hf_pos hj_pos h2j_lt hP.hL2_pos hak
      hf_bd hka h3j_le hP.hT_pos hP.hT_le hm_le 𝒞 ⟨C₀, hC₀⟩ h𝒞 h𝒞_noniso hstrip_num with
    ⟨Cstar, hCstar_mem, hbadSupp_card⟩
  rcases h𝒞 Cstar hCstar_mem with ⟨hCs_ne, hCs_conn, hCs_cl, hCs_k, hCs_f⟩
  let badSupp : Finset (Sym2 (Fin N)) :=
    J.edgeFinset.filter (fun e₀ =>
      ∃ φ : (inducedFin G Cstar).Copy J,
        IsAnyStripBad G L R J J₀ High Low (blocks₁ ++ blocks₂) d b f s θ T Cstar φ ∧
        e₀ ∈ copyEdges φ)
  let J₁ : SimpleGraph (Fin N) := deleteEdges J badSupp
  have hJ₁J : J₁ ≤ J := deleteEdges_le J badSupp
  have hJ₁D : ∀ x : Fin N, J₁.degree x ≤ D := fun x =>
    (Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJ₁J ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans (hJ_deg x)
  -- Step 5: Block-rich LLL (`ω₁`)
  rcases inc_block_rich_lll_step A B' M τ K d₀_prop d n N b k f hB'1 hM hP G Cstar
      hCs_conn hCs_k hCs_f hb_pos hk_le_2b hf_bd H J J_mid J₁ hJH hJmid_le hJ₁D hm_le
      blocks₁ blocks₂
      (fun blk hb => ⟨(hblk1_spec blk hb).2.2.2.2.1, (hblk1_spec blk hb).2.2.2.2.2.2⟩)
      (fun blk hb => ⟨(hblk2_spec blk hb).2.2.2.2.1, (hblk2_spec blk hb).2.2.2.2.2.2⟩)
      hblk1_sz hblk2_sz hpw1 hpw2 hpw_all with
    ⟨ω₁, hω₁_avoid, hω₁_cap⟩
  -- Step 6: Intersection LLL (`ω₂`)
  let F := inducedFin G Cstar
  let FL := Finset.univ.filter (fun v : Fin Cstar.card => Cstar.orderEmbOfFin rfl v ∈ L)
  let FR := Finset.univ.filter (fun v : Fin Cstar.card => Cstar.orderEmbOfFin rfl v ∈ R)
  have hFR_card : FR.card = b := by
    have hstats_s := bipartite_comp_stats hdisjLR hLR hbip hRdeg hLdeg hP.hd16 hP.hLtau
      hCs_ne hCs_cl
    have h1 : FR.card * d = f := by rw [← hCs_f]; exact hstats_s.2.2.2.2.1.symm
    rw [hf_bd] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h1
  have hFmin_deg : ∀ v : Fin Cstar.card, d ≤ F.degree v := by
    intro v
    rw [inducedFin_degree_eq]
    have hfilt : Cstar.filter (G.Adj (Cstar.orderEmbOfFin rfl v)) =
        G.neighborFinset (Cstar.orderEmbOfFin rfl v) := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hCs_cl _ (Finset.orderEmbOfFin_mem Cstar rfl v) w h, h⟩⟩
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    exact hminDeg _
  have hFD : ∀ x : Fin Cstar.card, F.degree x ≤ D := by
    intro x
    have hle1 : F.degree x ≤ G.degree (Cstar.orderEmbOfFin rfl x) := by
      rw [inducedFin_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
    have hle2 : (G.degree (Cstar.orderEmbOfFin rfl x) : ℝ) ≤ (D : ℝ) :=
      (hmaxDeg _).trans hP.hdA_le_D
    exact hle1.trans (by exact_mod_cast hle2)
  have hJ₀D : ∀ x : Fin N, J₀.degree x ≤ D := fun x =>
    (Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJ₀J ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))).trans (hJ_deg x)
  have hJ₀_low_deg : ∀ y ∈ Low, J₀.degree y ≤ D_R := fun y hy =>
    (Finset.card_le_card fun x hx =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hJ₀J ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))).trans (hlow_deg y hy)
  have hsum_low_deg :
      (∑ x ∈ Low, (High.filter (J₀.Adj x)).card : ℝ) ≤
        2 * M * (d : ℝ) * (G.edgeSet.ncard : ℝ) := by
    have hnat : ∑ x ∈ Low, (High.filter (J₀.Adj x)).card ≤ 2 * H.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree H]
      calc ∑ x ∈ Low, (High.filter (J₀.Adj x)).card
          ≤ ∑ x ∈ Low, H.degree x := Finset.sum_le_sum fun x _ => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun y hy =>
              (SimpleGraph.mem_neighborFinset _ _ _).mpr
                (hJH (hJ₀J (Finset.mem_filter.mp hy).2))
        _ ≤ ∑ x : Fin N, H.degree x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hnat_r : (∑ x ∈ Low, ((High.filter (J₀.Adj x)).card : ℝ)) ≤
        2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hnat
    linarith only [hnat_r, hm_le]
  rcases inc_intersection_lll_step A B' M τ K d₀_prop d N Cstar.card b k G.edgeSet.ncard hM hP
      hN hCs_k F FL FR J₀ J₁ High Low hFD hJ₀D hJ₁D hJ₀_low_deg hFR_card hnodense2 hsum_low_deg
      hb_pos hd_le_b hk_pos hk_le_2b with
    ⟨hsurv_budget, ω₂, hω₂_avoid, hω₂_cap⟩
  -- Step 7: Define the blue subgraph R_blue ≤ H and derive the Ramsey contradiction
  let ι := Fin blocks₁.length ⊕ Fin blocks₂.length
  let blkOf : ι → RectBlock N := fun i =>
    match i with | Sum.inl j => blocks₁[j.1] | Sum.inr j => blocks₂[j.1]
  let Var := { S // S ∈ starVarSet J₀ High Low T q t }
  let isBlue (x y : Fin N) : Prop :=
    H.Adj x y ∧
    (x ∈ V_big ∨ y ∈ V_big ∨
     (x ∈ High ∧ y ∈ High) ∨
     s(x, y) ∈ badSupp ∨
     (∃ i : ι, ω₁ i = true ∧ s(x, y) ∈ (blkOf i).edges) ∨
     (x ∈ High ∧ ∃ p : Fin h × Var, ω₂ p = true ∧ y ∈ starTarget J₀ High Low T p.2.1) ∨
     (y ∈ High ∧ ∃ p : Fin h × Var, ω₂ p = true ∧ x ∈ starTarget J₀ High Low T p.2.1))
  let R_blue : SimpleGraph (Fin N) :=
    { Adj := isBlue
      symm := ⟨fun x y h => by
        rcases h with ⟨hxy, hcond⟩
        refine ⟨hxy.symm, ?_⟩
        rcases hcond with h1 | h2 | ⟨h3a, h3b⟩ | h4 | h5 | h6 | h7
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl ⟨h3b, h3a⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            rcases h5 with ⟨i, hω, he⟩; exact ⟨i, hω, by rwa [Sym2.eq_swap]⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hRblue_le : R_blue ≤ H := fun _ _ h => h.1
  have hno_blue : ¬G.IsContained R_blue :=
    blue_copy_budget_contradiction G L R hbip hRdeg hmaxDeg hsparse' heG_pos H H' J₀ R_blue
      hH'H hm_le V_big High Low (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (Finset.mem_filter.mp hx).2) hP.hD_pos hP.hDR_pos hP.hD_lb hP.hDR_lb
      (by linarith) (by linarith [hP.hL1]) hd_pos hP.h2L1_le hP.h2L2_le badSupp
      hbadSupp_card blocks₁ blocks₂
      (fun b hb => ⟨(hblk1_spec b hb).2.2.1, (hblk1_spec b hb).2.2.2.1,
        (hblk1_spec b hb).2.2.2.2.2.1⟩)
      (fun b hb => ⟨(hblk2_spec b hb).2.2.1, (hblk2_spec b hb).2.2.2.1,
        (hblk2_spec b hb).2.2.2.2.2.1⟩)
      ω₁ hω₁_cap ω₂ hω₂_cap (fun _ _ h => h.2)
  have hRed_le_J₁ : H \ R_blue ≤ J₁ := by
    intro x y ⟨hHxy, hnotB⟩
    have hH'xy : H'.Adj x y := ⟨hHxy, fun he1 => by
      rcases (Finset.mem_filter.mp he1).2 with ⟨z, hzV, hze⟩
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hnotB ⟨hHxy, Or.inl hzV⟩
      · exact hnotB ⟨hHxy, Or.inr (Or.inl hzV)⟩⟩
    have hJxy : J.Adj x y := ⟨hH'xy, fun he2 => by
      have hall := (Finset.mem_filter.mp he2).2
      exact hnotB ⟨hHxy, Or.inr (Or.inr (Or.inl ⟨hall x (Sym2.mem_mk_left _ _),
        hall y (Sym2.mem_mk_right _ _)⟩))⟩⟩
    exact ⟨hJxy, fun he3 => hnotB ⟨hHxy, Or.inr (Or.inr (Or.inr (Or.inl he3)))⟩⟩
  have hJ_decomp : ∀ x y, J.Adj x y ↔ J₀.Adj x y ∨ ∃ i : ι, s(x, y) ∈ (blkOf i).edges := by
    intro x y
    rw [hJ_mid_decomp, hJmid_J0_decomp]
    constructor
    · rintro ((h0 | ⟨b₂, hb₂, he₂⟩) | ⟨b₁, hb₁, he₁⟩)
      · exact Or.inl h0
      · rcases List.getElem_of_mem hb₂ with ⟨idx, hidx, rfl⟩
        exact Or.inr ⟨Sum.inr ⟨idx, hidx⟩, he₂⟩
      · rcases List.getElem_of_mem hb₁ with ⟨idx, hidx, rfl⟩
        exact Or.inr ⟨Sum.inl ⟨idx, hidx⟩, he₁⟩
    · rintro (h0 | ⟨i, hi⟩)
      · exact Or.inl (Or.inl h0)
      · cases i with
        | inl idx => exact Or.inr ⟨blocks₁[idx.1], List.getElem_mem idx.2, hi⟩
        | inr idx => exact Or.inl (Or.inr ⟨blocks₂[idx.1], List.getElem_mem idx.2, hi⟩)
  have hJ₀_disj : ∀ x y, J₀.Adj x y → ∀ i : ι, s(x, y) ∉ (blkOf i).edges := by
    intro x y h0 i
    cases i with
    | inl idx => exact hJmid_disj x y (hJ₀_le_mid h0) blocks₁[idx.1] (List.getElem_mem idx.2)
    | inr idx => exact hJ₀_disj2 x y h0 blocks₂[idx.1] (List.getElem_mem idx.2)
  have hJ₁_no_bad : ∀ x y, J₁.Adj x y →
      ∀ φ : (inducedFin G Cstar).Copy J,
        IsAnyStripBad G L R J J₀ High Low (blocks₁ ++ blocks₂) d b f s θ T Cstar φ →
        s(x, y) ∉ copyEdges φ := by
    intro x y ⟨hJxy, hnotS⟩ φ hbad hmem
    exact hnotS (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hJxy, φ, hbad, hmem⟩)
  have hno_red : ¬G.IsContained (H \ R_blue) :=
    red_copy_contradiction G L R hdisjLR hLR hbip hRdeg Cstar hCs_ne hCs_k hCs_cl hCs_conn hCs_f
      hf_pos hN H J J₀ J₁ R_blue hRed_le_J₁ hJ₀J hJ₁J hJ_deg High Low hdisjHL hHL hJ_low_end
      hnodense1 blocks₁ blocks₂ hJ_decomp hJ₀_disj hJ₁_no_bad hP.hd16 hP.hL1_pos hP.hL1_le_d4
      hf_bd hFR_card hFmin_deg hP.hPs_pos hP.hPs_le1 hP.hEps_pos hP.hEps_le hP.h5EpsS hP.hRho1_lt
      hP.hfail_prob (Nat.le_ceil _) (Nat.le_ceil _) hsurv_budget ω₁ hω₁_avoid
      (fun i hωi x y hHxy he => ⟨hHxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hωi, he⟩))))⟩)
      ω₂ hω₂_avoid
      (fun p hωp x y hHxy hxH hyT =>
        ⟨hHxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxH, p, hωp, hyT⟩)))))⟩)
  rcases hRamsey R_blue hRblue_le with hB_cont | hR_cont
  · exact hno_blue hB_cont
  · exact hno_red hR_cont

end Erdos911Ws44
