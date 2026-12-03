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
# Section 9 Assembly for Erdős Problem #911 (`WS44`)

This module formalizes Section 9 (*Proof of the main theorem*) of Howe, Huffman, Kohlmeyer,
and Kruer, *Size Ramsey Numbers at High Average Degree*, parameterized on the exact interfaces
of Sections 3, 4, 5–6, 7, and 8, together with the final deduction of `Erdos911.erdos_911`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Classical Finset Filter SimpleGraph Erdos911
open scoped BigOperators

namespace Erdos911Ws44

/- ### Locked Shared Interfaces for Sections 3–8 -/

/-- Exact signature of `Ws44EntropyBlocks.refined_class_diversity_exists` (Prop 6.2). -/
abbrev RefinedClassDiversityHyp : Prop :=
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
            Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (𝒞.card : ℝ)

/-- Exact signature of `Ws44PolyRed.poly_degree_reduction` (Prop 3.6). -/
abbrev PolyDegreeReductionHyp : Prop :=
  (∀ B M : ℝ, 1 ≤ B → 1 ≤ M → ∃ d₀ : ℕ, 1 ≤ d₀ ∧
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      d₀ ≤ d → 0 < n → (∀ v : Fin n, d ≤ G.degree v) →
      (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
      M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)) →
  ∀ M : ℝ, 1 ≤ M → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
      M * C * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)

/-- Exact signature of `Ws44LocalSparsity.local_sparsity_reduction` (Prop 4.5). -/
abbrev LocalSparsityReductionHyp : Prop :=
  ∀ (A B M : ℝ), 1 ≤ A → 1 ≤ B → 1 ≤ M →
    ∃ (C_AB : ℝ) (d₀ : ℕ), 1 ≤ C_AB ∧ 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
        (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ) →
        ∃ (S : Finset (Fin n)),
          S.Nonempty ∧
          (G.edgeSet.ncard : ℝ) / 4 ≤ ((inducedFin G S).edgeSet.ncard : ℝ) ∧
          (∀ i : Fin S.card, d / 4 ≤ (inducedFin G S).degree i) ∧
          (∀ i : Fin S.card, ((inducedFin G S).degree i : ℝ) ≤ (d : ℝ) ^ B) ∧
          (∀ U : Finset (Fin S.card), (U.card : ℝ) ≤ ((d / 4 : ℕ) : ℝ) ^ A →
            ((inducedFin (inducedFin G S) U).edgeSet.ncard : ℝ) ≤
              C_AB * Real.log ((d / 4 : ℕ) : ℝ) * (U.card : ℝ)) ∧
          (sizeRamsey (inducedFin G S) (inducedFin G S) : ℝ) ≤
            20 * M * ((d / 4 : ℕ) : ℝ) * ((inducedFin G S).edgeSet.ncard : ℝ)

/-- The absolute exponent `κ = 10⁻⁸` from Theorem 7.1. -/
noncomputable def kappa9 : ℝ := (10 : ℝ) ^ (-(8 : ℤ))

/-- Exact signature of `Ws44NarrowDegree.narrow_degree_sizeRamsey_of_local_density` (Thm 7.1). -/
abbrev NarrowDegreeHyp : Prop :=
  RefinedClassDiversityHyp →
  ∀ (A B M : ℝ), 1 ≤ A → 1 ≤ B → 1 ≤ M →
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa9) →
        (∀ U : Finset (Fin n),
          (U.card : ℝ) ≤ 2 * (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) →
          ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)

/-- Exact signature of `Ws44Incidence.incidence_exact_right_degree_sizeRamsey` (Thm 8.1). -/
abbrev IncidenceHyp : Prop :=
  RefinedClassDiversityHyp →
  ∀ (A B M τ : ℝ), 1 ≤ A → 0 < B → 1 ≤ M → 0 < τ →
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
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)

/- ### Helper Lemmas for Section 9 -/

/-- Monotonicity of `inducedFin` edge count under subgraph `H ≤ G`. -/
private lemma inducedFin_edgeSet_ncard_mono {n : ℕ} {H G : SimpleGraph (Fin n)}
    (hle : H ≤ G) (U : Finset (Fin n)) :
    (inducedFin H U).edgeSet.ncard ≤ (inducedFin G U).edgeSet.ncard := by
  have hsub : inducedFin H U ≤ inducedFin G U := by
    intro i j hij
    rw [inducedFin_adj] at hij ⊢
    exact hle hij
  exact edgeSet_ncard_le_of_isContained (isContained_of_le hsub)

/-- Local density on `G` transfers to any subgraph `H ≤ G` and any induced subgraph
`inducedFin H S`. -/
private lemma inducedFin_inducedFin_edgeSet_ncard_le {n : ℕ} {H G : SimpleGraph (Fin n)}
    (hle : H ≤ G) (S : Finset (Fin n)) (U : Finset (Fin S.card)) :
    (inducedFin (inducedFin H S) U).edgeSet.ncard ≤
      (inducedFin G (U.image (S.orderEmbOfFin rfl))).edgeSet.ncard := by
  let emb : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  let V : Finset (Fin n) := U.image emb
  have hcard : V.card = U.card := Finset.card_image_of_injective U emb.injective
  have hisc : (inducedFin (inducedFin H S) U).IsContained (inducedFin G V) := by
    refine ⟨⟨⟨fun i => (V.orderIsoOfFin rfl).symm
        ⟨emb ((U.orderEmbOfFin rfl) i),
          Finset.mem_image_of_mem emb (U.orderEmbOfFin_mem rfl i)⟩, ?_⟩, ?_⟩⟩
    · intro i j hij
      rw [inducedFin_adj, inducedFin_adj] at hij
      rw [inducedFin_adj]
      have hval : ∀ k : Fin U.card,
          (V.orderEmbOfFin rfl) ((V.orderIsoOfFin rfl).symm
            ⟨emb ((U.orderEmbOfFin rfl) k),
              Finset.mem_image_of_mem emb (U.orderEmbOfFin_mem rfl k)⟩) =
          emb ((U.orderEmbOfFin rfl) k) := by
        intro k
        change ((V.orderIsoOfFin rfl) ((V.orderIsoOfFin rfl).symm _)).1 = _
        simp
      rw [hval i, hval j]
      exact hle hij
    · intro i j hij
      have h1 := (V.orderIsoOfFin rfl).symm.injective hij
      have h2 : emb ((U.orderEmbOfFin rfl) i) = emb ((U.orderEmbOfFin rfl) j) :=
        Subtype.mk.inj h1
      exact (U.orderEmbOfFin rfl).injective (emb.injective h2)
  exact edgeSet_ncard_le_of_isContained hisc

/-- Sum of powers of 2 at most `D` is strictly less than `2 * D` (for `D ≥ 1`), hence `≤ 2 * D`. -/
private lemma sum_pow_two_filter_le (J D : ℕ) :
    ∑ j ∈ (Finset.range J).filter (fun j => 2 ^ j ≤ D), 2 ^ j ≤ 2 * D := by
  by_cases hne : ((Finset.range J).filter (fun j => 2 ^ j ≤ D)).Nonempty
  · let S := (Finset.range J).filter (fun j => 2 ^ j ≤ D)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_le : 2 ^ m ≤ D := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.range (m + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
    have hsum : ∑ j ∈ Finset.range (m + 1), 2 ^ j = 2 ^ (m + 1) - 1 := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
    calc ∑ j ∈ S, 2 ^ j
        ≤ ∑ j ∈ Finset.range (m + 1), 2 ^ j := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ (m + 1) - 1 := hsum
      _ ≤ 2 * 2 ^ m := by rw [pow_succ']; omega
      _ ≤ 2 * D := by omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Sum of reciprocals of powers of 2 from `j₀` upward is at most `2 / 2 ^ j₀`. -/
private lemma sum_inv_pow_two_ge (J j₀ : ℕ) :
    ∑ j ∈ (Finset.range J).filter (fun j => j₀ ≤ j), ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤
      2 / ((2 ^ j₀ : ℕ) : ℝ) := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty]
    positivity
  | succ k ih =>
    by_cases hk : j₀ ≤ k
    · have hpart : (Finset.range (k + 1)).filter (fun j => j₀ ≤ j) =
          (Finset.range (k + 1 - j₀)).image (fun t => j₀ + t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hj, hge⟩
          exact ⟨j - j₀, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hpart, Finset.sum_image (fun a _ b _ h => by omega)]
      have hgeom : ∀ m : ℕ,
          ∑ t ∈ Finset.range m, ((1 : ℝ) / ((2 ^ (j₀ + t) : ℕ) : ℝ)) =
            (2 - 2 * ((1 / 2 : ℝ) ^ m)) / ((2 ^ j₀ : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have hpow : ((2 ^ (j₀ + m) : ℕ) : ℝ) = ((2 ^ j₀ : ℕ) : ℝ) * (2 : ℝ) ^ m := by
            push_cast [pow_add]; ring
          rw [hpow]
          have h2pos : ((2 ^ j₀ : ℕ) : ℝ) ≠ 0 := by positivity
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hhalf : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by
            rw [pow_succ]; ring
          have hhalf' : (1 / 2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by
            rw [one_div_pow]
          rw [hhalf, hhalf']
          field_simp
          ring
      rw [hgeom]
      have hnonneg : 0 ≤ 2 * ((1 / 2 : ℝ) ^ (k + 1 - j₀)) := by positivity
      have hpos : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · have hemp : (Finset.range (k + 1)).filter (fun j => j₀ ≤ j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]
      positivity

/-- Real power growth: for any `c > 0`, `exp (c * x) / x ^ p → ∞` — here simply:
for any `a > 0` and `B ≥ 1`, for all sufficiently large `d : ℕ`,
`Real.exp 1 * Real.exp (-a * d) * (2 * (d : ℝ) ^ (2 * B) + 1) ≤ 1`. -/
private lemma eventually_lll_exp_poly (a B : ℝ) (ha : 0 < a) (_hB : 0 ≤ B) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      Real.exp 1 * Real.exp (-(a * (d : ℝ))) * (2 * (d : ℝ) ^ (2 * B) + 1) ≤ 1 := by
  let m : ℕ := Nat.ceil (2 * B) + 1
  have hm_ge : 2 * B ≤ (m : ℝ) := by
    have := Nat.le_ceil (2 * B)
    push_cast [m]
    linarith
  have hm_pos : 0 < m := Nat.succ_pos _
  -- Use `t^m / m! ≤ exp t` for `t = a * d / 2`
  have htend : Tendsto (fun d : ℕ =>
      Real.exp 1 * Real.exp (-(a * (d : ℝ))) * (2 * (d : ℝ) ^ (2 * B) + 1)) atTop (nhds 0) := by
    have hpoly_exp : Tendsto (fun x : ℝ => x ^ m / Real.exp (a * x)) atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have hcomp := h1.comp hscale
      have hdiv : Tendsto (fun x : ℝ => (1 / a ^ m) * ((a * x) ^ m * Real.exp (-(a * x))))
          atTop (nhds ((1 / a ^ m) * 0)) := hcomp.const_mul (1 / a ^ m)
      simp only [mul_zero] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun x => ?_)
      rw [Real.exp_neg, mul_pow]
      have ha' : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
      field_simp
    have hnat : Tendsto (fun d : ℕ => ((d : ℝ) ^ m) / Real.exp (a * (d : ℝ))) atTop (nhds 0) :=
      hpoly_exp.comp tendsto_natCast_atTop_atTop
    have hbound : Tendsto (fun d : ℕ =>
        (3 * Real.exp 1) * (((d : ℝ) ^ m) / Real.exp (a * (d : ℝ)))) atTop (nhds 0) := by
      simpa using hnat.const_mul (3 * Real.exp 1)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [Real.norm_of_nonneg (by positivity)]
    have hdpow : (d : ℝ) ^ (2 * B) ≤ (d : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd1 hm_ge
    have h1pow : (1 : ℝ) ≤ (d : ℝ) ^ m := one_le_pow₀ hd1
    have h21 : 2 * (d : ℝ) ^ (2 * B) + 1 ≤ 3 * (d : ℝ) ^ m := by linarith
    rw [Real.exp_neg]
    calc Real.exp 1 * (Real.exp (a * (d : ℝ)))⁻¹ * (2 * (d : ℝ) ^ (2 * B) + 1)
        ≤ Real.exp 1 * (Real.exp (a * (d : ℝ)))⁻¹ * (3 * (d : ℝ) ^ m) := by
          gcongr
      _ = (3 * Real.exp 1) * ((d : ℝ) ^ m / Real.exp (a * (d : ℝ))) := by
          rw [div_eq_mul_inv]; ring
  have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨d₁, hd₁⟩
  exact ⟨d₁, fun d hd => (hd₁ d hd).le⟩

/-- For any `c > 0` and `τ > 0`, `(Real.log x) ^ τ ≥ c` for all sufficiently large `x : ℝ`. -/
private lemma eventually_log_rpow_ge (c τ : ℝ) (hτ : 0 < τ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → c ≤ (Real.log x) ^ τ := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp Real.tendsto_log_atTop
  have hev := h1.eventually (eventually_ge_atTop c)
  rw [Filter.eventually_atTop] at hev
  exact hev

/- ### Step 1: Random Oriented Bipartition (`F₀`) -/

/-- Oriented bipartition lemma: any graph `G₀` on `Fin n₀` has a bipartite subgraph `F₀ ≤ G₀`
with partition `L₀, R₀` such that:
1. `e(G₀) / 4 ≤ e(F₀)`, and
2. for every edge `F₀.Adj u v` with `u ∈ L₀` and `v ∈ R₀`, `G₀.degree v ≤ G₀.degree u`. -/
private lemma exists_oriented_bipartite_subgraph {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] :
    ∃ (L₀ R₀ : Finset (Fin n₀)) (F₀ : SimpleGraph (Fin n₀)),
      Disjoint L₀ R₀ ∧ L₀ ∪ R₀ = Finset.univ ∧ F₀ ≤ G₀ ∧
      (∀ u v : Fin n₀, F₀.Adj u v → (u ∈ L₀ ∧ v ∈ R₀) ∨ (u ∈ R₀ ∧ v ∈ L₀)) ∧
      (∀ u v : Fin n₀, F₀.Adj u v → u ∈ L₀ → v ∈ R₀ → G₀.degree v ≤ G₀.degree u) ∧
      (G₀.edgeSet.ncard : ℝ) / 4 ≤ (F₀.edgeSet.ncard : ℝ) := by
  -- Define strict orientation from higher-degree endpoint to lower-degree endpoint (ties by index)
  let orient : Fin n₀ → Fin n₀ → Prop := fun u v =>
    G₀.degree v < G₀.degree u ∨ (G₀.degree u = G₀.degree v ∧ v.val < u.val)
  have horient_asym : ∀ u v, orient u v → ¬orient v u := by
    intro u v h1 h2
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩ <;> omega
  have horient_tot : ∀ u v, u ≠ v → orient u v ∨ orient v u := by
    intro u v hne
    by_cases hlt : G₀.degree v < G₀.degree u
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : G₀.degree u < G₀.degree v
      · exact Or.inr (Or.inl hgt)
      · have heq : G₀.degree u = G₀.degree v := by omega
        have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hltv | hgtv
        · exact Or.inr (Or.inr ⟨heq.symm, hltv⟩)
        · exact Or.inl (Or.inr ⟨heq, hgtv⟩)
  -- For each edge `e ∈ G₀.edgeFinset`, orient it canonically as `(u, v)` with `orient u v`
  let P := bernoulliDist (ι := Fin n₀) (fun _ => (1 : ℝ) / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)
  let surv : Sym2 (Fin n₀) → (Fin n₀ → Bool) → Prop := fun e ω =>
    ∃ u v, e = s(u, v) ∧ orient u v ∧ ω u = true ∧ ω v = false
  let X : (Fin n₀ → Bool) → ℝ := fun ω =>
    ∑ e ∈ G₀.edgeFinset, if surv e ω then (1 : ℝ) else 0
  have hexp_edge : ∀ e ∈ G₀.edgeFinset,
      expect P (fun ω => if surv e ω then (1 : ℝ) else 0) = (1 : ℝ) / 4 := by
    intro e he
    rw [expect_indicator_eq_prob]
    rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
    have hadj : G₀.Adj a b := G₀.mem_edgeFinset.mp he
    have hne : a ≠ b := hadj.ne
    -- Pick ordered pair (u, v) with orient u v and s(u, v) = s(a, b)
    have hpair : ∃ u v, s(a, b) = s(u, v) ∧ orient u v ∧ u ≠ v := by
      rcases horient_tot a b hne with h | h
      · exact ⟨a, b, rfl, h, hne⟩
      · exact ⟨b, a, Sym2.eq_swap, h, hne.symm⟩
    rcases hpair with ⟨u, v, heq, hor, huv⟩
    have hiff : ∀ ω : Fin n₀ → Bool, surv s(a, b) ω ↔ (ω u = true ∧ ω v = false) := by
      intro ω
      constructor
      · rintro ⟨x, y, hxy, horxy, hx, hy⟩
        rw [heq] at hxy
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx, hy⟩
        · exact (horient_asym u v hor horxy).elim
      · rintro ⟨hu, hv⟩
        exact ⟨u, v, heq, hor, hu, hv⟩
    rw [prob_congr P hiff]
    have hdep1 : DependsOn ({u} : Finset (Fin n₀)) (fun ω : Fin n₀ → Bool => ω u = true) := by
      intro ω₁ ω₂ h; dsimp only; rw [h u (Finset.mem_singleton_self u)]
    have hdep2 : DependsOn ({v} : Finset (Fin n₀)) (fun ω : Fin n₀ → Bool => ω v = false) := by
      intro ω₁ ω₂ h; dsimp only; rw [h v (Finset.mem_singleton_self v)]
    have hdisj : Disjoint ({u} : Finset (Fin n₀)) {v} := Finset.disjoint_singleton.mpr huv
    rw [prob_and_of_disjoint_support P hdep1 hdep2 hdisj]
    have hp1 : prob P (fun ω => ω u = true) = (1 : ℝ) / 2 := prob_bernoulli_single _ _ _ u
    have hp2 : prob P (fun ω => ω v = false) = (1 : ℝ) / 2 := by
      have hc : ∀ ω : Fin n₀ → Bool, (ω v = false) ↔ ¬(ω v = true) := by
        intro ω; cases ω v <;> simp
      rw [prob_congr P hc, prob_compl, prob_bernoulli_single]
      norm_num
    rw [hp1, hp2]; norm_num
  have hexpX : expect P X = (G₀.edgeSet.ncard : ℝ) / 4 := by
    dsimp only [X]
    rw [expect_sum]
    have hsum : ∑ e ∈ G₀.edgeFinset, expect P (fun ω => if surv e ω then (1 : ℝ) else 0) =
        ∑ _e ∈ G₀.edgeFinset, ((1 : ℝ) / 4) :=
      Finset.sum_congr rfl fun e he => hexp_edge e he
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hnc : G₀.edgeFinset.card = G₀.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hnc]; ring
  rcases exists_ge_expect P X with ⟨ω, hω⟩
  rw [hexpX] at hω
  let L₀ : Finset (Fin n₀) := Finset.univ.filter (fun v => ω v = true)
  let R₀ : Finset (Fin n₀) := Finset.univ.filter (fun v => ω v = false)
  let F₀ : SimpleGraph (Fin n₀) :=
    { Adj := fun u v => G₀.Adj u v ∧
        ((orient u v ∧ u ∈ L₀ ∧ v ∈ R₀) ∨ (orient v u ∧ v ∈ L₀ ∧ u ∈ R₀))
      symm := ⟨fun _ _ h => ⟨h.1.symm, Or.symm h.2⟩⟩
      loopless := ⟨fun u h => G₀.loopless.irrefl u h.1⟩ }
  refine ⟨L₀, R₀, F₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvL hvR
    have h1 : ω v = true := (Finset.mem_filter.mp hvL).2
    have h2 : ω v = false := (Finset.mem_filter.mp hvR).2
    rw [h1] at h2; cases h2
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L₀, R₀]
    cases ω v <;> simp
  · intro u v ⟨hadj, _⟩; exact hadj
  · intro u v ⟨_, hor⟩
    rcases hor with ⟨_, hu, hv⟩ | ⟨_, hv, hu⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · intro u v ⟨_, hor⟩ huL hvR
    rcases hor with ⟨hor1, _, _⟩ | ⟨_, hvL, _⟩
    · rcases hor1 with hlt | ⟨heq, _⟩ <;> omega
    · exfalso
      have h1 : ω v = true := (Finset.mem_filter.mp hvL).2
      have h2 : ω v = false := (Finset.mem_filter.mp hvR).2
      rw [h1] at h2; cases h2
  · -- Show `X ω ≤ F₀.edgeSet.ncard`
    have hcard : (G₀.edgeFinset.filter (fun e => surv e ω)).card ≤ F₀.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      refine Finset.card_le_card fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨heG, ⟨u, v, rfl, hor, hu, hv⟩⟩
      rw [SimpleGraph.mem_edgeFinset] at heG ⊢
      exact ⟨heG, Or.inl ⟨hor, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
    have hXeq : X ω = ((G₀.edgeFinset.filter (fun e => surv e ω)).card : ℝ) := by
      dsimp only [X]
      rw [Finset.sum_boole]
    have hcardR : ((G₀.edgeFinset.filter (fun e => surv e ω)).card : ℝ) ≤
        (F₀.edgeSet.ncard : ℝ) := by exact_mod_cast hcard
    linarith

/- ### Step 2: Uniform Right-Degree Normalization via Chernoff + Symmetric LLL -/

/-- Exact right-degree normalization of a high-group bipartite graph:
if `W` is bipartite on `(L, R)` with `d' ≤ deg_W(r) ≤ 2q` for `r ∈ R`,
`deg_W(l) ≥ L_min` for `l ∈ L`, and `deg_W(l) ≤ D_L` for `l ∈ L`,
such that the symmetric LLL condition holds, then there is a subgraph `W' ≤ W`
with exact right degree `d'` at every `r ∈ R` and left degree at least
`(d' / (4 * q)) * deg_W(l)` at every `l ∈ L`. -/
private lemma exists_exact_right_degree_subgraph {n : ℕ}
    (W : SimpleGraph (Fin n)) [DecidableRel W.Adj]
    (L R : Finset (Fin n)) (hdisj : Disjoint L R) (_hLR : L ∪ R = Finset.univ)
    (hbip : ∀ u v, W.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    {d' q D_L : ℕ} (hd' : 1 ≤ d') (hq : 1 ≤ q)
    (hR_lo : ∀ r ∈ R, d' ≤ W.degree r)
    (hR_hi : ∀ r ∈ R, W.degree r ≤ 2 * q)
    (hL_hi : ∀ l ∈ L, W.degree l ≤ D_L)
    {L_min : ℝ} (hL_lo : ∀ l ∈ L, L_min ≤ (W.degree l : ℝ))
    (hlll : Real.exp 1 * Real.exp (-((d' : ℝ) * L_min / (16 * (q : ℝ)))) *
      ((2 * q * D_L : ℕ) + 1 : ℝ) ≤ 1) :
    ∃ W' : SimpleGraph (Fin n), W' ≤ W ∧
      (∀ r ∈ R, W'.degree r = d') ∧
      (∀ l ∈ L, ((d' : ℝ) / (4 * (q : ℝ))) * (W.degree l : ℝ) ≤ (W'.degree l : ℝ)) := by
  -- For each `r ∈ R`, pick uniformly from `(W.neighborFinset r).powersetCard d'`
  let α : {r : Fin n // r ∈ R} → Type := fun r =>
    { T : Finset (Fin n) // T ∈ (W.neighborFinset r.1).powersetCard d' }
  have hne : ∀ r : {r : Fin n // r ∈ R}, Nonempty (α r) := by
    intro r
    have hcard : d' ≤ (W.neighborFinset r.1).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hR_lo r.1 r.2
    rcases Finset.exists_subset_card_eq hcard with ⟨T, hTsub, hTcard⟩
    exact ⟨⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩⟩
  let P := uniformDist α
  -- Marginal probability that `u ∈ (ω r).1` for `u ∈ W.neighborFinset r.1` is `d' / W.degree r.1`
  have hexp_mem : ∀ (r : {r : Fin n // r ∈ R}) (u : Fin n), u ∈ W.neighborFinset r.1 →
      expect P (fun ω => if u ∈ (ω r).1 then (1 : ℝ) else 0) =
        (d' : ℝ) / (W.degree r.1 : ℝ) := by
    intro r u hu
    -- First show `expect P (fun ω => if u ∈ (ω r).1 then 1 else 0)` is independent of `u ∈ N(r)`
    have hconst : ∀ v ∈ W.neighborFinset r.1,
        expect P (fun ω => if u ∈ (ω r).1 then (1 : ℝ) else 0) =
        expect P (fun ω => if v ∈ (ω r).1 then (1 : ℝ) else 0) := by
      intro v hv
      -- Swap `u` and `v` in coordinate `r` via `Equiv.swap u v`
      let sw : Equiv.Perm (Fin n) := Equiv.swap u v
      have hsw_N : ∀ T ∈ (W.neighborFinset r.1).powersetCard d',
          T.map sw.toEmbedding ∈ (W.neighborFinset r.1).powersetCard d' := by
        intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by simp [hcard]⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
        by_cases hyu : y = u
        · subst hyu; simpa [sw] using hv
        · by_cases hyv : y = v
          · subst hyv; simpa [sw] using hu
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne hyu hyv] using hsub hy
      let e_r : α r ≃ α r :=
        { toFun := fun T => ⟨T.1.map sw.toEmbedding, hsw_N T.1 T.2⟩
          invFun := fun T => ⟨T.1.map sw.toEmbedding, hsw_N T.1 T.2⟩
          left_inv := fun T => by
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
              simpa [sw] using hz
            · intro hx
              exact ⟨sw x, ⟨x, hx, rfl⟩, by simp [sw]⟩
          right_inv := fun T => by
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
              simpa [sw] using hz
            · intro hx
              exact ⟨sw x, ⟨x, hx, rfl⟩, by simp [sw]⟩ }
      let e : (∀ j : {r : Fin n // r ∈ R}, α j) ≃ (∀ j : {r : Fin n // r ∈ R}, α j) :=
        Equiv.piCongrRight fun j => if h : j = r then h ▸ e_r else Equiv.refl _
      unfold Erdos911.expect
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hwt : prodWeight P (e ω) = prodWeight P ω := by
        unfold prodWeight P uniformDist
        rfl
      rw [hwt]
      congr 1
      have her : (e ω r).1 = (ω r).1.map sw.toEmbedding := by
        simp [e, e_r]
      have hiff : u ∈ (e ω r).1 ↔ v ∈ (ω r).1 := by
        rw [her]
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, hyu⟩
          have hvy : y = v := by
            have := congrArg sw hyu
            simpa [sw] using this
          exact hvy ▸ hy
        · intro hv'
          exact ⟨v, hv', by simp [sw]⟩
      simp only [hiff]
    -- Sum over `v ∈ W.neighborFinset r.1`: total sum is `d'`
    have hsum_d' : ∑ v ∈ W.neighborFinset r.1,
        expect P (fun ω => if v ∈ (ω r).1 then (1 : ℝ) else 0) = (d' : ℝ) := by
      rw [← expect_sum]
      have hpt : ∀ ω : ∀ j : {r : Fin n // r ∈ R}, α j,
          (∑ v ∈ W.neighborFinset r.1, if v ∈ (ω r).1 then (1 : ℝ) else 0) = (d' : ℝ) := by
        intro ω
        rw [Finset.sum_boole]
        rcases Finset.mem_powersetCard.mp (ω r).2 with ⟨hsub, hcard⟩
        have hfilt : (W.neighborFinset r.1).filter (fun v => v ∈ (ω r).1) = (ω r).1 := by
          ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hsub hv
        rw [hfilt, hcard]
      simp_rw [hpt, Erdos911.expect_const]
    have hsum_eq : ∑ v ∈ W.neighborFinset r.1,
        expect P (fun ω => if v ∈ (ω r).1 then (1 : ℝ) else 0) =
        (W.degree r.1 : ℝ) * expect P (fun ω => if u ∈ (ω r).1 then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl fun v hv => (hconst v hv).symm, Finset.sum_const, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_pos : (0 : ℝ) < (W.degree r.1 : ℝ) := by
      have := hR_lo r.1 r.2
      exact_mod_cast (lt_of_lt_of_le hd' this)
    rw [hsum_eq] at hsum_d'
    exact (eq_div_iff hdeg_pos.ne').mpr (by linarith)
  -- For each `l ∈ L`, define bad event `A l` that kept degree is `< (d' / (4 * q)) * deg_W(l)`
  let Nr : Fin n → Finset {r : Fin n // r ∈ R} := fun l =>
    Finset.univ.filter (fun r => W.Adj l r.1)
  have hNr_card : ∀ l ∈ L, (Nr l).card = W.degree l := by
    intro l hl
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
    · intro r hr
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro v hv
      have hadj : W.Adj l v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      have hvR : v ∈ R := by
        rcases hbip l v hadj with ⟨_, hvR⟩ | ⟨hlR, _⟩
        · exact hvR
        · exact (Finset.disjoint_left.mp hdisj hl hlR).elim
      exact ⟨⟨v, hvR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  let A : {l : Fin n // l ∈ L} → (∀ r : {r : Fin n // r ∈ R}, α r) → Prop := fun l ω =>
    ((Nr l.1).filter (fun r => l.1 ∈ (ω r).1)).card <
      ((d' : ℝ) / (4 * (q : ℝ))) * (W.degree l.1 : ℝ)
  let S : {l : Fin n // l ∈ L} → Finset {r : Fin n // r ∈ R} := fun l => Nr l.1
  have hdep : ∀ l, DependsOn (S l) (A l) := by
    intro l ω₁ ω₂ h
    dsimp only [A]
    have hfilt : (Nr l.1).filter (fun r => l.1 ∈ (ω₁ r).1) =
        (Nr l.1).filter (fun r => l.1 ∈ (ω₂ r).1) := by
      refine Finset.filter_congr fun r hr => ?_
      rw [h r hr]
    rw [hfilt]
  -- Bound `prob P (A l)` using `chernoff_lower_tail` with `δ = 1/2`
  have hp : ∀ l : {l : Fin n // l ∈ L},
      prob P (A l) ≤ Real.exp (-((d' : ℝ) * L_min / (16 * (q : ℝ)))) := by
    intro l
    let Xl : {r : Fin n // r ∈ R} → (∀ r : {r : Fin n // r ∈ R}, α r) → ℝ :=
      fun r ω => if l.1 ∈ (ω r).1 then (1 : ℝ) else 0
    have hmu_ge : ((d' : ℝ) / (2 * (q : ℝ))) * (W.degree l.1 : ℝ) ≤
        ∑ r ∈ Nr l.1, expect P (Xl r) := by
      have hterm : ∀ r ∈ Nr l.1, (d' : ℝ) / (2 * (q : ℝ)) ≤ expect P (Xl r) := by
        intro r hr
        have hadj : W.Adj l.1 r.1 := (Finset.mem_filter.mp hr).2
        have hmem : l.1 ∈ W.neighborFinset r.1 :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
        rw [hexp_mem r l.1 hmem]
        have hdeg_pos : (0 : ℝ) < (W.degree r.1 : ℝ) := by
          have := hR_lo r.1 r.2
          exact_mod_cast (lt_of_lt_of_le hd' this)
        have hdeg_le : (W.degree r.1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hR_hi r.1 r.2
        exact div_le_div_of_nonneg_left (by positivity) hdeg_pos hdeg_le
      calc ((d' : ℝ) / (2 * (q : ℝ))) * (W.degree l.1 : ℝ)
          = ∑ _r ∈ Nr l.1, ((d' : ℝ) / (2 * (q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hNr_card l.1 l.2, mul_comm]
        _ ≤ ∑ r ∈ Nr l.1, expect P (Xl r) := Finset.sum_le_sum hterm
    have hmu_ge2 : (d' : ℝ) * L_min / (2 * (q : ℝ)) ≤ ∑ r ∈ Nr l.1, expect P (Xl r) := by
      have hdeg := hL_lo l.1 l.2
      calc (d' : ℝ) * L_min / (2 * (q : ℝ))
          = ((d' : ℝ) / (2 * (q : ℝ))) * L_min := by ring
        _ ≤ ((d' : ℝ) / (2 * (q : ℝ))) * (W.degree l.1 : ℝ) := by gcongr
        _ ≤ ∑ r ∈ Nr l.1, expect P (Xl r) := hmu_ge
    have hmono : ∀ ω, A l ω →
        ∑ r ∈ Nr l.1, Xl r ω ≤ (1 - (1 : ℝ) / 2) * ∑ r ∈ Nr l.1, expect P (Xl r) := by
      intro ω hA
      have hsum_eq : ∑ r ∈ Nr l.1, Xl r ω =
          (((Nr l.1).filter (fun r => l.1 ∈ (ω r).1)).card : ℝ) := by
        dsimp only [Xl]; rw [Finset.sum_boole]
      rw [hsum_eq]
      dsimp only [A] at hA
      have hhalf : (d' : ℝ) / (4 * (q : ℝ)) * (W.degree l.1 : ℝ) =
          (1 - (1 : ℝ) / 2) * ((d' : ℝ) / (2 * (q : ℝ)) * (W.degree l.1 : ℝ)) := by ring
      linarith
    have hch := chernoff_lower_tail P (Nr l.1) (fun r => {r}) Xl
      (fun _ _ ω => by dsimp [Xl]; split_ifs <;> norm_num)
      (fun _ _ ω => by dsimp [Xl]; split_ifs <;> norm_num)
      (fun r _ ω₁ ω₂ h => by dsimp [Xl]; rw [h r (Finset.mem_singleton_self r)])
      (fun r₁ _ r₂ _ hne => Finset.disjoint_singleton.mpr hne)
      (δ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    calc prob P (A l)
        ≤ prob P (fun ω =>
            ∑ r ∈ Nr l.1, Xl r ω ≤ (1 - (1 : ℝ) / 2) * ∑ r ∈ Nr l.1, expect P (Xl r)) :=
          prob_mono P hmono
      _ ≤ Real.exp (-(((1 : ℝ) / 2) ^ 2 * (∑ r ∈ Nr l.1, expect P (Xl r)) / 2)) := hch
      _ ≤ Real.exp (-((d' : ℝ) * L_min / (16 * (q : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have h16 : (d' : ℝ) * L_min / (16 * (q : ℝ)) =
              ((1 : ℝ) / 2) ^ 2 * ((d' : ℝ) * L_min / (2 * (q : ℝ))) / 2 := by ring
          linarith
  -- Bound dependency degree `D ≤ 2 * q * D_L`
  have hD : ∀ l : {l : Fin n // l ∈ L},
      (Finset.univ.filter (fun l' : {l : Fin n // l ∈ L} =>
        l' ≠ l ∧ ¬Disjoint (S l) (S l'))).card ≤ 2 * q * D_L := by
    intro l
    let depSet := Finset.univ.filter (fun l' : {l : Fin n // l ∈ L} =>
      l' ≠ l ∧ ¬Disjoint (S l) (S l'))
    have hsub : depSet.image (fun l' => l'.1) ⊆
        (Nr l.1).biUnion (fun r => W.neighborFinset r.1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨l', hl', rfl⟩
      have hnd : ¬Disjoint (Nr l.1) (Nr l'.1) := (Finset.mem_filter.mp hl').2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨r, hr1, hr2⟩
      exact Finset.mem_biUnion.mpr ⟨r, hr1,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hr2).2.symm⟩
    have hcard_img : depSet.card = (depSet.image (fun l' => l'.1)).card :=
      (Finset.card_image_of_injective depSet Subtype.val_injective).symm
    rw [hcard_img]
    calc (depSet.image (fun l' => l'.1)).card
        ≤ ((Nr l.1).biUnion (fun r => W.neighborFinset r.1)).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Nr l.1, (W.neighborFinset r.1).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Nr l.1, (2 * q) := Finset.sum_le_sum fun r _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hR_hi r.1 r.2
      _ = (Nr l.1).card * (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
      _ = W.degree l.1 * (2 * q) := by rw [hNr_card l.1 l.2]
      _ ≤ D_L * (2 * q) := Nat.mul_le_mul_right _ (hL_hi l.1 l.2)
      _ = 2 * q * D_L := Nat.mul_comm _ _
  -- Apply symmetric LLL
  rcases symmetric_lll P A S hdep hp hD hlll with ⟨ω, hω⟩
  -- Build subgraph `W' ≤ W` from `ω`
  let W' : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        (∃ (hu : u ∈ R), v ∈ (ω ⟨u, hu⟩).1) ∨ (∃ (hv : v ∈ R), u ∈ (ω ⟨v, hv⟩).1)
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;>
        exact W.loopless.irrefl u ((SimpleGraph.mem_neighborFinset _ _ _).mp
          ((Finset.mem_powersetCard.mp (ω ⟨u, hu⟩).2).1 hu'))⟩ }
  have hW'le : W' ≤ W := by
    intro u v h
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_powersetCard.mp (ω ⟨u, hu⟩).2).1 hv)
    · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp
        ((Finset.mem_powersetCard.mp (ω ⟨v, hv⟩).2).1 hu)).symm
  refine ⟨W', hW'le, ?_, ?_⟩
  · intro r hr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hN : W'.neighborFinset r = (ω ⟨r, hr⟩).1 := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, W']
      constructor
      · rintro (⟨hr', hv⟩ | ⟨hvR, hr'⟩)
        · exact hv
        · exfalso
          have hadj : W.Adj v r := (SimpleGraph.mem_neighborFinset _ _ _).mp
            ((Finset.mem_powersetCard.mp (ω ⟨v, hvR⟩).2).1 hr')
          rcases hbip v r hadj with ⟨hvL, _⟩ | ⟨_, hrL⟩
          · exact Finset.disjoint_left.mp hdisj hvL hvR
          · exact Finset.disjoint_left.mp hdisj hrL hr
      · intro hv
        exact Or.inl ⟨hr, hv⟩
    have hcardN : (W'.neighborFinset r).card = (ω ⟨r, hr⟩).1.card := by
      convert congrArg Finset.card hN
    have hcard_d' : (ω ⟨r, hr⟩).1.card = d' := (Finset.mem_powersetCard.mp (ω ⟨r, hr⟩).2).2
    convert hcardN.trans hcard_d'
  · intro l hl
    have hnotA := hω ⟨l, hl⟩
    dsimp only [A] at hnotA
    push Not at hnotA
    have hcard_eq : ((Nr l).filter (fun r => l ∈ (ω r).1)).card = W'.degree l := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        rw [SimpleGraph.mem_neighborFinset]
        exact Or.inr ⟨r.2, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro v hv
        have hadj' : W'.Adj l v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        have hadj : W.Adj l v := hW'le hadj'
        have hvR : v ∈ R := by
          rcases hbip l v hadj with ⟨_, hvR⟩ | ⟨hlR, _⟩
          · exact hvR
          · exact (Finset.disjoint_left.mp hdisj hl hlR).elim
        have hlmem : l ∈ (ω ⟨v, hvR⟩).1 := by
          rcases hadj' with ⟨hlR, _⟩ | ⟨_, hlmem⟩
          · exact (Finset.disjoint_left.mp hdisj hl hlR).elim
          · exact hlmem
        exact ⟨⟨v, hvR⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hlmem⟩, rfl⟩
    refine le_trans hnotA ?_
    exact_mod_cast le_of_eq (by convert hcard_eq)

/- ### Step 3: Bipartite Banding + Low/High Split + Geometric Contradiction -/

/-- Double-counting edges of an induced bipartite subgraph across `A` and `B`. -/
private lemma inducedFin_bip_edgeSet_ncard_eq_sums {n : ℕ}
    (H : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (inducedFin H (A ∪ B)).edgeSet.ncard = ∑ u ∈ A, (B.filter (H.Adj u)).card ∧
    (inducedFin H (A ∪ B)).edgeSet.ncard = ∑ v ∈ B, (A.filter (H.Adj v)).card := by
  have h2 := two_mul_inducedFin_edgeSet_ncard H (A ∪ B)
  rw [Finset.sum_union hdisj] at h2
  have hA : ∀ u ∈ A, ((A ∪ B).filter (H.Adj u)).card = (B.filter (H.Adj u)).card := by
    intro u hu
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hv | hv, hadj⟩
      · exfalso
        rcases hbip u v hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
        · exact Finset.disjoint_left.mp hdisj hv hvB
        · exact Finset.disjoint_left.mp hdisj hu huB
      · exact ⟨hv, hadj⟩
    · rintro ⟨hv, hadj⟩; exact ⟨Or.inr hv, hadj⟩
  have hB : ∀ v ∈ B, ((A ∪ B).filter (H.Adj v)).card = (A.filter (H.Adj v)).card := by
    intro v hv
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hu | hu, hadj⟩
      · exact ⟨hu, hadj⟩
      · exfalso
        rcases hbip v u hadj with ⟨hvA, _⟩ | ⟨_, huA⟩
        · exact Finset.disjoint_left.mp hdisj hvA hv
        · exact Finset.disjoint_left.mp hdisj huA hu
    · rintro ⟨hu, hadj⟩; exact ⟨Or.inl hu, hadj⟩
  have heq : ∑ u ∈ A, (B.filter (H.Adj u)).card = ∑ v ∈ B, (A.filter (H.Adj v)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases h : H.Adj u v
    · simp [h, h.symm]
    · have h' : ¬H.Adj v u := fun h1 => h h1.symm
      simp [h, h']
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB] at h2
  exact ⟨by omega, by omega⟩

/-- Edge count of a bipartite graph on `L ∪ R = univ` equals the sum of right degrees. -/
private lemma bipartite_edgeSet_ncard_eq_sum_right {n : ℕ}
    (W : SimpleGraph (Fin n)) [DecidableRel W.Adj]
    (L R : Finset (Fin n)) (hdisj : Disjoint L R) (hLR : L ∪ R = Finset.univ)
    (hbip : ∀ u v, W.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) :
    W.edgeSet.ncard = ∑ r ∈ R, W.degree r := by
  have h2 := two_mul_edgeSet_ncard_eq_sum_degree W
  rw [← hLR, Finset.sum_union hdisj] at h2
  have hL : ∀ l ∈ L, W.degree l = (R.filter (W.Adj l)).card := by
    intro l hl
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    constructor
    · intro hadj
      rcases hbip l v hadj with ⟨_, hvR⟩ | ⟨hlR, _⟩
      · exact ⟨hvR, hadj⟩
      · exact (Finset.disjoint_left.mp hdisj hl hlR).elim
    · exact fun h => h.2
  have hR : ∀ r ∈ R, W.degree r = (L.filter (W.Adj r)).card := by
    intro r hr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    constructor
    · intro hadj
      rcases hbip r u hadj with ⟨hrL, _⟩ | ⟨_, huL⟩
      · exact (Finset.disjoint_left.mp hdisj hrL hr).elim
      · exact ⟨huL, hadj⟩
    · exact fun h => h.2
  have heq : ∑ l ∈ L, W.degree l = ∑ r ∈ R, W.degree r := by
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : W.Adj l r
    · simp [h, h.symm]
    · have h' : ¬W.Adj r l := fun h1 => h h1.symm
      simp [h, h']
  omega

/-- High-left-degree half of the per-band edge upper bound (LLL + Theorem 8.1). -/
private lemma band_W_high_bound
    {B K C_KB M₀ M₁ B₁ B_hi τ x_logτ thr : ℝ}
    {d₀ n₀ q d' d_thm8 d_lll : ℕ}
    (hB : 1 ≤ B) (hCKB1 : 1 ≤ C_KB) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (hB₁ : B₁ = 20 * C_KB) (hB_hi : B_hi = B + 2) (hτ : τ = kappa9 / 2)
    (hthr : thr = (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9)
    (hd' : d' = q / 2 ^ 16)
    (hd₀_large : 2 ^ 20 ≤ d₀)
    (hd'_ge_16 : 16 ≤ d') (hd'_ge_thm8 : d_thm8 ≤ d')
    (hd0_lll : d_lll ≤ d₀) (hq_ge : d₀ / 4 ≤ q)
    (hx_logτ_le : Nat.ceil x_logτ ≤ d')
    (h219_le : Nat.ceil ((2 : ℝ) ^ (19 * (B + 1))) ≤ d')
    (hq_le_217d' : (q : ℝ) ≤ (2 : ℝ) ^ 17 * (d' : ℝ))
    (hd0_le_219d' : (d₀ : ℝ) ≤ (2 : ℝ) ^ 19 * (d' : ℝ))
    (hq_le_poly : (q : ℝ) ≤ (d₀ : ℝ) ^ (B + 1))
    (hlogd'_ge2 : (2 : ℝ) ≤ Real.log (d' : ℝ))
    (hlog_ratio : Real.log (d₀ : ℝ) ≤ 20 * Real.log (d' : ℝ))
    (hd'_le_d0K : (d' : ℝ) ≤ (d₀ : ℝ) ^ K)
    (G₀ H : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    (L₀ R₀ L_high R_j S_high : Finset (Fin n₀))
    (degS : Fin n₀ → ℕ)
    (hLR_disj : Disjoint L₀ R₀) (hLR_univ : L₀ ∪ R₀ = Finset.univ)
    (hH_le : H ≤ G₀)
    (hH_bip : ∀ u v, H.Adj u v →
      (u ∈ L₀ ∧ v ∈ R₀ ∧ q ≤ G₀.degree v ∧ G₀.degree v < 2 * q) ∨
      (v ∈ L₀ ∧ u ∈ R₀ ∧ q ≤ G₀.degree u ∧ G₀.degree u < 2 * q))
    (hG₀_max : ∀ v : Fin n₀, (G₀.degree v : ℝ) ≤ (d₀ : ℝ) ^ (B + 1))
    (hS_loc : ∀ U : Finset (Fin n₀), (U.card : ℝ) ≤ (d₀ : ℝ) ^ K →
      ((inducedFin G₀ U).edgeSet.ncard : ℝ) ≤ C_KB * Real.log (d₀ : ℝ) * (U.card : ℝ))
    (hS_ramsey : (sizeRamsey G₀ G₀ : ℝ) ≤ M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ))
    (hShigh_sub : S_high ⊆ L_high ∪ R_j)
    (hRj_sub : ∀ v ∈ R_j, v ∈ R₀)
    (hLhigh_gt : ∀ u ∈ L_high, thr < (degS u : ℝ))
    (hShigh_deg : ∀ v ∈ S_high,
      (if v ∈ L₀ then degS v / 8 else d') ≤ (S_high.filter (H.Adj v)).card)
    (h8 : ∀ (d n : ℕ) (W : SimpleGraph (Fin n)) [DecidableRel W.Adj]
      (L R : Finset (Fin n)), d_thm8 ≤ d → 0 < n →
      Disjoint L R → L ∪ R = Finset.univ →
      (∀ u v, W.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) →
      (∀ r ∈ R, W.degree r = d) →
      (∀ l ∈ L, (d : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (W.degree l : ℝ)) →
      (∀ v : Fin n, (W.degree v : ℝ) ≤ (d : ℝ) ^ B_hi) →
      (∀ U : Finset (Fin n), U.card ≤ d →
        ((inducedFin W U).edgeSet.ncard : ℝ) ≤ B₁ * Real.log (d : ℝ) * (U.card : ℝ)) →
      M₁ * (d : ℝ) * (W.edgeSet.ncard : ℝ) < (sizeRamsey W W : ℝ))
    (hlll_ev : ∀ d : ℕ, d_lll ≤ d →
      Real.exp 1 * Real.exp (-((1 : ℝ) / (2 ^ 27 : ℝ) * (d : ℝ))) *
        (2 * (d : ℝ) ^ (2 * (B + 1)) + 1) ≤ 1)
    (hlogτ_ev : ∀ x : ℝ, x_logτ ≤ x → (2 ^ 18 : ℝ) ≤ (Real.log x) ^ τ) :
    ((inducedFin H S_high).edgeSet.ncard : ℝ) ≤
      ((2 : ℝ) ^ 19 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by
  let W_high : SimpleGraph (Fin S_high.card) := inducedFin H S_high
  have hκpos : 0 < kappa9 := by dsimp [kappa9]; positivity
  have hτpos : 0 < τ := by rw [hτ]; linarith
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (show 0 < d₀ by omega)
  have hH_bip_S : ∀ u v, H.Adj u v → (u ∈ L₀ ∧ v ∈ R₀) ∨ (u ∈ R₀ ∧ v ∈ L₀) := by
    intro u v h
    rcases hH_bip u v h with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
  by_cases hne : S_high.Nonempty
  · let embH := S_high.orderEmbOfFin rfl
    let L_h : Finset (Fin S_high.card) := Finset.univ.filter (fun i => embH i ∈ L₀)
    let R_h : Finset (Fin S_high.card) := Finset.univ.filter (fun i => embH i ∈ R₀)
    have hLRh_disj : Disjoint L_h R_h := by
      rw [Finset.disjoint_left]; intro i hiL hiR
      exact Finset.disjoint_left.mp hLR_disj
        (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiR).2
    have hLRh_univ : L_h ∪ R_h = Finset.univ := by
      ext i
      simp only [L_h, R_h, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := Finset.mem_univ (embH i)
      rw [← hLR_univ, Finset.mem_union] at this
      exact this
    have hWh_bip : ∀ i₁ i₂, W_high.Adj i₁ i₂ →
        (i₁ ∈ L_h ∧ i₂ ∈ R_h) ∨ (i₁ ∈ R_h ∧ i₂ ∈ L_h) := by
      intro i₁ i₂ hadj
      rw [inducedFin_adj] at hadj
      rcases hH_bip_S (embH i₁) (embH i₂) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    have hR_lo : ∀ r ∈ R_h, d' ≤ W_high.degree r := by
      intro r hr
      rw [inducedFin_degree_eq]
      have hrR : embH r ∈ R₀ := (Finset.mem_filter.mp hr).2
      have hrnotL : embH r ∉ L₀ := fun h => Finset.disjoint_left.mp hLR_disj h hrR
      have hdeg := hShigh_deg (embH r) (S_high.orderEmbOfFin_mem rfl r)
      simpa [hrnotL] using hdeg
    have hR_hi : ∀ r ∈ R_h, W_high.degree r ≤ 2 * q := by
      intro r hr
      rw [inducedFin_degree_eq]
      have hrR : embH r ∈ R₀ := (Finset.mem_filter.mp hr).2
      by_cases hneN : (S_high.filter (H.Adj (embH r))).Nonempty
      · rcases hneN with ⟨w, hw⟩
        have hadj := (Finset.mem_filter.mp hw).2
        have hlt2q : G₀.degree (embH r) < 2 * q := by
          rcases hH_bip (embH r) w hadj with ⟨hvL, _, _, _⟩ | ⟨_, _, _, hhi⟩
          · exact (Finset.disjoint_left.mp hLR_disj hvL hrR).elim
          · exact hhi
        have hsubN : S_high.filter (H.Adj (embH r)) ⊆ G₀.neighborFinset (embH r) :=
          fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (hH_le (Finset.mem_filter.mp hx).2)
        calc (S_high.filter (H.Adj (embH r))).card
            ≤ (G₀.neighborFinset (embH r)).card := Finset.card_le_card hsubN
          _ = G₀.degree (embH r) := SimpleGraph.card_neighborFinset_eq_degree _ _
          _ ≤ 2 * q := hlt2q.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hneN, Finset.card_empty]; exact Nat.zero_le _
    let D_L : ℕ := Nat.floor ((d₀ : ℝ) ^ (B + 1))
    have hL_hi : ∀ l ∈ L_h, W_high.degree l ≤ D_L := by
      intro l _
      rw [inducedFin_degree_eq]
      have hsubN : S_high.filter (H.Adj (embH l)) ⊆ G₀.neighborFinset (embH l) :=
        fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hH_le (Finset.mem_filter.mp hx).2)
      have hleG : (S_high.filter (H.Adj (embH l))).card ≤ G₀.degree (embH l) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsubN
      exact Nat.le_floor (le_trans (by exact_mod_cast hleG) (hG₀_max (embH l)))
    let L_min : ℝ := thr / 16
    have hlogq_ge1 : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ kappa9 := by
      have hq16 : (16 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 16 ≤ q by omega)
      have h1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
        have he1 := Real.exp_one_lt_d9
        exact (Real.le_log_iff_exp_le hq_pos).mpr (by linarith only [he1, hq16])
      exact Real.one_le_rpow h1 hκpos.le
    have hL_lo : ∀ l ∈ L_h, L_min ≤ (W_high.degree l : ℝ) := by
      intro l hl
      rw [inducedFin_degree_eq]
      have hlL : embH l ∈ L₀ := (Finset.mem_filter.mp hl).2
      have hdeg := hShigh_deg (embH l) (S_high.orderEmbOfFin_mem rfl l)
      simp only [ite_eq_left hlL] at hdeg
      have hlH : embH l ∈ L_high := by
        rcases Finset.mem_union.mp (hShigh_sub (S_high.orderEmbOfFin_mem rfl l)) with h1 | h2
        · exact h1
        · exact (Finset.disjoint_left.mp hLR_disj hlL (hRj_sub _ h2)).elim
      have hgt : thr < (degS (embH l) : ℝ) := hLhigh_gt _ hlH
      have hthr_ge16 : (16 : ℝ) ≤ thr := by
        rw [hthr]
        have hq16 : (16 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 16 ≤ q by omega)
        calc (16 : ℝ) = 16 * 1 := by ring
          _ ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9 := by gcongr
      have hdiv8 : thr / 16 ≤ ((degS (embH l) / 8 : ℕ) : ℝ) := by
        have : degS (embH l) < (degS (embH l) / 8 + 1) * 8 := by omega
        have hR : (degS (embH l) : ℝ) < (((degS (embH l) / 8 : ℕ) : ℝ) + 1) * 8 := by
          exact_mod_cast this
        linarith
      exact le_trans hdiv8 (by exact_mod_cast hdeg)
    have hlll_ok : Real.exp 1 * Real.exp (-((d' : ℝ) * L_min / (16 * (q : ℝ)))) *
        ((2 * q * D_L : ℕ) + 1 : ℝ) ≤ 1 := by
      have hbase := hlll_ev d₀ hd0_lll
      have hexp_ge : (1 : ℝ) / (2 ^ 27 : ℝ) * (d₀ : ℝ) ≤
          (d' : ℝ) * L_min / (16 * (q : ℝ)) := by
        have hLmin_ge : (q : ℝ) / 16 ≤ L_min := by
          have hq_le_thr : (q : ℝ) ≤ thr := by
            rw [hthr]
            calc (q : ℝ) = (q : ℝ) * 1 := by ring
              _ ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9 := by gcongr
          dsimp [L_min]; linarith
        calc (1 : ℝ) / (2 ^ 27 : ℝ) * (d₀ : ℝ)
            ≤ (d' : ℝ) / 256 := by linarith only [hd0_le_219d']
          _ = (d' : ℝ) * ((q : ℝ) / 16) / (16 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
          _ ≤ (d' : ℝ) * L_min / (16 * (q : ℝ)) := by gcongr
      have hpoly_le : ((2 * q * D_L : ℕ) + 1 : ℝ) ≤ 2 * (d₀ : ℝ) ^ (2 * (B + 1)) + 1 := by
        have hDL_le : (D_L : ℝ) ≤ (d₀ : ℝ) ^ (B + 1) := Nat.floor_le (by positivity)
        have hmul : (2 : ℝ) * (q : ℝ) * (D_L : ℝ) ≤ 2 * (d₀ : ℝ) ^ (2 * (B + 1)) := by
          calc (2 : ℝ) * (q : ℝ) * (D_L : ℝ)
              ≤ 2 * (d₀ : ℝ) ^ (B + 1) * (d₀ : ℝ) ^ (B + 1) := by gcongr
            _ = 2 * ((d₀ : ℝ) ^ (B + 1) * (d₀ : ℝ) ^ (B + 1)) := by ring
            _ = 2 * (d₀ : ℝ) ^ (2 * (B + 1)) := by
                rw [← Real.rpow_add hd₀_pos]; congr 2; ring
        push_cast; linarith
      calc Real.exp 1 * Real.exp (-((d' : ℝ) * L_min / (16 * (q : ℝ)))) *
            ((2 * q * D_L : ℕ) + 1 : ℝ)
          ≤ Real.exp 1 * Real.exp (-((1 : ℝ) / (2 ^ 27 : ℝ) * (d₀ : ℝ))) *
              (2 * (d₀ : ℝ) ^ (2 * (B + 1)) + 1) := by gcongr
        _ ≤ 1 := hbase
    rcases exists_exact_right_degree_subgraph W_high L_h R_h hLRh_disj hLRh_univ hWh_bip
        (by omega) (by omega) hR_lo hR_hi hL_hi hL_lo hlll_ok with
      ⟨W', hW'le, hW'_R, hW'_L⟩
    have hW'_ram : M₁ * (d' : ℝ) * (W'.edgeSet.ncard : ℝ) < (sizeRamsey W' W' : ℝ) := by
      refine h8 d' S_high.card W' L_h R_h hd'_ge_thm8 (Finset.card_pos.mpr hne)
        hLRh_disj hLRh_univ (fun u v h => hWh_bip u v (hW'le h)) hW'_R ?_ ?_ ?_
      · intro l hl
        have h1 := hW'_L l hl
        have h2 := hL_lo l hl
        have hlog_ge : (2 ^ 18 : ℝ) ≤ (Real.log (d' : ℝ)) ^ τ :=
          hlogτ_ev (d' : ℝ) (le_trans (Nat.le_ceil x_logτ) (by exact_mod_cast hx_logτ_le))
        have hlogq_ge : (Real.log (d' : ℝ)) ^ kappa9 ≤ (Real.log (q : ℝ)) ^ kappa9 := by
          have hd'le : (d' : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (by rw [hd']; exact Nat.div_le_self q (2 ^ 16))
          exact Real.rpow_le_rpow (by linarith) (Real.log_le_log hd'_pos hd'le) hκpos.le
        have hsplit_pow : (Real.log (d' : ℝ)) ^ kappa9 =
            (Real.log (d' : ℝ)) ^ τ * (Real.log (d' : ℝ)) ^ τ := by
          have hlogpos : 0 < Real.log (d' : ℝ) := by linarith
          rw [← Real.rpow_add hlogpos]; congr 1; rw [hτ]; ring
        have hlog_nn : 0 ≤ Real.log (d' : ℝ) := by linarith
        calc (d' : ℝ) * (Real.log (d' : ℝ)) ^ τ
            ≤ ((d' : ℝ) / 64) * ((2 ^ 18 : ℝ) * (Real.log (d' : ℝ)) ^ τ) := by
              have hnn : 0 ≤ (d' : ℝ) * (Real.log (d' : ℝ)) ^ τ := by positivity
              have h1' : (1 : ℝ) ≤ (2 ^ 18 : ℝ) / 64 := by norm_num
              calc (d' : ℝ) * (Real.log (d' : ℝ)) ^ τ
                  = 1 * ((d' : ℝ) * (Real.log (d' : ℝ)) ^ τ) := by ring
                _ ≤ ((2 ^ 18 : ℝ) / 64) * ((d' : ℝ) * (Real.log (d' : ℝ)) ^ τ) := by gcongr
                _ = ((d' : ℝ) / 64) * ((2 ^ 18 : ℝ) * (Real.log (d' : ℝ)) ^ τ) := by ring
          _ ≤ ((d' : ℝ) / 64) * ((Real.log (d' : ℝ)) ^ τ * (Real.log (d' : ℝ)) ^ τ) := by gcongr
          _ = ((d' : ℝ) / (4 * (q : ℝ))) * ((q : ℝ) * (Real.log (d' : ℝ)) ^ kappa9 / 16) := by
              rw [← hsplit_pow]; field_simp; ring
          _ ≤ ((d' : ℝ) / (4 * (q : ℝ))) * L_min := by dsimp [L_min]; rw [hthr]; gcongr
          _ ≤ ((d' : ℝ) / (4 * (q : ℝ))) * (W_high.degree l : ℝ) := by gcongr
          _ ≤ (W'.degree l : ℝ) := h1
      · intro v
        have hleW : W'.degree v ≤ W_high.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun x hx =>
            (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (hW'le ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))
        have hleG : W_high.degree v ≤ G₀.degree (embH v) := by
          rw [inducedFin_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun x hx =>
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (hH_le (Finset.mem_filter.mp hx).2)
        have h218_le : (2 : ℝ) ^ (19 * (B + 1)) ≤ (d' : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast h219_le)
        calc (W'.degree v : ℝ)
            ≤ (G₀.degree (embH v) : ℝ) := by exact_mod_cast le_trans hleW hleG
          _ ≤ (d₀ : ℝ) ^ (B + 1) := hG₀_max (embH v)
          _ ≤ ((2 : ℝ) ^ 19 * (d' : ℝ)) ^ (B + 1) :=
              Real.rpow_le_rpow (by positivity) hd0_le_219d' (by linarith)
          _ = (2 : ℝ) ^ (19 * (B + 1)) * (d' : ℝ) ^ (B + 1) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              push_cast; ring_nf
          _ ≤ (d' : ℝ) * (d' : ℝ) ^ (B + 1) := by gcongr
          _ = (d' : ℝ) ^ B_hi := by
              rw [hB_hi, mul_comm, ← Real.rpow_add_one hd'_pos.ne']; congr 1; ring
      · intro U hU
        have hle1 := inducedFin_edgeSet_ncard_mono hW'le U
        have hle2 := inducedFin_inducedFin_edgeSet_ncard_le hH_le S_high U
        let V := U.image embH.toEmbedding
        have hVcard : V.card = U.card := Finset.card_image_of_injective U embH.injective
        have hlocV := hS_loc V (by rw [hVcard]; exact le_trans (by exact_mod_cast hU) hd'_le_d0K)
        calc ((inducedFin W' U).edgeSet.ncard : ℝ)
            ≤ ((inducedFin G₀ V).edgeSet.ncard : ℝ) := by exact_mod_cast le_trans hle1 hle2
          _ ≤ C_KB * Real.log (d₀ : ℝ) * (V.card : ℝ) := hlocV
          _ ≤ C_KB * (20 * Real.log (d' : ℝ)) * (U.card : ℝ) := by rw [hVcard]; gcongr
          _ = B₁ * Real.log (d' : ℝ) * (U.card : ℝ) := by rw [hB₁]; ring
    have hWh_le_W' : (W_high.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ 19 * (W'.edgeSet.ncard : ℝ) := by
      have hE_Wh :=
        bipartite_edgeSet_ncard_eq_sum_right W_high L_h R_h hLRh_disj hLRh_univ hWh_bip
      have hE_W' : W'.edgeSet.ncard = R_h.card * d' := by
        rw [bipartite_edgeSet_ncard_eq_sum_right W' L_h R_h hLRh_disj hLRh_univ
          (fun u v h => hWh_bip u v (hW'le h)),
          Finset.sum_congr rfl hW'_R, Finset.sum_const, smul_eq_mul]
      have hle_2q : W_high.edgeSet.ncard ≤ R_h.card * (2 * q) := by
        rw [hE_Wh]
        calc ∑ r ∈ R_h, W_high.degree r
            ≤ ∑ _r ∈ R_h, (2 * q) := Finset.sum_le_sum hR_hi
          _ = R_h.card * (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
      rw [hE_W']
      calc (W_high.edgeSet.ncard : ℝ)
          ≤ (R_h.card : ℝ) * (2 * (q : ℝ)) := by exact_mod_cast hle_2q
        _ ≤ (R_h.card : ℝ) * (2 * ((2 : ℝ) ^ 17 * (d' : ℝ))) := by gcongr
        _ ≤ (2 : ℝ) ^ 19 * ((R_h.card * d' : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            have hnn : 0 ≤ (R_h.card : ℝ) * (d' : ℝ) := by positivity
            calc (R_h.card : ℝ) * (2 * ((2 : ℝ) ^ 17 * (d' : ℝ)))
                = (2 : ℝ) ^ 18 * ((R_h.card : ℝ) * (d' : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ 19 * ((R_h.card : ℝ) * (d' : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnn
    have hW'_cont : W'.IsContained G₀ :=
      isContained_trans (isContained_of_le hW'le)
        (isContained_trans (inducedFin_isContained H S_high) (isContained_of_le hH_le))
    have hram_le : (sizeRamsey W' W' : ℝ) ≤ M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) :=
      le_trans (by exact_mod_cast sizeRamsey_mono_isContained hW'_cont) hS_ramsey
    have hW'_ub : (W'.edgeSet.ncard : ℝ) ≤
        (M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc (W_high.edgeSet.ncard : ℝ)
        ≤ (2 : ℝ) ^ 19 * (W'.edgeSet.ncard : ℝ) := hWh_le_W'
      _ ≤ (2 : ℝ) ^ 19 * ((M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ))) := by
          gcongr
      _ = ((2 : ℝ) ^ 19 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by ring
  · have hemp : S_high = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : W_high.edgeSet.ncard = 0 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e _
      rcases Quot.exists_rep e with ⟨⟨u, _⟩, _⟩
      have : S_high.card = 0 := by simp [hemp]
      exact Fin.elim0 (this ▸ u)
    rw [h0]; push_cast; positivity

/-- Low-degree branch bound in `band_edge_upper_bound`, extracted to stay well within heartbeats. -/
private lemma band_W_low_bound
    {K C_KB M₀ M₁ A_low B₁ : ℝ}
    {d₀ n₀ q d' d_thm7 : ℕ}
    (hCKB1 : 1 ≤ C_KB) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (hA_low : A_low = (2 : ℝ) ^ 20) (hB₁ : B₁ = 20 * C_KB)
    (hd'_def : d' = q / 2 ^ 16)
    (hd'_ge_16 : 16 ≤ d') (hd'_ge_thm7 : d_thm7 ≤ d')
    (hq_le_217d' : (q : ℝ) ≤ (2 : ℝ) ^ 17 * (d' : ℝ))
    (hlogd'_ge2 : 2 ≤ Real.log (d' : ℝ))
    (hlog_ratio : Real.log (d₀ : ℝ) ≤ 20 * Real.log (d' : ℝ))
    (h2ceil_le_d0K : 2 * (Nat.ceil ((d' : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (d₀ : ℝ) ^ K)
    (G₀ H : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    (L₀ R₀ S_j L_low R_j S_low : Finset (Fin n₀))
    (degS : Fin n₀ → ℕ)
    (hLR_disj : Disjoint L₀ R₀) (hH_le : H ≤ G₀)
    (hH_bip : ∀ u v, H.Adj u v →
      (u ∈ L₀ ∧ v ∈ R₀ ∧ q ≤ G₀.degree v ∧ G₀.degree v < 2 * q) ∨
      (v ∈ L₀ ∧ u ∈ R₀ ∧ q ≤ G₀.degree u ∧ G₀.degree u < 2 * q))
    (hS_loc : ∀ U : Finset (Fin n₀), (U.card : ℝ) ≤ (d₀ : ℝ) ^ K →
      ((inducedFin G₀ U).edgeSet.ncard : ℝ) ≤ C_KB * Real.log (d₀ : ℝ) * (U.card : ℝ))
    (hS_ramsey : (sizeRamsey G₀ G₀ : ℝ) ≤ M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ))
    (hdegS_def : ∀ v, degS v = (S_j.filter (H.Adj v)).card)
    (hSj_deg : ∀ v ∈ S_j, q / 128 ≤ degS v)
    (hLlow_sub : ∀ v ∈ L_low, v ∈ S_j ∧ (degS v : ℝ) ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9)
    (hRj_sub : ∀ v ∈ R_j, v ∈ S_j ∧ v ∈ R₀)
    (hSlow_sub : S_low ⊆ L_low ∪ R_j)
    (hSlow_deg : ∀ v ∈ S_low, (if v ∈ L₀ then degS v / 8 else d') ≤ (S_low.filter (H.Adj v)).card)
    (h7 : ∀ (d n : ℕ) (W : SimpleGraph (Fin n)) [DecidableRel W.Adj],
      d_thm7 ≤ d → 0 < n → (∀ v : Fin n, d ≤ W.degree v) →
      (∀ v : Fin n, (W.degree v : ℝ) ≤ A_low * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa9) →
      (∀ U : Finset (Fin n),
        (U.card : ℝ) ≤ 2 * (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) →
        ((inducedFin W U).edgeSet.ncard : ℝ) ≤ B₁ * Real.log (d : ℝ) * (U.card : ℝ)) →
      M₁ * (d : ℝ) * (W.edgeSet.ncard : ℝ) < (sizeRamsey W W : ℝ)) :
    ((inducedFin H S_low).edgeSet.ncard : ℝ) ≤
      (M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by
  let W_low : SimpleGraph (Fin S_low.card) := inducedFin H S_low
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hκpos : (0 : ℝ) < kappa9 := by dsimp [kappa9]; norm_num
  by_cases hne : S_low.Nonempty
  · have hram : M₁ * (d' : ℝ) * (W_low.edgeSet.ncard : ℝ) < (sizeRamsey W_low W_low : ℝ) := by
      refine h7 d' S_low.card W_low hd'_ge_thm7 (Finset.card_pos.mpr hne) ?_ ?_ ?_
      · intro i
        rw [inducedFin_degree_eq]
        let v := S_low.orderEmbOfFin rfl i
        have hv : v ∈ S_low := S_low.orderEmbOfFin_mem rfl i
        have hdeg := hSlow_deg v hv
        by_cases hvL : v ∈ L₀
        · simp only [ite_eq_left hvL] at hdeg
          have hvS : v ∈ S_j := by
            rcases Finset.mem_union.mp (hSlow_sub hv) with h1 | h2
            · exact (hLlow_sub v h1).1
            · exact (hRj_sub v h2).1
          have hq128 : q / 128 ≤ degS v := hSj_deg v hvS
          have : d' ≤ degS v / 8 := by omega
          exact le_trans this hdeg
        · simp only [ite_eq_right hvL] at hdeg
          exact hdeg
      · intro i
        rw [inducedFin_degree_eq]
        let v := S_low.orderEmbOfFin rfl i
        have hv : v ∈ S_low := S_low.orderEmbOfFin_mem rfl i
        have hlog_ge1 : (1 : ℝ) ≤ (Real.log (d' : ℝ)) ^ kappa9 :=
          Real.one_le_rpow (by linarith) hκpos.le
        rcases Finset.mem_union.mp (hSlow_sub hv) with hvL | hvR
        · have hle_degS : (S_low.filter (H.Adj v)).card ≤ degS v := by
            rw [hdegS_def]
            refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
            intro x hx
            rcases Finset.mem_union.mp (hSlow_sub hx) with h1 | h2
            · exact (hLlow_sub x h1).1
            · exact (hRj_sub x h2).1
          have hthr : (degS v : ℝ) ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9 := (hLlow_sub v hvL).2
          have hlogq : Real.log (q : ℝ) ≤ 20 * Real.log (d' : ℝ) := by
            have hlog217 : Real.log ((2 : ℝ) ^ 17) ≤ 17 * Real.log (d' : ℝ) := by
              rw [Real.log_pow]
              have h2d : Real.log 2 ≤ Real.log (d' : ℝ) :=
                Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ d' by omega))
              have h17 : ((17 : ℕ) : ℝ) * Real.log 2 = 17 * Real.log 2 := by norm_num
              linarith
            calc Real.log (q : ℝ)
                ≤ Real.log ((2 : ℝ) ^ 17 * (d' : ℝ)) :=
                  Real.log_le_log hq_pos hq_le_217d'
              _ = Real.log ((2 : ℝ) ^ 17) + Real.log (d' : ℝ) :=
                  Real.log_mul (by positivity) hd'_pos.ne'
              _ ≤ 20 * Real.log (d' : ℝ) := by linarith
          have h20k : (20 : ℝ) ^ kappa9 ≤ 2 := by
            have h1 : (20 : ℝ) ^ kappa9 ≤ (20 : ℝ) ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [kappa9]; norm_num)
            have h5 : (20 : ℝ) ^ ((1 : ℝ) / 5) ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            have hsimp : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          have hlog_nn : 0 ≤ Real.log (d' : ℝ) := by linarith
          calc ((S_low.filter (H.Adj v)).card : ℝ)
              ≤ (degS v : ℝ) := by exact_mod_cast hle_degS
            _ ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9 := hthr
            _ ≤ ((2 : ℝ) ^ 17 * (d' : ℝ)) * (20 * Real.log (d' : ℝ)) ^ kappa9 := by gcongr
            _ = (2 : ℝ) ^ 17 * (20 : ℝ) ^ kappa9 * (d' : ℝ) *
                  (Real.log (d' : ℝ)) ^ kappa9 := by
                rw [Real.mul_rpow (by norm_num) hlog_nn]; ring
            _ ≤ A_low * (d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9 := by
                rw [hA_low]
                have hmul : (2 : ℝ) ^ 17 * (20 : ℝ) ^ kappa9 ≤ (2 : ℝ) ^ 20 := by linarith
                have hnn : 0 ≤ (d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9 := by positivity
                calc (2 : ℝ) ^ 17 * (20 : ℝ) ^ kappa9 * (d' : ℝ) *
                      (Real.log (d' : ℝ)) ^ kappa9
                    = ((2 : ℝ) ^ 17 * (20 : ℝ) ^ kappa9) *
                        ((d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9) := by ring
                  _ ≤ (2 : ℝ) ^ 20 * ((d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9) :=
                      mul_le_mul_of_nonneg_right hmul hnn
                  _ = (2 : ℝ) ^ 20 * (d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9 := by ring
        · have hvR : v ∈ R₀ := (hRj_sub v hvR).2
          have hle_2q : (S_low.filter (H.Adj v)).card ≤ 2 * q := by
            by_cases hneN : (S_low.filter (H.Adj v)).Nonempty
            · rcases hneN with ⟨w, hw⟩
              have hadj := (Finset.mem_filter.mp hw).2
              have hlt2q : G₀.degree v < 2 * q := by
                rcases hH_bip v w hadj with ⟨hvL, _, _, _⟩ | ⟨_, _, _, hhi⟩
                · exact (Finset.disjoint_left.mp hLR_disj hvL hvR).elim
                · exact hhi
              have hsubN : S_low.filter (H.Adj v) ⊆ G₀.neighborFinset v := fun x hx =>
                (SimpleGraph.mem_neighborFinset _ _ _).mpr
                  (hH_le (Finset.mem_filter.mp hx).2)
              calc (S_low.filter (H.Adj v)).card
                  ≤ (G₀.neighborFinset v).card := Finset.card_le_card hsubN
                _ = G₀.degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
                _ ≤ 2 * q := hlt2q.le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hneN, Finset.card_empty]
              exact Nat.zero_le _
          calc ((S_low.filter (H.Adj v)).card : ℝ)
              ≤ 2 * (q : ℝ) := by exact_mod_cast hle_2q
            _ ≤ 2 * ((2 : ℝ) ^ 17 * (d' : ℝ)) := by linarith
            _ ≤ A_low * (d' : ℝ) * 1 := by rw [hA_low]; linarith
            _ ≤ A_low * (d' : ℝ) * (Real.log (d' : ℝ)) ^ kappa9 := by
                rw [hA_low]; exact mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      · intro U hU
        have hle1 := inducedFin_inducedFin_edgeSet_ncard_le hH_le S_low U
        let V := U.image (S_low.orderEmbOfFin rfl).toEmbedding
        have hVcard : V.card = U.card :=
          Finset.card_image_of_injective U (S_low.orderEmbOfFin rfl).injective
        have hlocV := hS_loc V (by rw [hVcard]; exact le_trans hU h2ceil_le_d0K)
        calc ((inducedFin W_low U).edgeSet.ncard : ℝ)
            ≤ ((inducedFin G₀ V).edgeSet.ncard : ℝ) := by exact_mod_cast hle1
          _ ≤ C_KB * Real.log (d₀ : ℝ) * (V.card : ℝ) := hlocV
          _ ≤ C_KB * (20 * Real.log (d' : ℝ)) * (U.card : ℝ) := by rw [hVcard]; gcongr
          _ = B₁ * Real.log (d' : ℝ) * (U.card : ℝ) := by rw [hB₁]; ring
    have hW_cont : W_low.IsContained G₀ :=
      isContained_trans (inducedFin_isContained H S_low) (isContained_of_le hH_le)
    have hram_le : (sizeRamsey W_low W_low : ℝ) ≤ M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) :=
      le_trans (by exact_mod_cast sizeRamsey_mono_isContained hW_cont) hS_ramsey
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · have hemp : S_low = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : W_low.edgeSet.ncard = 0 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e _
      rcases Quot.exists_rep e with ⟨⟨u, _⟩, _⟩
      have : S_low.card = 0 := by simp [hemp]
      exact Fin.elim0 (this ▸ u)
    rw [h0]; push_cast; positivity

/-- Per-band edge upper bound combining weighted peeling, Theorem 7.1, LLL, and Theorem 8.1. -/
private lemma band_edge_upper_bound
    {B K C_KB M₀ M₁ A_low B₁ B_hi τ x_logτ : ℝ}
    {d₀ n₀ q d_thm7 d_thm8 d_lll : ℕ}
    (hB : 1 ≤ B) (hK : B + 2 ≤ K) (hCKB1 : 1 ≤ C_KB)
    (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (hA_low : A_low = (2 : ℝ) ^ 20) (hB₁ : B₁ = 20 * C_KB)
    (hB_hi : B_hi = B + 2) (hτ : τ = kappa9 / 2)
    (hd7_16 : 16 ≤ d_thm7)
    (hd₀_large : 2 ^ 20 ≤ d₀) (hd0_lll : d_lll ≤ d₀)
    (hq_ge : d₀ / 4 ≤ q) (hd'_ge_thm7 : d_thm7 ≤ q / 2 ^ 16)
    (hd'_ge_thm8 : d_thm8 ≤ q / 2 ^ 16)
    (hx_logτ_le : Nat.ceil x_logτ ≤ q / 2 ^ 16)
    (h219_le : Nat.ceil ((2 : ℝ) ^ (19 * (B + 1))) ≤ q / 2 ^ 16)
    (G₀ H : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    (L₀ R₀ S_j : Finset (Fin n₀))
    (hLR_disj : Disjoint L₀ R₀) (hLR_univ : L₀ ∪ R₀ = Finset.univ)
    (hH_le : H ≤ G₀)
    (hH_bip : ∀ u v, H.Adj u v →
      (u ∈ L₀ ∧ v ∈ R₀ ∧ q ≤ G₀.degree v ∧ G₀.degree v < 2 * q) ∨
      (v ∈ L₀ ∧ u ∈ R₀ ∧ q ≤ G₀.degree u ∧ G₀.degree u < 2 * q))
    (hG₀_max : ∀ v : Fin n₀, (G₀.degree v : ℝ) ≤ (d₀ : ℝ) ^ (B + 1))
    (hS_loc : ∀ U : Finset (Fin n₀), (U.card : ℝ) ≤ (d₀ : ℝ) ^ K →
      ((inducedFin G₀ U).edgeSet.ncard : ℝ) ≤ C_KB * Real.log (d₀ : ℝ) * (U.card : ℝ))
    (hS_ramsey : (sizeRamsey G₀ G₀ : ℝ) ≤ M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ))
    (hSj_deg : ∀ v ∈ S_j, q / 128 ≤ (S_j.filter (H.Adj v)).card)
    (h7 : ∀ (d n : ℕ) (W : SimpleGraph (Fin n)) [DecidableRel W.Adj],
      d_thm7 ≤ d → 0 < n → (∀ v : Fin n, d ≤ W.degree v) →
      (∀ v : Fin n, (W.degree v : ℝ) ≤ A_low * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa9) →
      (∀ U : Finset (Fin n),
        (U.card : ℝ) ≤ 2 * (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) →
        ((inducedFin W U).edgeSet.ncard : ℝ) ≤ B₁ * Real.log (d : ℝ) * (U.card : ℝ)) →
      M₁ * (d : ℝ) * (W.edgeSet.ncard : ℝ) < (sizeRamsey W W : ℝ))
    (h8 : ∀ (d n : ℕ) (W : SimpleGraph (Fin n)) [DecidableRel W.Adj]
      (L R : Finset (Fin n)), d_thm8 ≤ d → 0 < n →
      Disjoint L R → L ∪ R = Finset.univ →
      (∀ u v, W.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) →
      (∀ r ∈ R, W.degree r = d) →
      (∀ l ∈ L, (d : ℝ) * (Real.log (d : ℝ)) ^ τ ≤ (W.degree l : ℝ)) →
      (∀ v : Fin n, (W.degree v : ℝ) ≤ (d : ℝ) ^ B_hi) →
      (∀ U : Finset (Fin n), U.card ≤ d →
        ((inducedFin W U).edgeSet.ncard : ℝ) ≤ B₁ * Real.log (d : ℝ) * (U.card : ℝ)) →
      M₁ * (d : ℝ) * (W.edgeSet.ncard : ℝ) < (sizeRamsey W W : ℝ))
    (hlll_ev : ∀ d : ℕ, d_lll ≤ d →
      Real.exp 1 * Real.exp (-((1 : ℝ) / (2 ^ 27 : ℝ) * (d : ℝ))) *
        (2 * (d : ℝ) ^ (2 * (B + 1)) + 1) ≤ 1)
    (hlogτ_ev : ∀ x : ℝ, x_logτ ≤ x → (2 ^ 18 : ℝ) ≤ (Real.log x) ^ τ) :
    ((inducedFin H S_j).edgeSet.ncard : ℝ) ≤
      ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) /
        (M₁ * ((q / 2 ^ 16 : ℕ) : ℝ)) := by
  let d' : ℕ := q / 2 ^ 16
  have hκpos : 0 < kappa9 := by dsimp [kappa9]; positivity
  have hτpos : 0 < τ := by rw [hτ]; linarith
  have hd'_ge_16 : 16 ≤ d' := le_trans hd7_16 hd'_ge_thm7
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hd₀_ge1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show 1 ≤ d₀ by omega)
  have hq_le_217d' : (q : ℝ) ≤ (2 : ℝ) ^ 17 * (d' : ℝ) := by
    have h1 : q < (d' + 1) * 2 ^ 16 := by dsimp [d']; omega
    have h3 : q ≤ 2 ^ 17 * d' := by omega
    exact_mod_cast h3
  have hd0_le_219d' : (d₀ : ℝ) ≤ (2 : ℝ) ^ 19 * (d' : ℝ) := by
    have hq_nat : q ≤ 2 ^ 17 * d' := by exact_mod_cast hq_le_217d'
    have : d₀ ≤ 2 ^ 19 * d' := by omega
    exact_mod_cast this
  by_cases hE0 : (inducedFin H S_j).edgeSet.ncard = 0
  · rw [hE0]; push_cast; positivity
  have hq_le_poly : (q : ℝ) ≤ (d₀ : ℝ) ^ (B + 1) := by
    have hpos : 0 < H.edgeSet.ncard :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hE0) (inducedFin_edgeSet_ncard_le _ _)
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hpos
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases hH_bip u v he with ⟨_, _, hlo, _⟩ | ⟨_, _, hlo, _⟩
    · exact le_trans (by exact_mod_cast hlo) (hG₀_max v)
    · exact le_trans (by exact_mod_cast hlo) (hG₀_max u)
  have hd'_le_poly : (d' : ℝ) ≤ (d₀ : ℝ) ^ (B + 1) := by
    have : (d' : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.div_le_self q (2 ^ 16))
    exact le_trans this hq_le_poly
  have hlogd'_ge2 : (2 : ℝ) ≤ Real.log (d' : ℝ) := by
    have h16 : Real.exp 2 ≤ (d' : ℝ) := by
      have he1 := Real.exp_one_lt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 1 ≤ 3 := by linarith
      have h16' : (16 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge_16
      have he2_le : Real.exp 2 ≤ 9 := by
        rw [he2]
        calc Real.exp 1 * Real.exp 1 ≤ 3 * 3 := by gcongr
          _ = 9 := by norm_num
      linarith
    exact (Real.le_log_iff_exp_le hd'_pos).mpr h16
  have hlog_ratio : Real.log (d₀ : ℝ) ≤ 20 * Real.log (d' : ℝ) := by
    have hlog219 : Real.log ((2 : ℝ) ^ 19) ≤ 19 * Real.log (d' : ℝ) := by
      rw [Real.log_pow]
      have h2d : Real.log 2 ≤ Real.log (d' : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ d' by omega))
      have h19 : ((19 : ℕ) : ℝ) * Real.log 2 = 19 * Real.log 2 := by norm_num
      linarith
    calc Real.log (d₀ : ℝ)
        ≤ Real.log ((2 : ℝ) ^ 19 * (d' : ℝ)) := Real.log_le_log hd₀_pos hd0_le_219d'
      _ = Real.log ((2 : ℝ) ^ 19) + Real.log (d' : ℝ) :=
          Real.log_mul (by positivity) hd'_pos.ne'
      _ ≤ 20 * Real.log (d' : ℝ) := by linarith
  have hd'_le_d0K : (d' : ℝ) ≤ (d₀ : ℝ) ^ K :=
    le_trans hd'_le_poly (Real.rpow_le_rpow_of_exponent_le hd₀_ge1 (by linarith))
  have h2ceil_le_d0K : 2 * (Nat.ceil ((d' : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (d₀ : ℝ) ^ K := by
    have h1 : (d' : ℝ) ^ ((1 : ℝ) / 4) ≤ (d' : ℝ) := by
      have hd'1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show 1 ≤ d' by omega)
      calc (d' : ℝ) ^ ((1 : ℝ) / 4) ≤ (d' : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd'1 (by norm_num)
        _ = (d' : ℝ) := Real.rpow_one _
    have hceil : (Nat.ceil ((d' : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (d' : ℝ) + 1 := by
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (d' : ℝ) ^ ((1 : ℝ) / 4))).le
      linarith
    have h4d' : 2 * (Nat.ceil ((d' : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ 4 * (d' : ℝ) := by
      have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show 1 ≤ d' by omega)
      linarith
    have h4le : (4 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show 4 ≤ d₀ by omega)
    calc 2 * (Nat.ceil ((d' : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)
        ≤ 4 * (d' : ℝ) := h4d'
      _ ≤ (d₀ : ℝ) * (d₀ : ℝ) ^ (B + 1) := by gcongr
      _ = (d₀ : ℝ) ^ (B + 2) := by
          rw [mul_comm, ← Real.rpow_add_one hd₀_pos.ne']; congr 1; ring
      _ ≤ (d₀ : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hd₀_ge1 hK
  let L_j : Finset (Fin n₀) := S_j ∩ L₀
  let R_j : Finset (Fin n₀) := S_j ∩ R₀
  have hSj_eq : L_j ∪ R_j = S_j := by
    ext v
    simp only [L_j, R_j, Finset.mem_union, Finset.mem_inter]
    have hv : v ∈ L₀ ∨ v ∈ R₀ := by
      have := Finset.mem_univ v
      rw [← hLR_univ, Finset.mem_union] at this
      exact this
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hv with hL | hR; exact Or.inl ⟨h, hL⟩; exact Or.inr ⟨h, hR⟩
  have hLRj_disj : Disjoint L_j R_j :=
    hLR_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hH_bip_S : ∀ u v, H.Adj u v → (u ∈ L₀ ∧ v ∈ R₀) ∨ (u ∈ R₀ ∧ v ∈ L₀) := by
    intro u v h
    rcases hH_bip u v h with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
  let degS : Fin n₀ → ℕ := fun v => (S_j.filter (H.Adj v)).card
  have hdegS_L : ∀ u ∈ L_j, degS u = (R_j.filter (H.Adj u)).card := by
    intro u hu
    dsimp only [degS]; congr 1; ext v
    simp only [Finset.mem_filter, R_j, Finset.mem_inter]
    constructor
    · rintro ⟨hvS, hadj⟩
      rcases hH_bip_S u v hadj with ⟨_, hvR⟩ | ⟨huR, _⟩
      · exact ⟨⟨hvS, hvR⟩, hadj⟩
      · exact (Finset.disjoint_left.mp hLR_disj (Finset.mem_inter.mp hu).2 huR).elim
    · rintro ⟨⟨hvS, _⟩, hadj⟩; exact ⟨hvS, hadj⟩
  have hdegS_R : ∀ v ∈ R_j, degS v = (L_j.filter (H.Adj v)).card := by
    intro v hv
    dsimp only [degS]; congr 1; ext u
    simp only [Finset.mem_filter, L_j, Finset.mem_inter]
    constructor
    · rintro ⟨huS, hadj⟩
      rcases hH_bip_S v u hadj with ⟨hvL, _⟩ | ⟨_, huL⟩
      · exact (Finset.disjoint_left.mp hLR_disj hvL (Finset.mem_inter.mp hv).2).elim
      · exact ⟨⟨huS, huL⟩, hadj⟩
    · rintro ⟨⟨huS, _⟩, hadj⟩; exact ⟨huS, hadj⟩
  have hE_eq_sums : (inducedFin H S_j).edgeSet.ncard = ∑ u ∈ L_j, degS u ∧
      (inducedFin H S_j).edgeSet.ncard = ∑ v ∈ R_j, degS v := by
    have h2 := two_mul_inducedFin_edgeSet_ncard H S_j
    rw [← hSj_eq, Finset.sum_union hLRj_disj] at h2
    simp_rw [hSj_eq] at h2
    have hsum_eq : ∑ u ∈ L_j, degS u = ∑ v ∈ R_j, degS v := by
      rw [Finset.sum_congr rfl hdegS_L, Finset.sum_congr rfl hdegS_R]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : H.Adj u v
      · simp [h, h.symm]
      · have h' : ¬H.Adj v u := fun h1 => h h1.symm
        simp [h, h']
    have h2_eq : (inducedFin H S_j).edgeSet.ncard = (inducedFin H (L_j ∪ R_j)).edgeSet.ncard := by
      rw [hSj_eq]
    have h2' : 2 * (inducedFin H S_j).edgeSet.ncard =
        (∑ u ∈ L_j, degS u) + (∑ v ∈ R_j, degS v) := by
      dsimp only [degS]; rw [h2_eq]; exact h2
    exact ⟨by omega, by omega⟩
  have hE_eq_sumL := hE_eq_sums.1
  have hE_eq_sumR := hE_eq_sums.2
  have hRj_bound : R_j.card * (q / 128) ≤ (inducedFin H S_j).edgeSet.ncard := by
    rw [hE_eq_sumR]
    calc R_j.card * (q / 128)
        = ∑ _v ∈ R_j, (q / 128) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ R_j, degS v := Finset.sum_le_sum fun v hv => hSj_deg v (Finset.mem_inter.mp hv).1
  let thr : ℝ := (q : ℝ) * (Real.log (q : ℝ)) ^ kappa9
  let L_low : Finset (Fin n₀) := L_j.filter (fun u => (degS u : ℝ) ≤ thr)
  let L_high : Finset (Fin n₀) := L_j.filter (fun u => thr < (degS u : ℝ))
  have hL_split : L_low ∪ L_high = L_j := by
    ext u; simp only [L_low, L_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt (degS u : ℝ) thr with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hL_disj : Disjoint L_low L_high := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    linarith
  have hE_sub_eq : ∀ A ⊆ L_j, (inducedFin H (A ∪ R_j)).edgeSet.ncard = ∑ u ∈ A, degS u := by
    intro A hA
    have h2 := two_mul_inducedFin_edgeSet_ncard H (A ∪ R_j)
    have hdisjA : Disjoint A R_j := hLRj_disj.mono_left hA
    rw [Finset.sum_union hdisjA] at h2
    have hAu : ∀ u ∈ A, ((A ∪ R_j).filter (H.Adj u)).card = (R_j.filter (H.Adj u)).card := by
      intro u hu
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, hadj⟩
        · exfalso
          rcases hH_bip_S u v hadj with ⟨_, hvR⟩ | ⟨huR, _⟩
          · exact Finset.disjoint_left.mp hLR_disj (Finset.mem_inter.mp (hA hv)).2 hvR
          · exact Finset.disjoint_left.mp hLR_disj (Finset.mem_inter.mp (hA hu)).2 huR
        · exact ⟨hv, hadj⟩
      · rintro ⟨hv, hadj⟩; exact ⟨Or.inr hv, hadj⟩
    have hRv : ∀ v ∈ R_j, ((A ∪ R_j).filter (H.Adj v)).card = (A.filter (H.Adj v)).card := by
      intro v hv
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, hadj⟩
        · exact ⟨hu, hadj⟩
        · exfalso
          rcases hH_bip_S v u hadj with ⟨hvL, _⟩ | ⟨_, huL⟩
          · exact Finset.disjoint_left.mp hLR_disj hvL (Finset.mem_inter.mp hv).2
          · exact Finset.disjoint_left.mp hLR_disj huL (Finset.mem_inter.mp hu).2
      · rintro ⟨hu, hadj⟩; exact ⟨Or.inl hu, hadj⟩
    have heq : ∑ u ∈ A, (R_j.filter (H.Adj u)).card = ∑ v ∈ R_j, (A.filter (H.Adj v)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : H.Adj u v
      · simp [h, h.symm]
      · have h' : ¬H.Adj v u := fun h1 => h h1.symm
        simp [h, h']
    have hAdeg : ∑ u ∈ A, (R_j.filter (H.Adj u)).card = ∑ u ∈ A, degS u :=
      Finset.sum_congr rfl fun u hu => (hdegS_L u (hA hu)).symm
    rw [Finset.sum_congr rfl hAu, Finset.sum_congr rfl hRv] at h2
    omega
  have hE_low_eq : (inducedFin H (L_low ∪ R_j)).edgeSet.ncard = ∑ u ∈ L_low, degS u :=
    hE_sub_eq L_low (Finset.filter_subset _ _)
  have hE_high_eq : (inducedFin H (L_high ∪ R_j)).edgeSet.ncard = ∑ u ∈ L_high, degS u :=
    hE_sub_eq L_high (Finset.filter_subset _ _)
  let wt : Fin n₀ → ℕ := fun v => if v ∈ L₀ then degS v / 8 else d'
  rcases exists_weighted_peeled_core_nat H (L_low ∪ R_j) wt with
    ⟨S_low, hSlow_sub, hSlow_deg, hSlow_loss⟩
  rcases exists_weighted_peeled_core_nat H (L_high ∪ R_j) wt with
    ⟨S_high, hShigh_sub, hShigh_deg, hShigh_loss⟩
  have hE_split_peel : (3 : ℝ) / 4 * ((inducedFin H S_j).edgeSet.ncard : ℝ) ≤
      ((inducedFin H S_low).edgeSet.ncard : ℝ) + ((inducedFin H S_high).edgeSet.ncard : ℝ) := by
    have hloss_sub : ∀ A ⊆ L_j, ∀ T : Finset (Fin n₀),
        ∑ v ∈ (A ∪ R_j) \ T, (wt v - 1) ≤ (∑ u ∈ A, degS u / 8) + R_j.card * d' := by
      intro A hA T
      have hdisj1 : Disjoint A R_j := hLRj_disj.mono_left hA
      calc ∑ v ∈ (A ∪ R_j) \ T, (wt v - 1)
          ≤ ∑ v ∈ A ∪ R_j, (wt v - 1) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = (∑ u ∈ A, (wt u - 1)) + (∑ v ∈ R_j, (wt v - 1)) := Finset.sum_union hdisj1
        _ ≤ (∑ u ∈ A, degS u / 8) + (∑ _v ∈ R_j, d') := by
            refine add_le_add (Finset.sum_le_sum fun u hu => ?_) (Finset.sum_le_sum fun v hv => ?_)
            · have huL : u ∈ L₀ := (Finset.mem_inter.mp (hA hu)).2
              simp [wt, huL]
            · have hvR : v ∈ R₀ := (Finset.mem_inter.mp hv).2
              have hvnotL : v ∉ L₀ := fun h => Finset.disjoint_left.mp hLR_disj h hvR
              simp [wt, hvnotL]
        _ = (∑ u ∈ A, degS u / 8) + R_j.card * d' := by rw [Finset.sum_const, smul_eq_mul]
    have hloss_low := hloss_sub L_low (Finset.filter_subset _ _) S_low
    have hloss_high := hloss_sub L_high (Finset.filter_subset _ _) S_high
    have hsumL_div8 : (∑ u ∈ L_low, ((degS u / 8 : ℕ) : ℝ)) +
        (∑ u ∈ L_high, ((degS u / 8 : ℕ) : ℝ)) ≤ ((inducedFin H S_j).edgeSet.ncard : ℝ) / 8 := by
      have h1 : ∀ u, ((degS u / 8 : ℕ) : ℝ) ≤ (degS u : ℝ) / 8 := by
        intro u
        have : ((degS u / 8 : ℕ) : ℝ) * 8 ≤ (degS u : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self (degS u) 8)
        linarith
      have hsum_combine : (∑ u ∈ L_low, (degS u : ℝ)) + (∑ u ∈ L_high, (degS u : ℝ)) =
          ((inducedFin H S_j).edgeSet.ncard : ℝ) := by
        rw [← Finset.sum_union hL_disj, hL_split]
        exact_mod_cast hE_eq_sumL.symm
      calc (∑ u ∈ L_low, ((degS u / 8 : ℕ) : ℝ)) + (∑ u ∈ L_high, ((degS u / 8 : ℕ) : ℝ))
          ≤ (∑ u ∈ L_low, (degS u : ℝ) / 8) + (∑ u ∈ L_high, (degS u : ℝ) / 8) :=
            add_le_add (Finset.sum_le_sum fun u _ => h1 u) (Finset.sum_le_sum fun u _ => h1 u)
        _ = ((∑ u ∈ L_low, (degS u : ℝ)) + (∑ u ∈ L_high, (degS u : ℝ))) / 8 := by
            rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        _ = ((inducedFin H S_j).edgeSet.ncard : ℝ) / 8 := by rw [hsum_combine]
    have hR_loss : 2 * ((R_j.card : ℝ) * (d' : ℝ)) ≤
        ((inducedFin H S_j).edgeSet.ncard : ℝ) / 16 := by
      have h2 : 2 * (R_j.card * d') * 16 ≤ R_j.card * (q / 128) := by
        have : 2 * d' * 16 ≤ q / 128 := by dsimp [d']; omega
        calc 2 * (R_j.card * d') * 16 = R_j.card * (2 * d' * 16) := by ring
          _ ≤ R_j.card * (q / 128) := Nat.mul_le_mul_left _ this
      have h3R : 2 * ((R_j.card : ℝ) * (d' : ℝ)) * 16 ≤ ((inducedFin H S_j).edgeSet.ncard : ℝ) := by
        exact_mod_cast (le_trans h2 hRj_bound)
      linarith
    have hsum_low_high : ((inducedFin H S_j).edgeSet.ncard : ℝ) =
        ((inducedFin H (L_low ∪ R_j)).edgeSet.ncard : ℝ) +
        ((inducedFin H (L_high ∪ R_j)).edgeSet.ncard : ℝ) := by
      rw [hE_low_eq, hE_high_eq, hE_eq_sumL, ← hL_split, Finset.sum_union hL_disj]
      push_cast; ring
    have hL1 : ((inducedFin H (L_low ∪ R_j)).edgeSet.ncard : ℝ) ≤
        ((inducedFin H S_low).edgeSet.ncard : ℝ) +
          (∑ u ∈ L_low, ((degS u / 8 : ℕ) : ℝ)) + (R_j.card : ℝ) * (d' : ℝ) := by
      have hnat := le_trans hSlow_loss (Nat.add_le_add_left hloss_low _)
      rw [← add_assoc] at hnat
      have hR : ((inducedFin H (L_low ∪ R_j)).edgeSet.ncard : ℝ) ≤
          ((inducedFin H S_low).edgeSet.ncard : ℝ) +
          ((∑ u ∈ L_low, degS u / 8 : ℕ) : ℝ) + ((R_j.card * d' : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul] at hR
      exact hR
    have hH1 : ((inducedFin H (L_high ∪ R_j)).edgeSet.ncard : ℝ) ≤
        ((inducedFin H S_high).edgeSet.ncard : ℝ) +
          (∑ u ∈ L_high, ((degS u / 8 : ℕ) : ℝ)) + (R_j.card : ℝ) * (d' : ℝ) := by
      have hnat := le_trans hShigh_loss (Nat.add_le_add_left hloss_high _)
      rw [← add_assoc] at hnat
      have hR : ((inducedFin H (L_high ∪ R_j)).edgeSet.ncard : ℝ) ≤
          ((inducedFin H S_high).edgeSet.ncard : ℝ) +
          ((∑ u ∈ L_high, degS u / 8 : ℕ) : ℝ) + ((R_j.card * d' : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul] at hR
      exact hR
    linarith
  let W_low : SimpleGraph (Fin S_low.card) := inducedFin H S_low
  have hW_low_bound : (W_low.edgeSet.ncard : ℝ) ≤
      (M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) :=
    band_W_low_bound hCKB1 hM₀ hM₁ hA_low hB₁ rfl hd'_ge_16 hd'_ge_thm7
      hq_le_217d' hlogd'_ge2 hlog_ratio h2ceil_le_d0K
      G₀ H L₀ R₀ S_j L_low R_j S_low degS hLR_disj hH_le hH_bip
      hS_loc hS_ramsey (fun _ => rfl) hSj_deg
      (fun v hv => ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
        (Finset.mem_filter.mp hv).2⟩)
      (fun _ hv => Finset.mem_inter.mp hv) hSlow_sub hSlow_deg h7
  let W_high : SimpleGraph (Fin S_high.card) := inducedFin H S_high
  have hW_high_bound : (W_high.edgeSet.ncard : ℝ) ≤
      ((2 : ℝ) ^ 19 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) :=
    band_W_high_bound hB hCKB1 hM₀ hM₁ hB₁ hB_hi hτ rfl rfl hd₀_large
      hd'_ge_16 hd'_ge_thm8 hd0_lll hq_ge hx_logτ_le h219_le
      hq_le_217d' hd0_le_219d' hq_le_poly hlogd'_ge2 hlog_ratio hd'_le_d0K
      G₀ H L₀ R₀ L_high R_j S_high degS hLR_disj hLR_univ hH_le hH_bip
      hG₀_max hS_loc hS_ramsey hShigh_sub (fun _ hv => (Finset.mem_inter.mp hv).2)
      (fun _ hu => (Finset.mem_filter.mp hu).2) hShigh_deg h8 hlll_ev hlogτ_ev
  have hsum_ub : (W_low.edgeSet.ncard : ℝ) + (W_high.edgeSet.ncard : ℝ) ≤
      ((1 + (2 : ℝ) ^ 19) * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by
    have hadd : (M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) +
        ((2 : ℝ) ^ 19 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) =
        ((1 + (2 : ℝ) ^ 19) * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by ring
    linarith only [hW_low_bound, hW_high_bound, hadd]
  have h43 : (4 : ℝ) / 3 * (1 + (2 : ℝ) ^ 19) ≤ (2 : ℝ) ^ 21 := by norm_num
  have hnn : 0 ≤ (M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by positivity
  calc ((inducedFin H S_j).edgeSet.ncard : ℝ)
      ≤ (4 : ℝ) / 3 * ((W_low.edgeSet.ncard : ℝ) + (W_high.edgeSet.ncard : ℝ)) := by
        linarith only [hE_split_peel]
    _ ≤ (4 : ℝ) / 3 * (((1 + (2 : ℝ) ^ 19) * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) /
          (M₁ * (d' : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_ub (by norm_num)
    _ = ((4 : ℝ) / 3 * (1 + (2 : ℝ) ^ 19)) *
          ((M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ 21 * ((M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ))) :=
        mul_le_mul_of_nonneg_right h43 hnn
    _ = ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) / (M₁ * (d' : ℝ)) := by ring

/-- The polynomial-degree theorem (combining Sections 4, 5–6, 7, 8, and 9). -/
theorem main_poly_degree_sizeRamsey
    (hloc_sparse : LocalSparsityReductionHyp)
    (hprop62 : RefinedClassDiversityHyp)
    (hthm7 : NarrowDegreeHyp)
    (hthm8 : IncidenceHyp) :
    ∀ B M : ℝ, 1 ≤ B → 1 ≤ M → ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n → (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ B) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  intro B M hB hM
  -- Choose local-sparsity exponent `K := 10 * (B + 2) ^ 2 + 1`
  let K : ℝ := 10 * (B + 2) ^ 2 + 1
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith
  rcases hloc_sparse K B M hK1 hB hM with ⟨C_KB, d_ls, hCKB1, hd_ls16, hls⟩
  -- Constants for Theorems 7.1 and 8.1
  let M₀ : ℝ := 20 * M
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; linarith
  let M₁ : ℝ := (2 : ℝ) ^ 48 * M₀
  have hM₁ : 1 ≤ M₁ := by dsimp [M₁]; nlinarith
  let A_low : ℝ := (2 : ℝ) ^ 20
  have hA_low : 1 ≤ A_low := by dsimp [A_low]; norm_num
  let B₁ : ℝ := 20 * C_KB
  have hB₁ : 1 ≤ B₁ := by dsimp [B₁]; linarith
  let B_hi : ℝ := B + 2
  have hB_hi : 1 ≤ B_hi := by dsimp [B_hi]; linarith
  let τ : ℝ := kappa9 / 2
  have hκpos : 0 < kappa9 := by dsimp [kappa9]; positivity
  have hτpos : 0 < τ := by dsimp [τ]; linarith
  rcases hthm7 hprop62 A_low B₁ M₁ hA_low hB₁ hM₁ with ⟨d_thm7, hd7_16, h7⟩
  rcases hthm8 hprop62 B_hi B₁ M₁ τ hB_hi (by linarith) hM₁ hτpos with ⟨d_thm8, hd8_16, h8⟩
  -- Asymptotic thresholds for `d₀ = d / 4`
  rcases eventually_lll_exp_poly ((1 : ℝ) / (2 ^ 27 : ℝ)) (B + 1) (by positivity)
    (by linarith) with ⟨d_lll, hlll_ev⟩
  rcases eventually_log_rpow_ge (2 ^ 18 : ℝ) τ hτpos with ⟨x_logτ, hlogτ_ev⟩
  -- Choose a single large `d_min` covering all thresholds
  let d_cut : ℕ := max (max d_ls (2 ^ 22))
    (max (2 ^ 20 * max d_thm7 d_thm8) (max (4 * d_lll) (2 ^ 22 * (Nat.ceil x_logτ + 16))))
  -- Also ensure `(5 : ℝ) ^ B ≤ (d₀ : ℝ)` and `2 ^ 18 * 2 ^ (19 * (B + 1)) ≤ d₀`
  let d_pow : ℕ := max (Nat.ceil ((5 : ℝ) ^ B) + 1)
    (max (2 ^ 18 * (Nat.ceil ((2 : ℝ) ^ (19 * (B + 1))) + 1)) (2 ^ 25))
  let d_final : ℕ := max d_cut (4 * d_pow)
  refine ⟨d_final, by omega, ?_⟩
  intro d n G _ hd hn hmin hmax
  by_contra hle_ramsey
  push Not at hle_ramsey
  -- Step 1: Apply local sparsity reduction (Prop 4.5)
  have hd_ls : d_ls ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hd)
  rcases hls d n G hd_ls hn hmin hmax hle_ramsey with
    ⟨S, hSne, hS_edges, hS_min, hS_max, hS_loc, hS_ramsey⟩
  let d₀ : ℕ := d / 4
  let n₀ : ℕ := S.card
  let G₀ : SimpleGraph (Fin n₀) := inducedFin G S
  have hn₀ : 0 < n₀ := Finset.card_pos.mpr hSne
  have hd₀_ge_pow : d_pow ≤ d₀ := by
    have : 4 * d_pow ≤ d := le_trans (le_max_right _ _) hd
    omega
  have hd₀_large : 2 ^ 20 ≤ d₀ := by
    have : 2 ^ 25 ≤ d_pow := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have hd₀_ge_16 : 16 ≤ d₀ := by omega
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hd₀_ge1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show 1 ≤ d₀ by omega)
  have h5B_le : (5 : ℝ) ^ B ≤ (d₀ : ℝ) := by
    have h1 : Nat.ceil ((5 : ℝ) ^ B) + 1 ≤ d₀ := le_trans (le_max_left _ _) hd₀_ge_pow
    have h2 : (5 : ℝ) ^ B ≤ (Nat.ceil ((5 : ℝ) ^ B) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((5 : ℝ) ^ B) : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show _ ≤ d₀ by omega)
    linarith
  have hd_le_5d0 : (d : ℝ) ≤ 5 * (d₀ : ℝ) := by
    have : d ≤ 4 * d₀ + 3 := by omega
    have h3 : 3 ≤ d₀ := by omega
    have : d ≤ 5 * d₀ := by omega
    exact_mod_cast this
  -- Maximum degree of `G₀` is at most `d₀ ^ (B + 1)`
  have hG₀_max : ∀ v : Fin n₀, (G₀.degree v : ℝ) ≤ (d₀ : ℝ) ^ (B + 1) := by
    intro v
    calc (G₀.degree v : ℝ)
        ≤ (d : ℝ) ^ B := hS_max v
      _ ≤ (5 * (d₀ : ℝ)) ^ B := Real.rpow_le_rpow (by positivity) hd_le_5d0 (by linarith)
      _ = (5 : ℝ) ^ B * (d₀ : ℝ) ^ B := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (d₀ : ℝ) * (d₀ : ℝ) ^ B := by gcongr
      _ = (d₀ : ℝ) ^ (B + 1) := by
          rw [Real.rpow_add hd₀_pos, Real.rpow_one, mul_comm]
  have hG₀_edges_pos : (0 : ℝ) < (G₀.edgeSet.ncard : ℝ) := by
    have h1 := minDeg_mul_card_le_two_mul_edges G₀ hS_min
    have h2 : 0 < d₀ * n₀ := Nat.mul_pos (by omega) hn₀
    have h1' : d₀ * n₀ ≤ 2 * G₀.edgeSet.ncard := h1
    have h3 : 0 < G₀.edgeSet.ncard := by omega
    exact_mod_cast h3
  -- Step 2: Oriented bipartition `F₀ ≤ G₀`
  rcases exists_oriented_bipartite_subgraph G₀ with
    ⟨L₀, R₀, F₀, hLR_disj, hLR_univ, hF₀_le, hF₀_bip, hF₀_orient, hF₀_edges⟩
  -- Step 3: Dyadic banding by `G₀.degree` of right endpoints
  let J_max : ℕ := Nat.log 2 (n₀ + 1) + 2
  let bandG : ℕ → SimpleGraph (Fin n₀) := fun j =>
    { Adj := fun u v => F₀.Adj u v ∧
        ((u ∈ L₀ ∧ v ∈ R₀ ∧ 2 ^ j ≤ G₀.degree v ∧ G₀.degree v < 2 ^ (j + 1)) ∨
         (v ∈ L₀ ∧ u ∈ R₀ ∧ 2 ^ j ≤ G₀.degree u ∧ G₀.degree u < 2 ^ (j + 1)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, Or.symm h.2⟩⟩
      loopless := ⟨fun u h => F₀.loopless.irrefl u h.1⟩ }
  have hband_le_F₀ : ∀ j, bandG j ≤ F₀ := fun j _ _ h => h.1
  have hband_le_G₀ : ∀ j, bandG j ≤ G₀ := fun j => le_trans (hband_le_F₀ j) hF₀_le
  -- Every edge of `F₀` belongs to a unique `bandG j` for `j < J_max`
  have hband_sum : ∑ j ∈ Finset.range J_max, (bandG j).edgeSet.ncard = F₀.edgeSet.ncard := by
    have hdisj_e : (Finset.range J_max : Set ℕ).PairwiseDisjoint
        (fun j => (bandG j).edgeFinset) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      rcases he1.2 with ⟨huL, hvR, hlo1, hhi1⟩ | ⟨hvL, huR, hlo1, hhi1⟩
      · rcases he2.2 with ⟨_, _, hlo2, hhi2⟩ | ⟨hvL', _, _, _⟩
        · have : j₁ = j₂ := by
            by_contra hneq
            rcases lt_or_gt_of_ne hneq with hlt | hgt
            · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
              omega
            · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
              omega
          exact hne this
        · exact Finset.disjoint_left.mp hLR_disj hvL' hvR
      · rcases he2.2 with ⟨huL', _, _, _⟩ | ⟨_, _, hlo2, hhi2⟩
        · exact Finset.disjoint_left.mp hLR_disj huL' huR
        · have : j₁ = j₂ := by
            by_contra hneq
            rcases lt_or_gt_of_ne hneq with hlt | hgt
            · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
              omega
            · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
              omega
          exact hne this
    have hunion : (Finset.range J_max).biUnion (fun j => (bandG j).edgeFinset) =
        F₀.edgeFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_range, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨j, _, he⟩; exact SimpleGraph.edgeSet_mono (hband_le_F₀ j) he
      · intro he
        rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩
        rcases hF₀_bip u v he with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
        · have hdeg_pos : 0 < G₀.degree v := lt_of_lt_of_le (by omega) (hS_min v)
          let j := Nat.log 2 (G₀.degree v)
          have hlo : 2 ^ j ≤ G₀.degree v := Nat.pow_log_le_self 2 hdeg_pos.ne'
          have hhi : G₀.degree v < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          have hj : j < J_max := by
            have hle_n : G₀.degree v ≤ n₀ + 1 := by
              have hlt := G₀.degree_lt_card_verts (v := v)
              simp only [Fintype.card_fin] at hlt
              omega
            have : j ≤ Nat.log 2 (n₀ + 1) := Nat.log_mono_right hle_n
            omega
          exact ⟨j, hj, he, Or.inl ⟨huL, hvR, hlo, hhi⟩⟩
        · have hdeg_pos : 0 < G₀.degree u := lt_of_lt_of_le (by omega) (hS_min u)
          let j := Nat.log 2 (G₀.degree u)
          have hlo : 2 ^ j ≤ G₀.degree u := Nat.pow_log_le_self 2 hdeg_pos.ne'
          have hhi : G₀.degree u < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          have hj : j < J_max := by
            have hle_n : G₀.degree u ≤ n₀ + 1 := by
              have hlt := G₀.degree_lt_card_verts (v := u)
              simp only [Fintype.card_fin] at hlt
              omega
            have : j ≤ Nat.log 2 (n₀ + 1) := Nat.log_mono_right hle_n
            omega
          exact ⟨j, hj, he, Or.inr ⟨hvL, huR, hlo, hhi⟩⟩
    have hcard_eq : (∑ j ∈ Finset.range J_max, (bandG j).edgeFinset.card) =
        F₀.edgeFinset.card := by
      rw [← Finset.card_biUnion hdisj_e, hunion]
    have hnc : ∀ H : SimpleGraph (Fin n₀), H.edgeFinset.card = H.edgeSet.ncard := fun H => by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [← hnc F₀]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => (hnc (bandG j)).symm) ?_
    convert hcard_eq
  -- Active bands: any band `j` with an edge has `d₀ < 2 ^ (j + 1)`, hence `d₀ / 2 ≤ 2 ^ j`
  let j₀ : ℕ := Nat.log 2 (d₀ / 2)
  have hj₀_bound : d₀ / 4 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ d₀ / 2 := by
    have hpos : 0 < d₀ / 2 := by omega
    have h1 : 2 ^ j₀ ≤ d₀ / 2 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 : d₀ / 2 < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d₀ / 2)
    rw [pow_succ'] at h2
    exact ⟨by omega, h1⟩
  have hband_empty_lt : ∀ j < j₀, (bandG j).edgeSet.ncard = 0 := by
    intro j hj
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    have hpow_lt : 2 ^ (j + 1) ≤ d₀ / 2 := by
      calc 2 ^ (j + 1) ≤ 2 ^ j₀ := Nat.pow_le_pow_right (by norm_num) hj
        _ ≤ d₀ / 2 := hj₀_bound.2
    rcases he.2 with ⟨_, _, _, hhi⟩ | ⟨_, _, _, hhi⟩
    · dsimp only at hhi
      have hminv : d₀ ≤ G₀.degree v := hS_min v
      omega
    · dsimp only at hhi
      have hminu : d₀ ≤ G₀.degree u := hS_min u
      omega
  -- Step 4: For each band `j ≥ j₀`, peel at `q_j / 128`, split into low & high,
  -- apply Theorems 7.1 and 8.1 to get upper bound on `bandG j` surviving edges
  let actV : ℕ → Finset (Fin n₀) := fun j =>
    Finset.univ.filter (fun v => 0 < (bandG j).degree v)
  have hactV_edges : ∀ j, (inducedFin (bandG j) (actV j)).edgeSet.ncard =
      (bandG j).edgeSet.ncard := by
    intro j
    rw [inducedFin_edgeSet_ncard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    congr 1
    rw [Finset.filter_eq_self]
    intro e he v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr he⟩
    · exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr he.symm⟩
  -- For each band `j`, peel `(bandG j)` on `actV j` with threshold `2 ^ j / 128`
  have hband_peel : ∀ j, ∃ S_j ⊆ actV j,
      (∀ v ∈ S_j, 2 ^ j / 128 ≤ (S_j.filter ((bandG j).Adj v)).card) ∧
      (bandG j).edgeSet.ncard ≤
        (inducedFin (bandG j) S_j).edgeSet.ncard +
          (actV j \ S_j).card * (2 ^ j / 128) := by
    intro j
    rcases exists_weighted_peeled_core_nat (bandG j) (actV j) (fun _ => 2 ^ j / 128) with
      ⟨S_j, hsub, hdeg, hloss⟩
    refine ⟨S_j, hsub, hdeg, ?_⟩
    rw [hactV_edges j] at hloss
    have hsum_le : ∑ _v ∈ actV j \ S_j, (2 ^ j / 128 - 1) ≤
        (actV j \ S_j).card * (2 ^ j / 128) := by
      calc ∑ _v ∈ actV j \ S_j, (2 ^ j / 128 - 1)
          = (actV j \ S_j).card * (2 ^ j / 128 - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (actV j \ S_j).card * (2 ^ j / 128) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  choose S_b hSb_sub hSb_deg hSb_loss using hband_peel
  -- Bound total peeling loss across all bands `j < J_max`
  have hpeel_loss_total :
      (∑ j ∈ Finset.range J_max,
        ((actV j \ S_b j).card : ℝ) * ((2 ^ j / 128 : ℕ) : ℝ)) ≤
        (G₀.edgeSet.ncard : ℝ) / 32 := by
    have h1 : ∀ j, ((actV j \ S_b j).card : ℝ) * ((2 ^ j / 128 : ℕ) : ℝ) ≤
        ∑ v ∈ actV j, ((2 ^ j : ℕ) : ℝ) / 128 := by
      intro j
      calc ((actV j \ S_b j).card : ℝ) * ((2 ^ j / 128 : ℕ) : ℝ)
          ≤ ((actV j).card : ℝ) * (((2 ^ j : ℕ) : ℝ) / 128) := by
            have hc : (actV j \ S_b j).card ≤ (actV j).card :=
              Finset.card_le_card Finset.sdiff_subset
            have hd : ((2 ^ j / 128 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) / 128 := by
              have : ((2 ^ j / 128 : ℕ) : ℝ) * 128 ≤ ((2 ^ j : ℕ) : ℝ) := by
                exact_mod_cast (Nat.div_mul_le_self (2 ^ j) 128)
              linarith
            have hcR : ((actV j \ S_b j).card : ℝ) ≤ ((actV j).card : ℝ) := by exact_mod_cast hc
            gcongr
        _ = ∑ _v ∈ actV j, ((2 ^ j : ℕ) : ℝ) / 128 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ j ∈ Finset.range J_max,
          ((actV j \ S_b j).card : ℝ) * ((2 ^ j / 128 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range J_max, ∑ v ∈ actV j, ((2 ^ j : ℕ) : ℝ) / 128 :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = ∑ j ∈ Finset.range J_max, ∑ v : Fin n₀,
            if v ∈ actV j then ((2 ^ j : ℕ) : ℝ) / 128 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : Fin n₀, ∑ j ∈ Finset.range J_max,
            if v ∈ actV j then ((2 ^ j : ℕ) : ℝ) / 128 else 0 := Finset.sum_comm
      _ ≤ ∑ v : Fin n₀, (2 * (G₀.degree v : ℝ) / 128) := by
          refine Finset.sum_le_sum fun v _ => ?_
          -- If `v ∈ actV j`, then `2 ^ j ≤ G₀.degree v`!
          have hv_mem : ∀ j, v ∈ actV j → 2 ^ j ≤ G₀.degree v := by
            intro j hv
            have hpos : 0 < (bandG j).degree v := (Finset.mem_filter.mp hv).2
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
            rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
            have hadj : (bandG j).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
            rcases hadj.2 with ⟨hvL, hwR, hlo, _⟩ | ⟨_, _, hlo, _⟩
            · exact le_trans hlo (hF₀_orient v w hadj.1 hvL hwR)
            · exact hlo
          calc (∑ j ∈ Finset.range J_max,
                if v ∈ actV j then ((2 ^ j : ℕ) : ℝ) / 128 else 0)
              ≤ ∑ j ∈ (Finset.range J_max).filter (fun j => 2 ^ j ≤ G₀.degree v),
                  ((2 ^ j : ℕ) : ℝ) / 128 := by
                rw [← Finset.sum_filter]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro j hj
                rcases Finset.mem_filter.mp hj with ⟨hjR, hjA⟩
                exact Finset.mem_filter.mpr ⟨hjR, hv_mem j hjA⟩
            _ = (∑ j ∈ (Finset.range J_max).filter (fun j => 2 ^ j ≤ G₀.degree v),
                  ((2 ^ j : ℕ) : ℝ)) / 128 := by rw [Finset.sum_div]
            _ ≤ (2 * (G₀.degree v : ℝ)) / 128 := by
                have := sum_pow_two_filter_le J_max (G₀.degree v)
                have hR : (∑ j ∈ (Finset.range J_max).filter (fun j => 2 ^ j ≤ G₀.degree v),
                    ((2 ^ j : ℕ) : ℝ)) ≤ 2 * (G₀.degree v : ℝ) := by exact_mod_cast this
                linarith
      _ = (2 * ∑ v : Fin n₀, (G₀.degree v : ℝ)) / 128 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = (G₀.edgeSet.ncard : ℝ) / 32 := by
          have hhs : ∑ v : Fin n₀, (G₀.degree v : ℝ) = 2 * (G₀.edgeSet.ncard : ℝ) := by
            exact_mod_cast (two_mul_edgeSet_ncard_eq_sum_degree G₀).symm
          rw [hhs]; ring
  -- Hence surviving edges across bands `j ≥ j₀` are at least `7 * e(G₀) / 32`
  have hsurv_total : (7 : ℝ) / 32 * (G₀.edgeSet.ncard : ℝ) ≤
      ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
        ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) := by
    have hsum_all : (F₀.edgeSet.ncard : ℝ) ≤
        (∑ j ∈ Finset.range J_max, ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ)) +
        (∑ j ∈ Finset.range J_max,
          ((actV j \ S_b j).card : ℝ) * ((2 ^ j / 128 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← hband_sum, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnat := hSb_loss j
      have hR : ((bandG j).edgeSet.ncard : ℝ) ≤
          ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) +
          (((actV j \ S_b j).card * (2 ^ j / 128) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul] at hR
      exact hR
    have hsplit : ∑ j ∈ Finset.range J_max,
        ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) =
        ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
          ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hjlt : j < j₀ := by
        simp only [Finset.mem_filter, hj, true_and, not_le] at hnot
        exact hnot
      have h0 : (inducedFin (bandG j) (S_b j)).edgeSet.ncard = 0 := by
        have hle := inducedFin_edgeSet_ncard_le (bandG j) (S_b j)
        rw [hband_empty_lt j hjlt] at hle
        omega
      simp [h0]
    rw [hsplit] at hsum_all
    linarith
  -- Step 5: For EVERY band `j ≥ j₀`, invoke `band_edge_upper_bound`!
  have hband_upper : ∀ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
      ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) ≤
        ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) /
          (M₁ * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ)) := by
    intro j hj
    have hj_ge : j₀ ≤ j := (Finset.mem_filter.mp hj).2
    have hq_ge : d₀ / 4 ≤ 2 ^ j := le_trans hj₀_bound.1 (Nat.pow_le_pow_right (by norm_num) hj_ge)
    have hd'_ge_d0 : d₀ / 2 ^ 18 ≤ 2 ^ j / 2 ^ 16 := by
      have : d₀ / 4 / 2 ^ 16 ≤ 2 ^ j / 2 ^ 16 := Nat.div_le_div_right hq_ge
      have hdiv : d₀ / 4 / 2 ^ 16 = d₀ / 2 ^ 18 := by rw [Nat.div_div_eq_div_mul]; norm_num
      omega
    have h20_max : 2 ^ 20 * max d_thm7 d_thm8 ≤ d :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd))
    have hd'_ge_thm7 : d_thm7 ≤ 2 ^ j / 2 ^ 16 := by
      have : 2 ^ 20 * d_thm7 ≤ d := le_trans (Nat.mul_le_mul_left _ (le_max_left _ _)) h20_max
      omega
    have hd'_ge_thm8 : d_thm8 ≤ 2 ^ j / 2 ^ 16 := by
      have : 2 ^ 20 * d_thm8 ≤ d := le_trans (Nat.mul_le_mul_left _ (le_max_right _ _)) h20_max
      omega
    have hd0_lll : d_lll ≤ d₀ := by
      have : 4 * d_lll ≤ d :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd)))
      omega
    have hx_logτ_le : Nat.ceil x_logτ ≤ 2 ^ j / 2 ^ 16 := by
      have : 2 ^ 22 * (Nat.ceil x_logτ + 16) ≤ d :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd)))
      omega
    have h219_le : Nat.ceil ((2 : ℝ) ^ (19 * (B + 1))) ≤ 2 ^ j / 2 ^ 16 := by
      have : 2 ^ 18 * (Nat.ceil ((2 : ℝ) ^ (19 * (B + 1))) + 1) ≤ d₀ :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd₀_ge_pow)
      omega
    have hBK2 : B + 2 ≤ K := by dsimp [K]; nlinarith only [hB]
    have hband_bip : ∀ u v, (bandG j).Adj u v →
        (u ∈ L₀ ∧ v ∈ R₀ ∧ 2 ^ j ≤ G₀.degree v ∧ G₀.degree v < 2 * 2 ^ j) ∨
        (v ∈ L₀ ∧ u ∈ R₀ ∧ 2 ^ j ≤ G₀.degree u ∧ G₀.degree u < 2 * 2 ^ j) := by
      intro u v h
      rcases h.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨h1, h2, h3, by simpa [pow_succ'] using h4⟩
      · exact Or.inr ⟨h1, h2, h3, by simpa [pow_succ'] using h4⟩
    exact band_edge_upper_bound hB hBK2 hCKB1 hM₀ hM₁ rfl rfl rfl rfl
      hd7_16 hd₀_large hd0_lll hq_ge hd'_ge_thm7 hd'_ge_thm8 hx_logτ_le h219_le
      G₀ (bandG j) L₀ R₀ (S_b j) hLR_disj hLR_univ (hband_le_G₀ j) hband_bip
      hG₀_max hS_loc hS_ramsey (hSb_deg j) h7 h8 hlll_ev hlogτ_ev
  -- Step 6: Geometric sum contradiction!
  have hgeom_sum :
      ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
        ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ) ≤
      ((2 : ℝ) ^ 42 * M₀ / M₁) * (G₀.edgeSet.ncard : ℝ) := by
    have hinv_le : ∀ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
        ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) /
          (M₁ * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
          ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
      intro j hj
      have hj_ge : j₀ ≤ j := (Finset.mem_filter.mp hj).2
      have hq_ge : d₀ / 4 ≤ 2 ^ j := le_trans hj₀_bound.1 (Nat.pow_le_pow_right (by norm_num) hj_ge)
      have hd'_pos : (0 : ℝ) < ((2 ^ j / 2 ^ 16 : ℕ) : ℝ) := by
        have : 1 ≤ 2 ^ j / 2 ^ 16 := by omega
        exact_mod_cast this
      have hq_le : ((2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ) := by
        have h1 : 2 ^ j < (2 ^ j / 2 ^ 16 + 1) * 2 ^ 16 := by omega
        have h2 : 1 ≤ 2 ^ j / 2 ^ 16 := by omega
        have h3 : 2 ^ j ≤ 2 ^ 17 * (2 ^ j / 2 ^ 16) := by omega
        exact_mod_cast h3
      have h1 : (1 : ℝ) / ((2 ^ j / 2 ^ 16 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ 17 * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
        have hqpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hd'_pos]
        have hmul : (2 : ℝ) ^ 17 * (1 / ((2 ^ j : ℕ) : ℝ)) * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ) =
            ((2 : ℝ) ^ 17 * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by ring
        rw [hmul, le_div_iff₀ hqpos]
        linarith
      have hC_nn : 0 ≤ (2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁ := by positivity
      calc ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ)) /
              (M₁ * ((2 ^ j / 2 ^ 16 : ℕ) : ℝ))
          = ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
              ((1 : ℝ) / ((2 ^ j / 2 ^ 16 : ℕ) : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ 21 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
              ((2 : ℝ) ^ 17 * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by gcongr
        _ = ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
              ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by ring
    calc ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
          ((inducedFin (bandG j) (S_b j)).edgeSet.ncard : ℝ)
        ≤ ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
            ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
              ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj => le_trans (hband_upper j hj) (hinv_le j hj)
      _ = ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
            ∑ j ∈ (Finset.range J_max).filter (fun j => j₀ ≤ j),
              ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
            (2 / ((2 ^ j₀ : ℕ) : ℝ)) := by gcongr; exact sum_inv_pow_two_ge J_max j₀
      _ ≤ ((2 : ℝ) ^ 38 * M₀ * (d₀ : ℝ) * (G₀.edgeSet.ncard : ℝ) / M₁) *
            (16 / (d₀ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hj0_pos : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) := by positivity
          have h8 : (d₀ : ℝ) ≤ 8 * ((2 ^ j₀ : ℕ) : ℝ) := by
            have h1 : d₀ ≤ 4 * (d₀ / 4) + 3 := by omega
            have h2 : d₀ / 4 ≤ 2 ^ j₀ := hj₀_bound.1
            have : d₀ ≤ 8 * 2 ^ j₀ := by omega
            exact_mod_cast this
          rw [div_le_div_iff₀ hj0_pos hd₀_pos]
          linarith only [h8]
      _ = ((2 : ℝ) ^ 42 * M₀ / M₁) * (G₀.edgeSet.ncard : ℝ) := by
          field_simp [hd₀_pos.ne']
          ring
  -- Contradiction: `7 / 32 * e(G₀) ≤ (2 ^ 42 / 2 ^ 48) * e(G₀) = (1 / 64) * e(G₀)`!
  have hratio : (2 : ℝ) ^ 42 * M₀ / M₁ = (1 : ℝ) / 64 := by
    dsimp [M₁]
    have hM₀ne : M₀ ≠ 0 := by linarith
    field_simp
    norm_num
  rw [hratio] at hgeom_sum
  linarith

/- ### Step 4: Deduction of `Erdos911.erdos_911` from Superlinear Size Ramsey Growth -/

/-- Final wrapper: given `∀ M ≥ 1, ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∀ n G, 0 < n → C * n ≤ e(G) →
`M * C * e(G) < sizeRamsey G G`, construct `f : ℝ → ℝ` with `f x / x → ∞` satisfying
the exact statement of `Erdos911.erdos_911`. -/
theorem erdos_911_of_superlinear
    (hmain : ∀ M : ℝ, 1 ≤ M → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        M * C * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ)) :
    ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
          f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ) := by
  -- Define strictly increasing threshold sequence `Cseq : ℕ → ℝ`
  let baseC : ℕ → ℝ := fun k =>
    if h : 1 ≤ k then Classical.choose (hmain (k : ℝ) (by exact_mod_cast h)) else 1
  have hbaseC_spec : ∀ k : ℕ, 1 ≤ k →
      1 ≤ baseC k ∧ ∀ C ≥ baseC k, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        (k : ℝ) * C * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
    intro k hk
    dsimp only [baseC]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hmain (k : ℝ) (by exact_mod_cast hk))
  let Cseq : ℕ → ℝ := Nat.rec 1 (fun k prev => max (prev + 1) (baseC (k + 1)))
  have hCseq_step : ∀ k, Cseq k + 1 ≤ Cseq (k + 1) := fun k => le_max_left _ _
  have hCseq_ge_base : ∀ k, 1 ≤ k → baseC k ≤ Cseq k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m => exact le_max_right _ _
  have hCseq_ge_nat : ∀ k : ℕ, (k : ℝ) + 1 ≤ Cseq k := by
    intro k
    induction k with
    | zero => simp [Cseq]
    | succ m ih =>
      have := hCseq_step m
      push_cast
      linarith
  have hCseq_strictMono : StrictMono Cseq :=
    strictMono_nat_of_lt_succ fun k => by linarith [hCseq_step k]
  have hex_gt : ∀ x : ℝ, ∃ k : ℕ, x < Cseq k := by
    intro x
    refine ⟨Nat.ceil (max x 0) + 1, ?_⟩
    have h1 : x ≤ max x 0 := le_max_left _ _
    have h2 : max x 0 ≤ (Nat.ceil (max x 0) : ℝ) := Nat.le_ceil _
    have h3 := hCseq_ge_nat (Nat.ceil (max x 0) + 1)
    push_cast at h3
    linarith
  let idx : ℝ → ℕ := fun x => @Nat.find (fun k => x < Cseq k) (Classical.decPred _) (hex_gt x)
  let f : ℝ → ℝ := fun x => x * ((idx x - 1 : ℕ) : ℝ)
  refine ⟨f, ?_, Cseq 1, ?_⟩
  · -- Show `Tendsto (fun x => f x / x) atTop atTop`
    rw [tendsto_atTop_atTop]
    intro b
    let N : ℕ := Nat.ceil (max b 1)
    refine ⟨Cseq (N + 1), fun x hx => ?_⟩
    have hxpos : 0 < x := by
      have := hCseq_ge_nat (N + 1)
      push_cast at this
      linarith
    have hidx_gt : N + 1 < idx x := by
      by_contra hle
      push Not at hle
      have h1 : Cseq (idx x) ≤ Cseq (N + 1) := hCseq_strictMono.monotone hle
      have h2 : x < Cseq (idx x) := @Nat.find_spec _ (Classical.decPred _) (hex_gt x)
      linarith
    have hNle : N ≤ idx x - 1 := by omega
    have hf : f x / x = ((idx x - 1 : ℕ) : ℝ) := by
      dsimp only [f]
      field_simp [hxpos.ne']
    rw [hf]
    calc b ≤ max b 1 := le_max_left _ _
      _ ≤ (N : ℝ) := Nat.le_ceil _
      _ ≤ ((idx x - 1 : ℕ) : ℝ) := by exact_mod_cast hNle
  · -- Show strict size-Ramsey inequality for all `C ≥ Cseq 1`
    intro C hC n G hn hdens
    have hidx_gt1 : 1 < idx C := by
      by_contra hle
      push Not at hle
      have h1 : Cseq (idx C) ≤ Cseq 1 := hCseq_strictMono.monotone hle
      have h2 : C < Cseq (idx C) := @Nat.find_spec _ (Classical.decPred _) (hex_gt C)
      linarith
    let m : ℕ := idx C - 1
    have hm1 : 1 ≤ m := by omega
    have hmlt : m < idx C := by omega
    have hCge_m : Cseq m ≤ C := by
      have hnot := @Nat.find_min _ (Classical.decPred _) (hex_gt C) m hmlt
      linarith
    have hCge_base : baseC m ≤ C := le_trans (hCseq_ge_base m hm1) hCge_m
    have hspec := (hbaseC_spec m hm1).2 C hCge_base n G hn hdens
    have hfC : f C = (m : ℝ) * C := by
      dsimp only [f, m]; ring
    rw [hfC]
    exact hspec

/-- Complete Section 9 assembly: combines Sections 3–8 into the exact statement of
`Erdos911.erdos_911`. -/
theorem erdos_911_assembled
    (hpoly_red : PolyDegreeReductionHyp)
    (hloc_sparse : LocalSparsityReductionHyp)
    (hprop62 : RefinedClassDiversityHyp)
    (hthm7 : NarrowDegreeHyp)
    (hthm8 : IncidenceHyp) :
    ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
          f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ) :=
  erdos_911_of_superlinear
    (hpoly_red (main_poly_degree_sizeRamsey hloc_sparse hprop62 hthm7 hthm8))

end Erdos911Ws44
