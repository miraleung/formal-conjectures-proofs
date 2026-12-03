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
# WS44 Section 7: Targets with a Narrow Degree Range (Theorem 7.1)

Formalizes Theorem 7.1 of Howe, Huffman, Kohlmeyer, and Kruer,
*Size Ramsey Numbers at High Average Degree*: for `κ = 10⁻⁸`, every fixed
`A, B, M ≥ 1`, and sufficiently large `d`, any graph `G` with minimum degree
at least `d`, maximum degree at most `A d (log d)^κ`, and local density at most
`B log d` on vertex subsets of size at most `2 ⌈d^(1/4)⌉` satisfies
`sizeRamsey G G > M d e(G)`, parameterized by Proposition 6.2 (`hprop62`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Erdos911 SimpleGraph Finset Filter

namespace Erdos911Ws44

/-- The absolute exponent `κ = 10⁻⁸` from Theorem 7.1. -/
noncomputable def kappa7 : ℝ := (10 : ℝ) ^ (-(8 : ℤ))

/- ### Section 1: Analytic and Asymptotic Helpers -/

private lemma kappa7_pos : (0 : ℝ) < kappa7 := by
  unfold kappa7
  positivity

private lemma kappa7_eq : kappa7 = (1 : ℝ) / 100000000 := by
  unfold kappa7
  norm_num

/-- `prob_congr` with implicit `DecidablePred` arguments to avoid typeclass mismatch. -/
private lemma prob_eq_of_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProdDist ι α) {E F : (∀ i, α i) → Prop}
    {dE : DecidablePred E} {dF : DecidablePred F}
    (h : ∀ ω, E ω ↔ F ω) :
    @prob ι _ _ α _ P E dE = @prob ι _ _ α _ P F dF :=
  @prob_congr ι _ _ α _ P E F dE dF h

private lemma mul_log_inv_le_one {x : ℝ} (hx0 : 0 < x) :
    x * Real.log (1 / x) ≤ 1 := by
  have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
  have h3 : x * (1 / x - 1) = 1 - x := by field_simp [hx0.ne']
  linarith

private lemma one_sub_exp_neg_ge_half_min {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * min 1 z ≤ 1 - Real.exp (-z) := by
  by_cases h1 : z ≤ 1
  · rw [min_eq_right h1]
    have hquad : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
      let f : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
      have hderiv : ∀ x : ℝ, HasDerivAt f (x - 1 + Real.exp (-x)) x := by
        intro x
        have ha : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2)
            (0 - 1 + 2 * x ^ (2 - 1) / 2) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)
        have hb : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
          (hasDerivAt_neg x).exp
        have h := ha.sub hb
        have heq : (0 - 1 + (2 : ℝ) * x ^ (2 - 1) / 2) - Real.exp (-x) * (-1) =
            x - 1 + Real.exp (-x) := by ring
        rwa [heq] at h
      have hmono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
        intro x _
        rw [(hderiv x).deriv]
        linarith [Real.add_one_le_exp (-x)]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
      simp only [f, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero,
        Real.exp_zero, sub_self] at h0
      linarith
    nlinarith
  · push Not at h1
    rw [min_eq_left h1.le]
    have hexp : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
      linarith
    linarith

private lemma choose_ratio_le_pow' {a m s : ℕ} (ham : a ≤ m) (hsm : s ≤ m) :
    (a.choose s : ℝ) / (m.choose s : ℝ) ≤ ((a : ℝ) / (m : ℝ)) ^ s := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hsa : s ≤ a
    · have hm_pos : 0 < m := by omega
      have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsm)
      have hdesc : ∀ n, (n.choose s : ℝ) * (s.factorial : ℝ) =
          ∏ i ∈ Finset.range s, ((n - i : ℕ) : ℝ) := by
        intro n
        have hnat : n.choose s * s.factorial = n.descFactorial s := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        rw [← Nat.cast_mul, hnat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hfact_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
      have hratio : (a.choose s : ℝ) / (m.choose s : ℝ) =
          ∏ i ∈ Finset.range s, (((a - i : ℕ) : ℝ) / ((m - i : ℕ) : ℝ)) := by
        rw [Finset.prod_div_distrib, ← hdesc a, ← hdesc m]
        field_simp [hfact_pos.ne', hch_pos.ne']
      rw [hratio]
      calc ∏ i ∈ Finset.range s, (((a - i : ℕ) : ℝ) / ((m - i : ℕ) : ℝ))
          ≤ ∏ _i ∈ Finset.range s, ((a : ℝ) / (m : ℝ)) := by
            refine Finset.prod_le_prod₀
              (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun i hi => ?_
            have hil : i < s := Finset.mem_range.mp hi
            have hmi_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            rw [div_le_div_iff₀ hmi_pos hm_r]
            have hnat : (a - i) * m ≤ a * (m - i) := by
              have h1 : (a - i) * m + i * m = a * m := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have h2 : a * (m - i) + a * i = a * m := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have h3 : a * i ≤ i * m := by
                rw [mul_comm i m]
                exact Nat.mul_le_mul_right i ham
              omega
            exact_mod_cast hnat
        _ = ((a : ℝ) / (m : ℝ)) ^ s := by rw [Finset.prod_const, Finset.card_range]
    · have h0 : a.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, zero_div]
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg m)) s

private lemma choose_ge_pow_div_factorial {m t : ℕ} :
    (((m - t : ℕ) : ℝ) ^ t) / (t.factorial : ℝ) ≤ (m.choose t : ℝ) := by
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [div_le_iff₀ hfact_pos]
  have hnat : (m - t) ^ t ≤ m.choose t * t.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (m - t) ^ t = ∏ _i ∈ Finset.range t, (m - t) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range t, (m - i) :=
          Finset.prod_le_prod fun i hi => Nat.sub_le_sub_left (Finset.mem_range.mp hi).le m
  exact_mod_cast hnat

private lemma card_powerset_card_le {α : Type*} [LinearOrder α] (S : Finset α) (s : ℕ) :
    (S.powerset.filter (fun W => W.card ≤ s)).card ≤ (S.card + 1) ^ s := by
  classical
  let Code := Fin s → Option {a // a ∈ S}
  let enc : Finset α → Code := fun W i =>
    let l := W.sort (· ≤ ·)
    if h : i.1 < l.length then
      let a := l[i.1]'h
      if ha : a ∈ S then some ⟨a, ha⟩ else none
    else none
  have hinj : Set.InjOn enc (S.powerset.filter (fun W => W.card ≤ s)) := by
    intro W₁ hW₁ W₂ hW₂ heq
    have h₁ := Finset.mem_filter.mp hW₁
    have h₂ := Finset.mem_filter.mp hW₂
    have hsub₁ : W₁ ⊆ S := Finset.mem_powerset.mp h₁.1
    have hsub₂ : W₂ ⊆ S := Finset.mem_powerset.mp h₂.1
    have hmem : ∀ (W : Finset α), W ⊆ S → W.card ≤ s → ∀ x,
        x ∈ W ↔ ∃ i : Fin s, (enc W i).map Subtype.val = some x := by
      intro W hWsub hWcard x
      have hlen : (W.sort (· ≤ ·)).length = W.card := Finset.length_sort _
      constructor
      · intro hxW
        have hxs : x ∈ W.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxW
        rcases List.mem_iff_getElem.mp hxs with ⟨idx, hidx, hxget⟩
        refine ⟨⟨idx, by omega⟩, ?_⟩
        simp only [enc, dite_eq_left hidx, hxget, dite_eq_left (hWsub hxW), Option.map_some]
      · rintro ⟨i, hi⟩
        dsimp only [enc] at hi
        by_cases hlt : i.1 < (W.sort (· ≤ ·)).length
        · rw [dite_eq_left hlt] at hi
          by_cases ha : (W.sort (· ≤ ·))[i.1]'hlt ∈ S
          · rw [dite_eq_left ha, Option.map_some, Option.some.injEq] at hi
            rw [← hi]
            exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
          · rw [dite_eq_right ha] at hi; simp at hi
        · rw [dite_eq_right hlt] at hi; simp at hi
    ext x
    rw [hmem W₁ hsub₁ h₁.2 x, hmem W₂ hsub₂ h₂.2 x, heq]
  calc (S.powerset.filter (fun W => W.card ≤ s)).card
      ≤ (Finset.univ : Finset Code).card :=
        Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card Code := Finset.card_univ
    _ = (S.card + 1) ^ s := by
        simp [Code, Fintype.card_option, Fintype.card_coe]

private lemma eventually_log_rpow_lt_rpow (α β : ℝ) (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * (Real.log (d : ℝ)) ^ α < (d : ℝ) ^ β := by
  have h1 : Tendsto (fun x : ℝ => C * (Real.log x) ^ α / x ^ β) atTop (nhds 0) := by
    have ho := isLittleO_log_rpow_rpow_atTop α hβ
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ α / x ^ β) atTop (nhds 0) :=
      ho.tendsto_div_nhds_zero
    simpa [mul_div_assoc, mul_zero] using hlim.const_mul C
  have h2 : ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ α / x ^ β < 1 :=
    h1.eventually (gt_mem_nhds one_pos)
  have h3 : ∀ᶠ x : ℝ in atTop, (0 : ℝ) < x := eventually_gt_atTop 0
  have h4 : ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ α < x ^ β :=
    (h2.and h3).mono fun x ⟨hxa, hxb⟩ =>
      (div_lt_one (Real.rpow_pos_of_pos hxb β)).mp hxa
  exact tendsto_natCast_atTop_atTop.eventually h4

private lemma eventually_log_log_lt_rpow_log (β : ℝ) (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * Real.log (Real.log (d : ℝ)) < (Real.log (d : ℝ)) ^ β := by
  have h1 : Tendsto (fun y : ℝ => C * Real.log y / y ^ β) atTop (nhds 0) := by
    have ho := isLittleO_log_rpow_atTop hβ
    simpa [mul_div_assoc, mul_zero] using ho.tendsto_div_nhds_zero.const_mul C
  have h2 : ∀ᶠ y : ℝ in atTop, C * Real.log y / y ^ β < 1 ∧ (0 : ℝ) < y :=
    (h1.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop 0)
  have h3 : ∀ᶠ y : ℝ in atTop, C * Real.log y < y ^ β :=
    h2.mono fun y ⟨hy1, hy0⟩ => (div_lt_one (Real.rpow_pos_of_pos hy0 β)).mp hy1
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h3

private lemma eventually_const_lt_rpow_log (β : ℝ) (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C < (Real.log (d : ℝ)) ^ β := by
  have h1 : Tendsto (fun y : ℝ => y ^ β) atTop atTop := tendsto_rpow_atTop hβ
  exact (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_gt_atTop C)

private lemma eventually_const_lt_log_log (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C < Real.log (Real.log (d : ℝ)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_gt_atTop C)

/-- All fixed numerical constants used in the proof of Theorem 7.1. -/
private def L0_const : ℝ := 100
private def CK_const : ℝ := 40
private def Cs_const : ℝ := 120
private def t_const : ℕ := 128
private def h_const : ℕ := 32
private noncomputable def c0_const : ℝ := 1 / 100
private noncomputable def b_const : ℝ := 256 * kappa7

/-- Explicit positive constant `c_t = 1 / (2 * 128! * 8^128)` for eligible `t`-sets. -/
private noncomputable def ct_const : ℝ :=
  1 / (2 * (t_const.factorial : ℝ) * (8 : ℝ) ^ t_const)

private lemma ct_const_pos : 0 < ct_const := by
  unfold ct_const
  positivity

/- ### Section 2: Host Graph Pruning and Two-Scale Dense Rectangle Extraction -/

/-- Subgraph obtained from `H` by deleting all edges incident to vertices in `V`. -/
private def deleteVertices {N : ℕ} (H : SimpleGraph (Fin N)) (V : Finset (Fin N)) :
    SimpleGraph (Fin N) where
  Adj x y := H.Adj x y ∧ x ∉ V ∧ y ∉ V
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

private lemma deleteVertices_le {N : ℕ} (H : SimpleGraph (Fin N)) (V : Finset (Fin N)) :
    deleteVertices H V ≤ H :=
  fun _ _ h => h.1

private instance instDecidableRelDeleteVertices {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (V : Finset (Fin N)) : DecidableRel (deleteVertices H V).Adj :=
  fun x y => inferInstanceAs (Decidable (H.Adj x y ∧ x ∉ V ∧ y ∉ V))

private lemma deleteVertices_degree_le {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (D : ℕ) :
    let V := Finset.univ.filter (fun w : Fin N => D < H.degree w)
    ∀ w : Fin N, (deleteVertices H V).degree w ≤ D := by
  intro V w
  by_cases hw : w ∈ V
  · have h0 : (deleteVertices H V).degree w = 0 := by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact hy.2.1 hw
    omega
  · have hle : H.degree w ≤ D := by
      have := Finset.mem_filter.not.mp hw
      simp only [Finset.mem_univ, true_and, not_lt] at this
      exact this
    have hsub : (deleteVertices H V).neighborFinset w ⊆ H.neighborFinset w := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy.1
    exact (Finset.card_le_card hsub).trans hle

/-- In any copy `ψ : G.Copy H`, at most `Δ * |V|` edges of `G` map to edges incident to `V`. -/
private lemma card_copy_edges_incident_le {n N Δ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {H : SimpleGraph (Fin N)}
    (hΔ : ∀ v : Fin n, G.degree v ≤ Δ) (ψ : G.Copy H) (V : Finset (Fin N)) :
    (G.edgeFinset.filter (fun e => ∃ w ∈ V, w ∈ Sym2.map ψ e)).card ≤ Δ * V.card := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter (fun v => ψ v ∈ V)
  have hsub : G.edgeFinset.filter (fun e => ∃ w ∈ V, w ∈ Sym2.map ψ e) ⊆
      U.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, w, hwV, hwe⟩
    rw [Sym2.mem_map] at hwe
    rcases hwe with ⟨v, hve, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV⟩, ?_⟩
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp heG, hve⟩
  have hUcard : U.card ≤ V.card := by
    refine Finset.card_le_card_of_injOn ψ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact ψ.injective h
  calc (G.edgeFinset.filter (fun e => ∃ w ∈ V, w ∈ Sym2.map ψ e)).card
      ≤ (U.biUnion (fun v => G.incidenceFinset v)).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ U, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ U, G.degree v :=
        Finset.sum_congr rfl fun v _ => SimpleGraph.card_incidenceFinset_eq_degree G v
    _ ≤ ∑ _v ∈ U, Δ := Finset.sum_le_sum fun v _ => hΔ v
    _ = U.card * Δ := by simp
    _ ≤ V.card * Δ := Nat.mul_le_mul_right Δ hUcard
    _ = Δ * V.card := mul_comm _ _

/-- Subgraph obtained from `J` by deleting all edges in a finset `S`. -/
private def deleteEdgeFinset {N : ℕ} (J : SimpleGraph (Fin N))
    (S : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := J.Adj x y ∧ s(x, y) ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => J.loopless.irrefl x h.1⟩

private lemma deleteEdgeFinset_le {N : ℕ} (J : SimpleGraph (Fin N))
    (S : Finset (Sym2 (Fin N))) : deleteEdgeFinset J S ≤ J :=
  fun _ _ h => h.1

/-- An extracted dense bipartite block at scale 1 (`isScale2 = false`) or scale 2 (`true`). -/
private structure ExtractedBlock (N : ℕ) where
  A : Finset (Fin N)
  B : Finset (Fin N)
  E : Finset (Sym2 (Fin N))
  isScale2 : Bool

/-- Cross-edges of `E` with one endpoint in `A` and the other in `B`. -/
private def crossEdges {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (A B : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  E.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))

private lemma crossEdges_card_le {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (A B : Finset (Fin N)) :
    (crossEdges E A B).card ≤ A.card * B.card := by
  classical
  have hsub : crossEdges E A B ⊆ (A ×ˢ B).image (fun p => s(p.1, p.2)) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  calc (crossEdges E A B).card
      ≤ ((A ×ˢ B).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B

private lemma crossEdges_card_eq_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hdisj : Disjoint A B) :
    (crossEdges G.edgeFinset A B).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  classical
  have hsum : ∑ b ∈ B, (A.filter (G.Adj b)).card =
      ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => by
      by_cases h : G.Adj a b
      · simp [h, h.symm]
      · have h' : ¬G.Adj b a := fun hba => h hba.symm
        simp [h, h']
  rw [hsum]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
    rcases Finset.mem_product.mp hpAB with ⟨ha, hb⟩
    exact Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, ha, p.2, hb, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨ha₂, hb₂⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp hdisj ha₁ (h1 ▸ hb₂)
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, a, ha, b, hb, rfl⟩
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mp heG

/-- Single-scale greedy dense rectangle extraction on an edge finset `E₀`. -/
private lemma exists_single_scale_extraction {N : ℕ}
    (E₀ : Finset (Sym2 (Fin N))) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ρ : ℝ) (hρ : 0 < ρ)
    (isScale2 : Bool) :
    ∃ (blocks : List (ExtractedBlock N)) (E_rem : Finset (Sym2 (Fin N))),
      E_rem ⊆ E₀ ∧
      (∀ β ∈ blocks, β.A.card = ℓ ∧ β.B.card = ℓ ∧ Disjoint β.A β.B ∧
        β.isScale2 = isScale2 ∧ β.E ⊆ E₀ ∧
        (∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b)) ∧
        ρ * (ℓ : ℝ) ^ 2 ≤ (β.E.card : ℝ) ∧ β.E.card ≤ ℓ * ℓ) ∧
      (∀ i j : Fin blocks.length, i ≠ j → Disjoint blocks[i].E blocks[j].E) ∧
      (∀ i : Fin blocks.length, Disjoint blocks[i].E E_rem) ∧
      (E₀ = E_rem ∪ (Finset.univ : Finset (Fin blocks.length)).biUnion (fun i => blocks[i].E)) ∧
      (∀ A B : Finset (Fin N), A.card = ℓ → B.card = ℓ → Disjoint A B →
        ((crossEdges E_rem A B).card : ℝ) < ρ * (ℓ : ℝ) ^ 2) := by
  classical
  suffices h : ∀ m : ℕ, ∀ E : Finset (Sym2 (Fin N)), E.card = m →
      ∃ (blocks : List (ExtractedBlock N)) (E_rem : Finset (Sym2 (Fin N))),
        E_rem ⊆ E ∧
        (∀ β ∈ blocks, β.A.card = ℓ ∧ β.B.card = ℓ ∧ Disjoint β.A β.B ∧
          β.isScale2 = isScale2 ∧ β.E ⊆ E ∧
          (∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b)) ∧
          ρ * (ℓ : ℝ) ^ 2 ≤ (β.E.card : ℝ) ∧ β.E.card ≤ ℓ * ℓ) ∧
        (∀ i j : Fin blocks.length, i ≠ j → Disjoint blocks[i].E blocks[j].E) ∧
        (∀ i : Fin blocks.length, Disjoint blocks[i].E E_rem) ∧
        (E = E_rem ∪ (Finset.univ : Finset (Fin blocks.length)).biUnion (fun i => blocks[i].E)) ∧
        (∀ A B : Finset (Fin N), A.card = ℓ → B.card = ℓ → Disjoint A B →
          ((crossEdges E_rem A B).card : ℝ) < ρ * (ℓ : ℝ) ^ 2) from
    h E₀.card E₀ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E hEcard
    by_cases hdone : ∀ A B : Finset (Fin N), A.card = ℓ → B.card = ℓ → Disjoint A B →
        ((crossEdges E A B).card : ℝ) < ρ * (ℓ : ℝ) ^ 2
    · refine ⟨[], E, Finset.Subset.rfl, ?_, ?_, ?_, ?_, hdone⟩
      · intro β hβ; simp at hβ
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · simp
    · push Not at hdone
      rcases hdone with ⟨A, B, hA, hB, hAB, hdense⟩
      let E₁ := crossEdges E A B
      have hE₁sub : E₁ ⊆ E := Finset.filter_subset _ E
      have hE₁pos : 0 < E₁.card := by
        have hpos : (0 : ℝ) < (E₁.card : ℝ) := lt_of_lt_of_le (by positivity) hdense
        exact_mod_cast hpos
      have hlt : (E \ E₁).card < m := by
        rw [← hEcard, Finset.card_sdiff_of_subset hE₁sub]
        have hle := Finset.card_le_card hE₁sub
        omega
      rcases ih (E \ E₁).card hlt (E \ E₁) rfl with
        ⟨blocks, E_rem, hrem_sub, hblk, hdisj_b, hdisj_r, hpart, hnodense⟩
      let β₀ : ExtractedBlock N := ⟨A, B, E₁, isScale2⟩
      refine ⟨β₀ :: blocks, E_rem, hrem_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, hnodense⟩
      · intro β hβ
        rcases List.mem_cons.mp hβ with rfl | hmem
        · refine ⟨hA, hB, hAB, rfl, hE₁sub, ?_, hdense, ?_⟩
          · intro e he; exact (Finset.mem_filter.mp he).2
          · simpa [hA, hB] using crossEdges_card_le E A B
        · rcases hblk β hmem with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
          exact ⟨c1, c2, c3, c4, c5.trans Finset.sdiff_subset, c6, c7, c8⟩
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · have hsub : blocks[j'].E ⊆ E \ E₁ := (hblk blocks[j'] (List.getElem_mem _)).2.2.2.2.1
          exact Finset.disjoint_right.mpr fun e he => (Finset.mem_sdiff.mp (hsub he)).2
        · have hsub : blocks[i'].E ⊆ E \ E₁ := (hblk blocks[i'] (List.getElem_mem _)).2.2.2.2.1
          exact Finset.disjoint_left.mpr fun e he => (Finset.mem_sdiff.mp (hsub he)).2
        · exact hdisj_b i' j' fun h => hij (congrArg Fin.succ h)
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact Finset.disjoint_right.mpr fun e he => (Finset.mem_sdiff.mp (hrem_sub he)).2
        · exact hdisj_r i'
      · ext e
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro heE
          by_cases he₁ : e ∈ E₁
          · exact Or.inr ⟨0, he₁⟩
          · have he_sd : e ∈ E \ E₁ := Finset.mem_sdiff.mpr ⟨heE, he₁⟩
            rw [hpart] at he_sd
            rcases Finset.mem_union.mp he_sd with hrem | hbi
            · exact Or.inl hrem
            · rcases Finset.mem_biUnion.mp hbi with ⟨j, _, hj⟩
              exact Or.inr ⟨j.succ, hj⟩
        · rintro (hrem | ⟨i, hi⟩)
          · exact Finset.sdiff_subset (hrem_sub hrem)
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · exact hE₁sub hi
            · exact Finset.sdiff_subset
                ((hblk blocks[i'] (List.getElem_mem _)).2.2.2.2.1 hi)

/-- Two-scale greedy dense rectangle extraction on `J`, yielding pairwise edge-disjoint
blocks `ℬ` and residual graph `J₀ ≤ J` free of dense rectangles at both scales. -/
private lemma exists_two_scale_extraction {N : ℕ} (J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (ℓ₁ ℓ₂ : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ (ℬ : List (ExtractedBlock N)) (J₀ : SimpleGraph (Fin N)) (_ : DecidableRel J₀.Adj),
      J₀ ≤ J ∧
      (∀ β ∈ ℬ,
        let ℓ := if β.isScale2 then ℓ₂ else ℓ₁
        let ρ := if β.isScale2 then ρ₂ else ρ₁
        β.A.card = ℓ ∧ β.B.card = ℓ ∧ Disjoint β.A β.B ∧ β.E ⊆ J.edgeFinset ∧
        (∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b)) ∧
        ρ * (ℓ : ℝ) ^ 2 ≤ (β.E.card : ℝ) ∧ β.E.card ≤ ℓ * ℓ) ∧
      (∀ i j : Fin ℬ.length, i ≠ j → Disjoint ℬ[i].E ℬ[j].E) ∧
      (∀ x y : Fin N, J.Adj x y →
        J₀.Adj x y ∨ ∃ i : Fin ℬ.length, s(x, y) ∈ ℬ[i].E) ∧
      (∀ i : Fin ℬ.length, ∀ x y : Fin N, s(x, y) ∈ ℬ[i].E → ¬J₀.Adj x y) ∧
      (∀ A B : Finset (Fin N), A.card = ℓ₁ → B.card = ℓ₁ → Disjoint A B →
        ((∑ b ∈ B, (A.filter (J₀.Adj b)).card : ℕ) : ℝ) < ρ₁ * (ℓ₁ : ℝ) ^ 2) ∧
      (∀ A B : Finset (Fin N), A.card = ℓ₂ → B.card = ℓ₂ → Disjoint A B →
        ((∑ b ∈ B, (A.filter (J₀.Adj b)).card : ℕ) : ℝ) < ρ₂ * (ℓ₂ : ℝ) ^ 2) := by
  classical
  rcases exists_single_scale_extraction J.edgeFinset ℓ₁ hℓ₁ ρ₁ hρ₁ false with
    ⟨ℬ₁, E₁, hE₁sub, hblk₁, hdisj₁, hdisj₁r, hpart₁, hnodense₁⟩
  rcases exists_single_scale_extraction E₁ ℓ₂ hℓ₂ ρ₂ hρ₂ true with
    ⟨ℬ₂, E₀, hE₀sub, hblk₂, hdisj₂, hdisj₂r, hpart₂, hnodense₂⟩
  let J₀ : SimpleGraph (Fin N) :=
    { Adj := fun x y => s(x, y) ∈ E₀
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x h => by
        have hJ := SimpleGraph.mem_edgeFinset.mp (hE₁sub (hE₀sub h))
        exact J.loopless.irrefl x hJ⟩ }
  let decJ₀ : DecidableRel J₀.Adj := fun x y => inferInstanceAs (Decidable (s(x, y) ∈ E₀))
  have hJ₀le : J₀ ≤ J := fun x y h => SimpleGraph.mem_edgeFinset.mp (hE₁sub (hE₀sub h))
  have hJ₀edge : J₀.edgeFinset = E₀ := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [J₀]
  refine ⟨ℬ₁ ++ ℬ₂, J₀, decJ₀, hJ₀le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    rcases List.mem_append.mp hβ with h1 | h2
    · rcases hblk₁ β h1 with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
      dsimp only
      simp only [c4, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c1, c2, c3, c5, c6, c7, c8⟩
    · rcases hblk₂ β h2 with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
      dsimp only
      simp only [c4, ↓reduceIte]
      exact ⟨c1, c2, c3, c5.trans hE₁sub, c6, c7, c8⟩
  · intro i j hij
    by_cases hi : i.1 < ℬ₁.length <;> by_cases hj : j.1 < ℬ₁.length
    · simp only [Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_left hj]
      exact hdisj₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [Fin.getElem_fin, List.getElem_append_left hi,
        List.getElem_append_right (Nat.not_lt.mp hj)]
      have hj2 : j.1 - ℬ₁.length < ℬ₂.length := by
        have hlen : j.1 < ℬ₁.length + ℬ₂.length := by simpa [List.length_append] using j.2
        omega
      have hsub := (hblk₂ (ℬ₂[j.1 - ℬ₁.length]'hj2) (List.getElem_mem hj2)).2.2.2.2.1
      exact (hdisj₁r ⟨i.1, hi⟩).mono_right hsub
    · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi),
        List.getElem_append_left hj]
      have hi2 : i.1 - ℬ₁.length < ℬ₂.length := by
        have hlen : i.1 < ℬ₁.length + ℬ₂.length := by simpa [List.length_append] using i.2
        omega
      have hsub := (hblk₂ (ℬ₂[i.1 - ℬ₁.length]'hi2) (List.getElem_mem hi2)).2.2.2.2.1
      exact ((hdisj₁r ⟨j.1, hj⟩).mono_right hsub).symm
    · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi),
        List.getElem_append_right (Nat.not_lt.mp hj)]
      have hi2 : i.1 - ℬ₁.length < ℬ₂.length := by
        have hlen : i.1 < ℬ₁.length + ℬ₂.length := by simpa [List.length_append] using i.2
        omega
      have hj2 : j.1 - ℬ₁.length < ℬ₂.length := by
        have hlen : j.1 < ℬ₁.length + ℬ₂.length := by simpa [List.length_append] using j.2
        omega
      exact hdisj₂ ⟨i.1 - ℬ₁.length, hi2⟩ ⟨j.1 - ℬ₁.length, hj2⟩ fun h =>
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  · intro x y hxy
    have hmem : s(x, y) ∈ J.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [hpart₁] at hmem
    rcases Finset.mem_union.mp hmem with h1 | hbi1
    · rw [hpart₂] at h1
      rcases Finset.mem_union.mp h1 with h0 | hbi2
      · exact Or.inl h0
      · rcases Finset.mem_biUnion.mp hbi2 with ⟨j, _, hj⟩
        refine Or.inr ⟨⟨ℬ₁.length + j.1, by rw [List.length_append]; omega⟩, ?_⟩
        simpa [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right ℬ₁.length j.1)] using hj
    · rcases Finset.mem_biUnion.mp hbi1 with ⟨i, _, hi⟩
      refine Or.inr ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_⟩
      simpa [Fin.getElem_fin, List.getElem_append_left i.2] using hi
  · intro i x y hxy hadj
    have he₀ : s(x, y) ∈ E₀ := hadj
    by_cases hi : i.1 < ℬ₁.length
    · simp only [Fin.getElem_fin, List.getElem_append_left hi] at hxy
      exact Finset.disjoint_left.mp (hdisj₁r ⟨i.1, hi⟩) hxy (hE₀sub he₀)
    · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi)] at hxy
      have hi2 : i.1 - ℬ₁.length < ℬ₂.length := by
        have hlen : i.1 < ℬ₁.length + ℬ₂.length := by simpa [List.length_append] using i.2
        omega
      exact Finset.disjoint_left.mp (hdisj₂r ⟨i.1 - ℬ₁.length, hi2⟩) hxy he₀
  · intro A B hA hB hAB
    rw [← crossEdges_card_eq_sum J₀ hAB, hJ₀edge]
    have hle : (crossEdges E₀ A B).card ≤ (crossEdges E₁ A B).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hE₀sub)
    have hle_r : ((crossEdges E₀ A B).card : ℝ) ≤ ((crossEdges E₁ A B).card : ℝ) := by
      exact_mod_cast hle
    exact lt_of_le_of_lt hle_r (hnodense₁ A B hA hB hAB)
  · intro A B hA hB hAB
    rw [← crossEdges_card_eq_sum J₀ hAB, hJ₀edge]
    exact hnodense₂ A B hA hB hAB

/-- Local density target capacity bound for a single extracted block `β` under any copy `ψ`. -/
private lemma card_copy_edges_in_block_le {n N ℓ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {H : SimpleGraph (Fin N)} {σ M_lim : ℝ} (hσ : 0 ≤ σ)
    (hloc : ∀ U : Finset (Fin n), (U.card : ℝ) ≤ M_lim →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ σ * (U.card : ℝ))
    (ψ : G.Copy H) (β : ExtractedBlock N)
    (hA : β.A.card = ℓ) (hB : β.B.card = ℓ)
    (hE : ∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b))
    (hlim : 2 * (ℓ : ℝ) ≤ M_lim) :
    ((G.edgeFinset.filter (fun e => Sym2.map ψ e ∈ β.E)).card : ℝ) ≤ 2 * σ * (ℓ : ℝ) := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter (fun v => ψ v ∈ β.A ∪ β.B)
  have hUcard : U.card ≤ 2 * ℓ := by
    have h1 : U.card ≤ (β.A ∪ β.B).card := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h; exact ψ.injective h
    have h2 : (β.A ∪ β.B).card ≤ β.A.card + β.B.card := Finset.card_union_le _ _
    omega
  have hsub : G.edgeFinset.filter (fun e => Sym2.map ψ e ∈ β.E) ⊆
      G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, heβ⟩
    refine Finset.mem_filter.mpr ⟨heG, fun v hv => ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hE _ heβ with ⟨a, ha, b, hb, hab⟩
    have hmem : ψ v ∈ s(a, b) := hab ▸ Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ hb
  have hcard_le : (G.edgeFinset.filter (fun e => Sym2.map ψ e ∈ β.E)).card ≤
      (inducedFin G U).edgeSet.ncard := by
    rw [inducedFin_edgeSet_ncard]
    exact Finset.card_le_card hsub
  have hU_r : (U.card : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hUcard
  calc ((G.edgeFinset.filter (fun e => Sym2.map ψ e ∈ β.E)).card : ℝ)
      ≤ ((inducedFin G U).edgeSet.ncard : ℝ) := by exact_mod_cast hcard_le
    _ ≤ σ * (U.card : ℝ) := hloc U (hU_r.trans hlim)
    _ ≤ σ * (2 * (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hU_r hσ
    _ = 2 * σ * (ℓ : ℝ) := by ring

/- ### Section 3: Bad-Copy Stripping (Repeat-Bad, Tuple-Bad, and Type Selection) -/

/-- The image edge finset of a graph copy `φ : F.Copy H`. -/
private def copyImgEdges {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {H : SimpleGraph (Fin N)} (φ : F.Copy H) : Finset (Sym2 (Fin N)) :=
  F.edgeFinset.image (Sym2.map φ)

private lemma card_copyImgEdges {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {H : SimpleGraph (Fin N)} (φ : F.Copy H) :
    (copyImgEdges φ).card = F.edgeSet.ncard := by
  have hinj : Function.Injective (Sym2.map φ) :=
    Sym2.map.injective fun x y h => φ.injective h
  rw [copyImgEdges, Finset.card_image_of_injective _ hinj,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma mem_copyImgEdges_iff {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {H : SimpleGraph (Fin N)} (φ : F.Copy H) (u v : Fin k) :
    s(φ u, φ v) ∈ copyImgEdges φ ↔ F.Adj u v := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e, heF, heq⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at heF
      rw [Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← φ.injective h1, ← φ.injective h2]; exact heF
      · rw [← φ.injective h1, ← φ.injective h2]; exact heF.symm
  · intro huv
    exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩

private lemma copyImgEdges_subset_induced {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (φ : F.Copy H) :
    copyImgEdges φ ⊆
      H.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ Finset.univ.image φ) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he₀
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (φ.toHom.map_rel he₀), ?_⟩
    intro w hw
    rw [Sym2.map_mk, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

/-- Non-isomorphic graphs without isolated vertices cannot share the same image edge set. -/
private lemma copyImgEdges_ne_of_not_iso {k₁ k₂ N : ℕ} (hk : k₁ = k₂)
    {F₁ : SimpleGraph (Fin k₁)} {F₂ : SimpleGraph (Fin k₂)}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    {H : SimpleGraph (Fin N)}
    (hmin₁ : ∀ u : Fin k₁, 1 ≤ F₁.degree u)
    (hnotiso : IsEmpty (F₁ ≃g F₂))
    (φ₁ : F₁.Copy H) (φ₂ : F₂.Copy H) :
    copyImgEdges φ₁ ≠ copyImgEdges φ₂ := by
  subst hk
  intro heq
  have himg : ∀ u : Fin k₁, ∃ v : Fin k₁, φ₁ u = φ₂ v := by
    intro u
    have hpos : 0 < (F₁.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hmin₁ u)
    rcases Finset.card_pos.mp hpos with ⟨u', hu'⟩
    rw [SimpleGraph.mem_neighborFinset] at hu'
    have hmem : s(φ₁ u, φ₁ u') ∈ copyImgEdges φ₂ := by
      rw [← heq]; exact (mem_copyImgEdges_iff φ₁ u u').mpr hu'
    rcases Finset.mem_image.mp hmem with ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨x, h1.symm⟩
      · exact ⟨y, h2.symm⟩
  choose g hg using himg
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    exact φ₁.injective ((hg u₁).trans ((congrArg φ₂ h).trans (hg u₂).symm))
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  let iso : F₁ ≃g F₂ :=
    { Equiv.ofBijective g hg_bij with
      map_rel_iff' := by
        intro u v
        change F₂.Adj (g u) (g v) ↔ F₁.Adj u v
        rw [← mem_copyImgEdges_iff φ₂, ← hg u, ← hg v, ← heq, mem_copyImgEdges_iff φ₁] }
  exact hnotiso.false iso

/-- In a graph `H` of max degree `≤ D`, any vertex set `U` of size `k` induces at most
`D * k` edges. -/
private lemma card_edges_in_subset_le {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hD : ∀ w, H.degree w ≤ D) (U : Finset (Fin N)) :
    (H.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)).card ≤ D * U.card := by
  have h1 : 2 * (inducedFin H U).edgeSet.ncard = ∑ v ∈ U, (U.filter (H.Adj v)).card :=
    two_mul_inducedFin_edgeSet_ncard H U
  have h2 : ∑ v ∈ U, (U.filter (H.Adj v)).card ≤ U.card * D := by
    calc ∑ v ∈ U, (U.filter (H.Adj v)).card
        ≤ ∑ v ∈ U, H.degree v := Finset.sum_le_sum fun v _ =>
          Finset.card_le_card fun w hw =>
            (SimpleGraph.mem_neighborFinset H v w).mpr (Finset.mem_filter.mp hw).2
      _ ≤ ∑ _v ∈ U, D := Finset.sum_le_sum fun v _ => hD v
      _ = U.card * D := by simp
  rw [← inducedFin_edgeSet_ncard]
  have hcomm : U.card * D = D * U.card := mul_comm _ _
  omega

/-- Extract `⌊S.card / 2⌋` pairwise disjoint 2-element subsets from any finset `S`. -/
private lemma exists_disjoint_pairs {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ P : Finset (Finset α),
      (∀ p ∈ P, p ⊆ S ∧ p.card = 2) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.card = S.card / 2 := by
  classical
  suffices h : ∀ m : ℕ, ∀ T : Finset α, T.card = m →
      ∃ P : Finset (Finset α),
        (∀ p ∈ P, p ⊆ T ∧ p.card = 2) ∧
        (P : Set (Finset α)).PairwiseDisjoint id ∧
        P.card = T.card / 2 from
    h S.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hT
    by_cases hlt : T.card < 2
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp; omega
    · push Not at hlt
      rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨a, haT⟩
      have hpos' : 0 < (T.erase a).card := by rw [Finset.card_erase_of_mem haT]; omega
      rcases Finset.card_pos.mp hpos' with ⟨b, hbT⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hbT).1
      have hbT' : b ∈ T := Finset.mem_of_mem_erase hbT
      let T' := (T.erase a).erase b
      have hT'card : T'.card = T.card - 2 := by
        rw [Finset.card_erase_of_mem hbT, Finset.card_erase_of_mem haT]
        omega
      rcases ih T'.card (by omega) T' rfl with ⟨P', hP'sub, hP'disj, hP'card⟩
      let p₀ : Finset α := {a, b}
      have hp₀card : p₀.card = 2 := Finset.card_pair hba.symm
      have hp₀sub : p₀ ⊆ T := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haT
        · rwa [Finset.mem_singleton.mp hx']
      have hp₀_disj : ∀ p ∈ P', Disjoint p₀ p := by
        intro p hp
        rw [Finset.disjoint_left]
        intro x hx₀ hxp
        have hxT' := (hP'sub p hp).1 hxp
        rcases Finset.mem_insert.mp hx₀ with rfl | hx'
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxT')).1 rfl
        · rw [Finset.mem_singleton.mp hx'] at hxT'
          exact (Finset.mem_erase.mp hxT').1 rfl
      have hp₀_notmem : p₀ ∉ P' := by
        intro hmem
        have hd := hp₀_disj p₀ hmem
        exact Finset.disjoint_left.mp hd (Finset.mem_insert_self a {b})
          (Finset.mem_insert_self a {b})
      refine ⟨insert p₀ P', ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨hp₀sub, hp₀card⟩
        · exact ⟨(hP'sub p hp').1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
            (hP'sub p hp').2⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
          rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
        · exact absurd rfl hne
        · exact hp₀_disj p₂ hp₂'
        · exact (hp₀_disj p₁ hp₁').symm
        · exact hP'disj hp₁' hp₂' hne
      · rw [Finset.card_insert_of_notMem hp₀_notmem, hP'card, hT'card]
        omega

/-- A copy `φ` is repeat-bad if at least `θ * a / 2` of its edges lie in blocks containing
at least two edges of `φ`. -/
private def IsRepeatBad {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} (ℬ : List (ExtractedBlock N)) (θ : ℝ) (a : ℕ)
    (φ : F.Copy J) : Prop :=
  let E := copyImgEdges φ
  θ * (a : ℝ) / 2 ≤
    ((E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧ 2 ≤ (E ∩ ℬ[i].E).card)).card : ℝ)

/-- Every repeat-bad edge set supplies `j = ⌊θ * a / 12⌋` pairwise disjoint same-block pairs. -/
private lemma repeatBad_exists_disjoint_pairs {N : ℕ} (ℬ : List (ExtractedBlock N))
    (hdisj : ∀ i j : Fin ℬ.length, i ≠ j → Disjoint ℬ[i].E ℬ[j].E)
    {E : Finset (Sym2 (Fin N))} {θ : ℝ} {a : ℕ}
    (hrep : θ * (a : ℝ) / 2 ≤
      ((E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧ 2 ≤ (E ∩ ℬ[i].E).card)).card : ℝ))
    (j : ℕ) (hj : (j : ℝ) ≤ θ * (a : ℝ) / 6) :
    ∃ Q : Finset (Finset (Sym2 (Fin N))),
      Q.card = j ∧
      (∀ p ∈ Q, p ⊆ E ∧ p.card = 2 ∧ ∃ i : Fin ℬ.length, p ⊆ ℬ[i].E) ∧
      (Q : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id := by
  classical
  let I₂ : Finset (Fin ℬ.length) := Finset.univ.filter (fun i => 2 ≤ (E ∩ ℬ[i].E).card)
  have hP : ∀ i : Fin ℬ.length, ∃ P : Finset (Finset (Sym2 (Fin N))),
      (∀ p ∈ P, p ⊆ E ∩ ℬ[i].E ∧ p.card = 2) ∧
      (P : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id ∧
      P.card = (E ∩ ℬ[i].E).card / 2 := fun i => exists_disjoint_pairs (E ∩ ℬ[i].E)
  choose Pf hPf_sub hPf_disj hPf_card using hP
  let Pall : Finset (Finset (Sym2 (Fin N))) := I₂.biUnion Pf
  have hPf_pairwise : (I₂ : Set (Fin ℬ.length)).PairwiseDisjoint Pf := by
    intro i _ j' _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hcard2 := (hPf_sub i p hpi).2
    rcases Finset.card_pos.mp (by omega : 0 < p.card) with ⟨e, hep⟩
    have he₁ : e ∈ ℬ[i].E := (Finset.mem_inter.mp ((hPf_sub i p hpi).1 hep)).2
    have he₂ : e ∈ ℬ[j'].E := (Finset.mem_inter.mp ((hPf_sub j' p hpj).1 hep)).2
    exact Finset.disjoint_left.mp (hdisj i j' hij) he₁ he₂
  have hPall_card : Pall.card = ∑ i ∈ I₂, (E ∩ ℬ[i].E).card / 2 := by
    rw [Finset.card_biUnion hPf_pairwise]
    exact Finset.sum_congr rfl fun i _ => hPf_card i
  have hErep_le :
      (E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧ 2 ≤ (E ∩ ℬ[i].E).card)).card ≤
      ∑ i ∈ I₂, (E ∩ ℬ[i].E).card := by
    have hsub : E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧ 2 ≤ (E ∩ ℬ[i].E).card) ⊆
        I₂.biUnion (fun i => E ∩ ℬ[i].E) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, i, hei, hcard⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
        Finset.mem_inter.mpr ⟨heE, hei⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3mul : ∑ i ∈ I₂, (E ∩ ℬ[i].E).card ≤ 3 * Pall.card := by
    rw [hPall_card, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 : 2 ≤ (E ∩ ℬ[i].E).card := (Finset.mem_filter.mp hi).2
    omega
  have hj_le : j ≤ Pall.card := by
    have h3r : ((E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧
        2 ≤ (E ∩ ℬ[i].E).card)).card : ℝ) ≤ 3 * (Pall.card : ℝ) := by
      have hnat : (E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧
          2 ≤ (E ∩ ℬ[i].E).card)).card ≤ 3 * Pall.card := le_trans hErep_le h3mul
      exact_mod_cast hnat
    have : (j : ℝ) ≤ (Pall.card : ℝ) := by linarith
    exact_mod_cast this
  rcases Finset.exists_subset_card_eq hj_le with ⟨Q, hQsub, hQcard⟩
  refine ⟨Q, hQcard, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp (hQsub hp) with ⟨i, _, hpi⟩
    rcases hPf_sub i p hpi with ⟨hsub, hcard⟩
    exact ⟨hsub.trans Finset.inter_subset_left, hcard, i, hsub.trans Finset.inter_subset_right⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_biUnion.mp (hQsub hp₁) with ⟨i₁, _, hi₁⟩
    rcases Finset.mem_biUnion.mp (hQsub hp₂) with ⟨i₂, _, hi₂⟩
    by_cases heq : i₁ = i₂
    · subst heq; exact hPf_disj i₁ hi₁ hi₂ hne
    · have hs₁ := (hPf_sub i₁ p₁ hi₁).1.trans Finset.inter_subset_right
      have hs₂ := (hPf_sub i₂ p₂ hi₂).1.trans Finset.inter_subset_right
      exact (hdisj i₁ i₂ heq).mono hs₁ hs₂

open Classical in
/-- Count of repeat-bad edge subsets `E_sub` of size `a` inside a fixed `k`-vertex set `U`. -/
private lemma card_repeatBad_edges_on_U_le {N D k a ℓ₂ j : ℕ}
    (J : SimpleGraph (Fin N)) [DecidableRel J.Adj] (hD : ∀ w, J.degree w ≤ D)
    (ℬ : List (ExtractedBlock N))
    (hdisj : ∀ i₁ i₂ : Fin ℬ.length, i₁ ≠ i₂ → Disjoint ℬ[i₁].E ℬ[i₂].E)
    (hBsz : ∀ i : Fin ℬ.length, ℬ[i].E.card ≤ ℓ₂ * ℓ₂)
    (U : Finset (Fin N)) (hU : U.card = k) :
    let E_U := J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)
    ((E_U.powersetCard a).filter (fun E =>
      ∃ Q : Finset (Finset (Sym2 (Fin N))),
        Q.card = j ∧
        (∀ p ∈ Q, p ⊆ E ∧ p.card = 2 ∧ ∃ i : Fin ℬ.length, p ⊆ ℬ[i].E) ∧
        (Q : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)).card ≤
      ((D * k * (ℓ₂ * ℓ₂)).choose j) * ((D * k).choose (a - 2 * j)) := by
  intro E_U
  let P_U : Finset (Finset (Sym2 (Fin N))) :=
    (Finset.univ : Finset (Fin ℬ.length)).biUnion (fun i => (E_U ∩ ℬ[i].E).powersetCard 2)
  have hEU_le : E_U.card ≤ D * k := by
    rw [← hU]; exact card_edges_in_subset_le J hD U
  have hPU_le : P_U.card ≤ D * k * (ℓ₂ * ℓ₂) := by
    have hdisj_inter :
        (↑(Finset.univ : Finset (Fin ℬ.length)) : Set (Fin ℬ.length)).PairwiseDisjoint
          (fun i => E_U ∩ ℬ[i].E) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      exact (hdisj i₁ i₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum_le : ∑ i : Fin ℬ.length, (E_U ∩ ℬ[i].E).card ≤ E_U.card := by
      rw [← Finset.card_biUnion hdisj_inter]
      refine Finset.card_le_card fun e he => ?_
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact (Finset.mem_inter.mp hi).1
    calc P_U.card
        ≤ ∑ i : Fin ℬ.length, ((E_U ∩ ℬ[i].E).powersetCard 2).card := Finset.card_biUnion_le
      _ = ∑ i : Fin ℬ.length, ((E_U ∩ ℬ[i].E).card).choose 2 :=
          Finset.sum_congr rfl fun i _ => Finset.card_powersetCard 2 _
      _ ≤ ∑ i : Fin ℬ.length, (E_U ∩ ℬ[i].E).card * (ℓ₂ * ℓ₂) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set c := (E_U ∩ ℬ[i].E).card
          have hc_le : c ≤ ℓ₂ * ℓ₂ :=
            (Finset.card_le_card Finset.inter_subset_right).trans (hBsz i)
          have hch : c.choose 2 ≤ c * c := by
            rw [Nat.choose_two_right]
            exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left c (Nat.sub_le c 1))
          exact hch.trans (Nat.mul_le_mul_left c hc_le)
      _ = (∑ i : Fin ℬ.length, (E_U ∩ ℬ[i].E).card) * (ℓ₂ * ℓ₂) := (Finset.sum_mul _ _ _).symm
      _ ≤ E_U.card * (ℓ₂ * ℓ₂) := Nat.mul_le_mul_right _ hsum_le
      _ ≤ D * k * (ℓ₂ * ℓ₂) := Nat.mul_le_mul_right _ hEU_le
  let S_bad := (E_U.powersetCard a).filter (fun E =>
    ∃ Q : Finset (Finset (Sym2 (Fin N))),
      Q.card = j ∧
      (∀ p ∈ Q, p ⊆ E ∧ p.card = 2 ∧ ∃ i : Fin ℬ.length, p ⊆ ℬ[i].E) ∧
      (Q : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
  let Target := (P_U.powersetCard j) ×ˢ (E_U.powersetCard (a - 2 * j))
  have hdec : S_bad ⊆ Target.image (fun pr => pr.1.biUnion id ∪ pr.2) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEp, Q, hQcard, hQprop, hQdisj⟩
    rcases Finset.mem_powersetCard.mp hEp with ⟨hEEU, hEcard⟩
    have hQPU : Q ⊆ P_U := by
      intro p hp
      rcases hQprop p hp with ⟨hpE, hp2, i, hpi⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hp2⟩⟩
      exact Finset.subset_inter (hpE.trans hEEU) hpi
    have hbi_sub : Q.biUnion id ⊆ E := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨p, hpQ, hep⟩
      exact (hQprop p hpQ).1 hep
    have hbi_card : (Q.biUnion id).card = 2 * j := by
      rw [Finset.card_biUnion hQdisj]
      calc ∑ p ∈ Q, p.card = ∑ _p ∈ Q, 2 := Finset.sum_congr rfl fun p hp => (hQprop p hp).2.1
        _ = Q.card * 2 := by simp
        _ = 2 * j := by rw [hQcard]; ring
    let E_rem := E \ Q.biUnion id
    have hrem_card : E_rem.card = a - 2 * j := by
      rw [Finset.card_sdiff_of_subset hbi_sub, hEcard, hbi_card]
    refine Finset.mem_image.mpr ⟨(Q, E_rem), Finset.mem_product.mpr ⟨
      Finset.mem_powersetCard.mpr ⟨hQPU, hQcard⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hEEU, hrem_card⟩⟩, ?_⟩
    exact Finset.union_sdiff_of_subset hbi_sub
  calc S_bad.card
      ≤ (Target.image (fun pr => pr.1.biUnion id ∪ pr.2)).card := Finset.card_le_card hdec
    _ ≤ Target.card := Finset.card_image_le
    _ = (P_U.card.choose j) * (E_U.card.choose (a - 2 * j)) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
    _ ≤ ((D * k * (ℓ₂ * ℓ₂)).choose j) * ((D * k).choose (a - 2 * j)) :=
        Nat.mul_le_mul (Nat.choose_le_choose j hPU_le) (Nat.choose_le_choose (a - 2 * j) hEU_le)

/-- Common `J₀`-neighborhood of a vertex finset `W`. -/
private def commonNbrs {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (W : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun z => ∀ w ∈ W, J₀.Adj w z)

/-- A role `v` of a copy `φ` is defective if there is a tuple `W` of `2..s` host vertices,
each seeing `≥ (1 - 5*ε)` of `φ`'s actual neighbors of `v` in `J₀`, with `|CN_{J₀}(W)| ≤ T`. -/
private def IsDefectiveRole {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (s : ℕ) (ε T : ℝ) (φ : F.Copy J) (v : Fin k) : Prop :=
  ∃ W : Finset (Fin N), 2 ≤ W.card ∧ W.card ≤ s ∧
    ((commonNbrs J₀ W).card : ℝ) ≤ T ∧
    ∀ w ∈ W, (1 - 5 * ε) * (F.degree v : ℝ) ≤
      (((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ)

/-- A copy `φ` is tuple-bad if its defective roles have total degree at least `a / 8`. -/
private def IsTupleBad {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J : SimpleGraph (Fin N)} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (s : ℕ) (ε T : ℝ) (a : ℕ) (φ : F.Copy J) : Prop :=
  by
    classical
    exact (a : ℝ) / 8 ≤
      ∑ v ∈ Finset.univ.filter (IsDefectiveRole J₀ s ε T φ), (F.degree v : ℝ)

/-- Every defective role's witnessing tuple `W` lies in `N²_J(φ v)` and restricts at least
`3/4` of `v`'s neighbors into `commonNbrs J₀ W`. -/
private lemma defectiveRole_three_quarters {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J J₀ : SimpleGraph (Fin N)} [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hJ₀J : J₀ ≤ J) {s : ℕ} {ε T : ℝ} (hε : 0 ≤ ε) (hsε : (s : ℝ) * (5 * ε) ≤ 1 / 4)
    {φ : F.Copy J} {v : Fin k} (hdeg_pos : 0 < F.degree v)
    (hdef : IsDefectiveRole J₀ s ε T φ v) :
    ∃ W : Finset (Fin N), 2 ≤ W.card ∧ W.card ≤ s ∧
      ((commonNbrs J₀ W).card : ℝ) ≤ T ∧
      (∀ w ∈ W, ∃ z ∈ J.neighborFinset (φ v), J.Adj z w) ∧
      (3 / 4 : ℝ) * (F.degree v : ℝ) ≤
        (((F.neighborFinset v).filter (fun u => φ u ∈ commonNbrs J₀ W)).card : ℝ) := by
  classical
  rcases hdef with ⟨W, hW2, hWs, hWT, hWadj⟩
  have hbad : (((F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W)).card : ℝ) ≤
      (1 / 4 : ℝ) * (F.degree v : ℝ) := by
    have hsub : (F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W) ⊆
        W.biUnion (fun w => (F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huN, hnotCN⟩
      simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnotCN
      rcases hnotCN with ⟨w, hwW, hnotadj⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨huN, hnotadj⟩⟩
    have hle1 : ((F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W)).card ≤
        ∑ w ∈ W, ((F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle_r : (((F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W)).card : ℝ) ≤
        ∑ w ∈ W, (((F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))).card : ℝ) := by
      exact_mod_cast hle1
    have hterm : ∀ w ∈ W,
        (((F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))).card : ℝ) ≤
          5 * ε * (F.degree v : ℝ) := by
      intro w hw
      have hcomp := Finset.card_filter_add_card_filter_not (s := F.neighborFinset v)
        (fun u => J₀.Adj w (φ u))
      have hcr : (((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) +
          (((F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))).card : ℝ) =
          (F.degree v : ℝ) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact_mod_cast hcomp
      linarith [hWadj w hw]
    calc (((F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W)).card : ℝ)
        ≤ ∑ w ∈ W, (((F.neighborFinset v).filter (fun u => ¬J₀.Adj w (φ u))).card : ℝ) := hle_r
      _ ≤ ∑ _w ∈ W, (5 * ε * (F.degree v : ℝ)) := Finset.sum_le_sum hterm
      _ = (W.card : ℝ) * (5 * ε * (F.degree v : ℝ)) := by simp
      _ ≤ (s : ℝ) * (5 * ε * (F.degree v : ℝ)) := by
          have : (W.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hWs
          have hnn : 0 ≤ 5 * ε * (F.degree v : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right this hnn
      _ = ((s : ℝ) * (5 * ε)) * (F.degree v : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (F.degree v : ℝ) :=
          mul_le_mul_of_nonneg_right hsε (Nat.cast_nonneg _)
  have hcomp := Finset.card_filter_add_card_filter_not (s := F.neighborFinset v)
    (fun u => φ u ∈ commonNbrs J₀ W)
  have hcr : (((F.neighborFinset v).filter (fun u => φ u ∈ commonNbrs J₀ W)).card : ℝ) +
      (((F.neighborFinset v).filter (fun u => φ u ∉ commonNbrs J₀ W)).card : ℝ) =
      (F.degree v : ℝ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hcomp
  have h34 : (3 / 4 : ℝ) * (F.degree v : ℝ) ≤
      (((F.neighborFinset v).filter (fun u => φ u ∈ commonNbrs J₀ W)).card : ℝ) := by linarith
  refine ⟨W, hW2, hWs, hWT, ?_, h34⟩
  intro w hw
  have hpos : (0 : ℝ) < (((F.neighborFinset v).filter (fun u => φ u ∈ commonNbrs J₀ W)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) h34
  have hpos_n : 0 < ((F.neighborFinset v).filter (fun u => φ u ∈ commonNbrs J₀ W)).card := by
    exact_mod_cast hpos
  rcases Finset.card_pos.mp hpos_n with ⟨u, hu⟩
  rcases Finset.mem_filter.mp hu with ⟨huN, huCN⟩
  have huv : F.Adj v u := (SimpleGraph.mem_neighborFinset F v u).mp huN
  have hJvu : J.Adj (φ v) (φ u) := φ.toHom.map_rel huv
  have hJ₀wu : J₀.Adj w (φ u) := (Finset.mem_filter.mp huCN).2 w hw
  exact ⟨φ u, (SimpleGraph.mem_neighborFinset J (φ v) (φ u)).mpr hJvu, (hJ₀J hJ₀wu).symm⟩

open Classical in
/-- Fiber bound for tuple-bad edge subsets via Lemma 2.4 (`restricted_star_count_le_exp`). -/
private lemma card_tupleBad_fiber_le {N D k a : ℕ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    {T : ℝ} (hTpos : 0 < T) (hTD : T ≤ (D : ℝ))
    (hDpos : 0 < D) (hkpos : 0 < k) (hapos : 0 < a)
    (E_U : Finset (Sym2 (Fin N))) (hEU_le : E_U.card ≤ D * k)
    (embU : Fin k ↪o Fin N) (W : Fin k → Finset (Fin N))
    (hWT : ∀ i, (W i).Nonempty → ((commonNbrs J₀ (W i)).card : ℝ) ≤ T)
    (t : Fin k → Fin (D + 1))
    (ht_sum : ∑ i : Fin k, (t i).1 ≤ a)
    (ht_ge : (a : ℝ) / 32 ≤ ((∑ i : Fin k, (t i).1 : ℕ) : ℝ))
    (S_tup : Finset (Finset (Sym2 (Fin N)))) :
    let fib := S_tup.filter (fun E =>
      ∃ (S : Fin k → Finset (Fin N)) (E_rem : Finset (Sym2 (Fin N))),
        (∀ i, S i ⊆ commonNbrs J₀ (W i) ∧ (S i).card = (t i).1 ∧
          ((t i).1 > 0 → (W i).Nonempty)) ∧
        E_rem ⊆ E_U ∧ E_rem.card = a - ∑ i, (t i).1 ∧
        E = (Finset.univ.biUnion (fun i => (S i).image (fun y => s(embU i, y)))) ∪ E_rem)
    (fib.card : ℝ) ≤
      Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
        ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) := by
  intro fib
  by_cases hne : fib.Nonempty
  · rcases hne with ⟨E₀, hE₀⟩
    rcases (Finset.mem_filter.mp hE₀).2 with ⟨S₀, _, hS₀, _, _, _⟩
    have htW : ∀ i, 0 < (t i).1 → (W i).Nonempty := fun i hi => (hS₀ i).2.2 hi
    let C : Fin k → ℕ := fun i => (commonNbrs J₀ (W i)).card
    let t' : Fin k → ℕ := fun i => (t i).1
    let ProdS := Fintype.piFinset (fun i : Fin k => (commonNbrs J₀ (W i)).powersetCard (t' i))
    let RemS := E_U.powersetCard (a - ∑ i, t' i)
    have hsub_fib : fib ⊆
        (ProdS ×ˢ RemS).image (fun pr =>
          (Finset.univ.biUnion (fun i => (pr.1 i).image (fun y => s(embU i, y)))) ∪ pr.2) := by
      intro E hE
      rcases (Finset.mem_filter.mp hE).2 with ⟨S, E_rem, hS, hrem_sub, hrem_card, hEeq⟩
      refine Finset.mem_image.mpr ⟨(S, E_rem), Finset.mem_product.mpr ⟨?_, ?_⟩, hEeq.symm⟩
      · rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_powersetCard.mpr ⟨(hS i).1, (hS i).2.1⟩
      · exact Finset.mem_powersetCard.mpr ⟨hrem_sub, hrem_card⟩
    have hcard_fib : fib.card ≤
        (∏ i : Fin k, (C i).choose (t' i)) * ((D * k).choose (a - ∑ i, t' i)) := by
      calc fib.card
          ≤ ((ProdS ×ˢ RemS).image _).card := Finset.card_le_card hsub_fib
        _ ≤ (ProdS ×ˢ RemS).card := Finset.card_image_le
        _ = ProdS.card * RemS.card := Finset.card_product _ _
        _ = (∏ i : Fin k, (C i).choose (t' i)) * (E_U.card.choose (a - ∑ i, t' i)) := by
            rw [Fintype.card_piFinset, Finset.card_powersetCard]
            congr 1
            exact Finset.prod_congr rfl fun i _ => Finset.card_powersetCard (t' i) _
        _ ≤ (∏ i : Fin k, (C i).choose (t' i)) * ((D * k).choose (a - ∑ i, t' i)) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hEU_le)
    have hcard_r : (fib.card : ℝ) ≤
        ((∏ i : Fin k, (C i).choose (t' i) : ℕ) : ℝ) *
          (((D * k).choose (a - ∑ i, t' i) : ℕ) : ℝ) := by exact_mod_cast hcard_fib
    have hlem24 := restricted_star_count_le_exp hkpos hDpos hapos C t' ht_sum
    have hdef_ge : ((a : ℝ) / 32) * Real.log ((D : ℝ) / T) ≤
        ∑ i : Fin k, (t' i : ℝ) * Real.log ((D : ℝ) / (C i : ℝ)) := by
      have hlog_ge : ∀ i : Fin k,
          (t' i : ℝ) * Real.log ((D : ℝ) / T) ≤
            (t' i : ℝ) * Real.log ((D : ℝ) / (C i : ℝ)) := by
        intro i
        by_cases hti0 : t' i = 0
        · simp [hti0]
        · have hti_pos : 0 < t' i := Nat.pos_of_ne_zero hti0
          have hCi_pos : 0 < C i := by
            have hcard_S : (S₀ i).card = t' i := (hS₀ i).2.1
            have hsub_S := (hS₀ i).1
            have hle : t' i ≤ C i := by rw [← hcard_S]; exact Finset.card_le_card hsub_S
            omega
          have hCi_r : (0 : ℝ) < (C i : ℝ) := Nat.cast_pos.mpr hCi_pos
          have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
          have hCiT : (C i : ℝ) ≤ T := hWT i (htW i hti_pos)
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hD_r hTpos) ?_)
            (Nat.cast_nonneg _)
          exact div_le_div_of_nonneg_left hD_r.le hCi_r hCiT
      have hsum_cast : (∑ i : Fin k, (t' i : ℝ)) = ((∑ i : Fin k, t' i : ℕ) : ℝ) := by
        exact_mod_cast rfl
      have hlog_nn : 0 ≤ Real.log ((D : ℝ) / T) :=
        Real.log_nonneg ((one_le_div hTpos).mpr hTD)
      calc ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)
          ≤ ((∑ i, t' i : ℕ) : ℝ) * Real.log ((D : ℝ) / T) :=
            mul_le_mul_of_nonneg_right ht_ge hlog_nn
        _ = ∑ i : Fin k, (t' i : ℝ) * Real.log ((D : ℝ) / T) := by
            rw [← hsum_cast, Finset.sum_mul]
        _ ≤ ∑ i : Fin k, (t' i : ℝ) * Real.log ((D : ℝ) / (C i : ℝ)) :=
            Finset.sum_le_sum fun i _ => hlog_ge i
    exact hcard_r.trans (hlem24.trans (Real.exp_le_exp.mpr (by linarith)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le

open Classical in
/-- Count of tuple-bad edge subsets `E_sub` of size `a` on a fixed `k`-vertex set `U`,
via Lemma 2.4 (`restricted_star_count_le_exp`). -/
private lemma card_tupleBad_edges_on_U_le {N D k a s : ℕ}
    (J J₀ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hD : ∀ w, J.degree w ≤ D) {T : ℝ} (hTpos : 0 < T) (hTD : T ≤ (D : ℝ))
    (U : Finset (Fin N)) (hU : U.card = k)
    (hDpos : 0 < D) (hkpos : 0 < k) (hapos : 0 < a) :
    let E_U := J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)
    let embU : Fin k ↪o Fin N := U.orderEmbOfFin hU
    let S_tup := (E_U.powersetCard a).filter (fun E =>
      ∃ (W : Fin k → Finset (Fin N)),
        (∀ i, W i ⊆ (J.neighborFinset (embU i)).biUnion (fun z => J.neighborFinset z) ∧
          (W i).card ≤ s ∧ ((W i).Nonempty → ((commonNbrs J₀ (W i)).card : ℝ) ≤ T)) ∧
        (a : ℝ) / 8 ≤ ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
          ((E.filter (fun e => embU i ∈ e)).card : ℝ) ∧
        (∀ i, (W i).Nonempty →
          (3 / 4 : ℝ) * ((E.filter (fun e => embU i ∈ e)).card : ℝ) ≤
            ((E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card : ℝ)))
    (S_tup.card : ℝ) ≤
      (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
      Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
        ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) := by
  intro E_U embU S_tup
  have hEU_le : E_U.card ≤ D * k := by
    rw [← hU]; exact card_edges_in_subset_le J hD U
  let N2 : Fin k → Finset (Fin N) := fun i =>
    (J.neighborFinset (embU i)).biUnion (fun z => J.neighborFinset z)
  have hN2_le : ∀ i, (N2 i).card ≤ D * D := fun i => by
    calc (N2 i).card
        ≤ ∑ z ∈ J.neighborFinset (embU i), (J.neighborFinset z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ J.neighborFinset (embU i), D := Finset.sum_le_sum fun z _ => hD z
      _ = (J.neighborFinset (embU i)).card * D := by simp
      _ = J.degree (embU i) * D := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ D * D := Nat.mul_le_mul_right D (hD (embU i))
  let WSpace : Finset (Fin k → Finset (Fin N)) :=
    Fintype.piFinset (fun i => (N2 i).powerset.filter (fun W =>
      W.card ≤ s ∧ (W.Nonempty → ((commonNbrs J₀ W).card : ℝ) ≤ T)))
  let TSpace : Finset (Fin k → Fin (D + 1)) :=
    Finset.univ.filter (fun t =>
      (∑ i : Fin k, (t i).1) ≤ a ∧ (a : ℝ) / 32 ≤ ((∑ i : Fin k, (t i).1 : ℕ) : ℝ))
  let fiber : (Fin k → Finset (Fin N)) → (Fin k → Fin (D + 1)) →
      Finset (Finset (Sym2 (Fin N))) := fun W t =>
    S_tup.filter (fun E =>
      ∃ (S : Fin k → Finset (Fin N)) (E_rem : Finset (Sym2 (Fin N))),
        (∀ i, S i ⊆ commonNbrs J₀ (W i) ∧ (S i).card = (t i).1 ∧
          ((t i).1 > 0 → (W i).Nonempty)) ∧
        E_rem ⊆ E_U ∧ E_rem.card = a - ∑ i, (t i).1 ∧
        E = (Finset.univ.biUnion (fun i => (S i).image (fun y => s(embU i, y)))) ∪ E_rem)
  have hcover : S_tup ⊆ (WSpace ×ˢ TSpace).biUnion (fun pr => fiber pr.1 pr.2) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEp, W, hWprop, hsum_deg, h34⟩
    rcases Finset.mem_powersetCard.mp hEp with ⟨hEEU, hEcard⟩
    have hWmem : W ∈ WSpace := by
      rw [Fintype.mem_piFinset]
      intro i
      rcases hWprop i with ⟨h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3⟩
    let restr : Fin k → Sym2 (Fin N) → Prop := fun i e =>
      (W i).Nonempty ∧ ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y)
    let owner : Sym2 (Fin N) → Option (Fin k) := fun e =>
      let I := Finset.univ.filter (fun i : Fin k => restr i e)
      if h : I.Nonempty then some (I.min' h) else none
    let E_i : Fin k → Finset (Sym2 (Fin N)) := fun i => E.filter (fun e => owner e = some i)
    have hEi_sub : ∀ i, E_i i ⊆ E := fun i => Finset.filter_subset _ E
    have hEi_disj :
        (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E_i := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      exact hne (Option.some.inj (h1.symm.trans h2))
    have hEi_card_le_D : ∀ i, (E_i i).card ≤ D := by
      intro i
      have hsub : E_i i ⊆ J.incidenceFinset (embU i) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hown⟩
        have heJ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (hEEU heE)).1
        have hri : restr i e := by
          dsimp only [owner] at hown
          split_ifs at hown with hne
          have hmin := Option.some.inj hown
          rw [← hmin]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        rcases hri.2 with ⟨y, _, rfl⟩
        exact SimpleGraph.mem_incidenceFinset.mpr ⟨heJ, Sym2.mem_mk_left _ _⟩
      exact (Finset.card_le_card hsub).trans
        (by rw [SimpleGraph.card_incidenceFinset_eq_degree]; exact hD (embU i))
    let t : Fin k → Fin (D + 1) := fun i => ⟨(E_i i).card, Nat.lt_succ_of_le (hEi_card_le_D i)⟩
    have hsum_t_le : (∑ i : Fin k, (t i).1) ≤ a := by
      have hbi : (Finset.univ.biUnion E_i).card = ∑ i : Fin k, (E_i i).card :=
        Finset.card_biUnion hEi_disj
      have hsub : Finset.univ.biUnion E_i ⊆ E := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        exact hEi_sub i hei
      have := Finset.card_le_card hsub
      rw [hbi, hEcard] at this
      exact this
    have hsum_t_ge : (a : ℝ) / 32 ≤ ((∑ i : Fin k, (t i).1 : ℕ) : ℝ) := by
      let E_asgn := Finset.univ.biUnion E_i
      have hcard_asgn : E_asgn.card = ∑ i : Fin k, (t i).1 := Finset.card_biUnion hEi_disj
      have hinc_le : ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
          (E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card ≤
          2 * E_asgn.card := by
        have h1 : ∀ i, (W i).Nonempty →
            E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y)) ⊆
              E_asgn.filter (fun e => embU i ∈ e) := by
          intro i hWi e he
          rcases Finset.mem_filter.mp he with ⟨heE, y, hyCN, rfl⟩
          have hri : restr i s(embU i, y) := ⟨hWi, y, hyCN, rfl⟩
          have hne : (Finset.univ.filter (fun j : Fin k => restr j s(embU i, y))).Nonempty :=
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩⟩
          let j₀ := (Finset.univ.filter (fun j : Fin k => restr j s(embU i, y))).min' hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨heE, ?_⟩⟩, Sym2.mem_mk_left _ _⟩
          simp [owner, dite_eq_left hne, j₀]
        calc ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
              (E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card
            ≤ ∑ i : Fin k, (E_asgn.filter (fun e => embU i ∈ e)).card := by
              calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
                    (E_asgn.filter (fun e => embU i ∈ e)).card :=
                      Finset.sum_le_sum fun i hi =>
                        Finset.card_le_card (h1 i (Finset.mem_filter.mp hi).2)
                _ ≤ ∑ i : Fin k, (E_asgn.filter (fun e => embU i ∈ e)).card :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ e ∈ E_asgn, (Finset.univ.filter (fun i : Fin k => embU i ∈ e)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ _e ∈ E_asgn, 2 := by
              refine Finset.sum_le_sum fun e _ => ?_
              induction e using Sym2.ind with
              | _ x y =>
                have hsub : Finset.univ.filter (fun i : Fin k => embU i ∈ s(x, y)) ⊆
                    (Finset.univ.filter (fun i => embU i = x)) ∪
                    (Finset.univ.filter (fun i => embU i = y)) := by
                  intro i hi
                  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hi).2 with h | h
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hc1 : (Finset.univ.filter (fun i : Fin k => embU i = x)).card ≤ 1 :=
                  Finset.card_le_one.mpr fun a ha b hb =>
                    embU.injective ((Finset.mem_filter.mp ha).2.trans
                      (Finset.mem_filter.mp hb).2.symm)
                have hc2 : (Finset.univ.filter (fun i : Fin k => embU i = y)).card ≤ 1 :=
                  Finset.card_le_one.mpr fun a ha b hb =>
                    embU.injective ((Finset.mem_filter.mp ha).2.trans
                      (Finset.mem_filter.mp hb).2.symm)
                exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
          _ = 2 * E_asgn.card := by simp [mul_comm]
      have hinc_r : (3 / 4 : ℝ) * ((a : ℝ) / 8) ≤ 2 * ((∑ i : Fin k, (t i).1 : ℕ) : ℝ) := by
        have hle2 : ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
            ((E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card : ℝ) ≤
            2 * ((∑ i : Fin k, (t i).1 : ℕ) : ℝ) := by
          rw [← hcard_asgn]; exact_mod_cast hinc_le
        have hge1 : (3 / 4 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
            ((E.filter (fun e => embU i ∈ e)).card : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
              ((E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => h34 i (Finset.mem_filter.mp hi).2
        linarith
      linarith
    have htmem : t ∈ TSpace := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_t_le, hsum_t_ge⟩
    refine Finset.mem_biUnion.mpr ⟨(W, t), Finset.mem_product.mpr ⟨hWmem, htmem⟩,
      Finset.mem_filter.mpr ⟨hE, ?_⟩⟩
    let S : Fin k → Finset (Fin N) := fun i =>
      (commonNbrs J₀ (W i)).filter (fun y => s(embU i, y) ∈ E_i i)
    have hSi_eq : ∀ i, (S i).image (fun y => s(embU i, y)) = E_i i := by
      intro i
      ext e
      simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hye⟩, rfl⟩; exact hye
      · intro he
        have hown := (Finset.mem_filter.mp he).2
        have hri : restr i e := by
          dsimp only [owner] at hown
          split_ifs at hown with hne
          rw [← Option.some.inj hown]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        rcases hri.2 with ⟨y, hyCN, rfl⟩
        exact ⟨y, ⟨hyCN, he⟩, rfl⟩
    have hSi_card : ∀ i, (S i).card = (t i).1 := by
      intro i
      have hinj : Set.InjOn (fun y : Fin N => s(embU i, y)) (S i) := by
        intro y₁ _ y₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      rw [← Finset.card_image_of_injOn hinj, hSi_eq i]
    let E_asgn := Finset.univ.biUnion E_i
    have hbi_eq : Finset.univ.biUnion (fun i => (S i).image (fun y => s(embU i, y))) = E_asgn := by
      ext e; simp [E_asgn, hSi_eq]
    have hasgn_sub : E_asgn ⊆ E := by
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩; exact hEi_sub i hei
    have hrem_card : (E \ E_asgn).card = a - ∑ i, (t i).1 := by
      rw [Finset.card_sdiff_of_subset hasgn_sub, hEcard, Finset.card_biUnion hEi_disj]
    refine ⟨S, E \ E_asgn, fun i => ⟨Finset.filter_subset _ _, hSi_card i, ?_⟩,
      Finset.sdiff_subset.trans hEEU, hrem_card, ?_⟩
    · intro htpos
      rcases Finset.card_pos.mp htpos with ⟨e, he⟩
      have hown := (Finset.mem_filter.mp he).2
      dsimp only [owner] at hown
      split_ifs at hown with hne
      rw [← Option.some.inj hown]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
    · rw [hbi_eq]; exact (Finset.union_sdiff_of_subset hasgn_sub).symm
  have hfiber : ∀ W ∈ WSpace, ∀ t ∈ TSpace,
      ((fiber W t).card : ℝ) ≤
        Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
          ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) := fun W hW t ht =>
    card_tupleBad_fiber_le J₀ hTpos hTD hDpos hkpos hapos E_U hEU_le embU W
      (fun i hWi => (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hW) i)).2.2 hWi)
      t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2 S_tup
  have hWS_card : (WSpace.card : ℝ) ≤ (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k := by
    have hnat : WSpace.card ≤ ((D * D + 1) ^ s) ^ k := by
      rw [Fintype.card_piFinset]
      calc ∏ i : Fin k, ((N2 i).powerset.filter (fun W =>
              W.card ≤ s ∧ (W.Nonempty → ((commonNbrs J₀ W).card : ℝ) ≤ T))).card
          ≤ ∏ i : Fin k, ((N2 i).powerset.filter (fun W => W.card ≤ s)).card :=
            Finset.prod_le_prod fun i _ =>
              Finset.card_le_card fun W hW =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hW).1, (Finset.mem_filter.mp hW).2.1⟩
        _ ≤ ∏ i : Fin k, ((N2 i).card + 1) ^ s :=
            Finset.prod_le_prod fun i _ => card_powerset_card_le (N2 i) s
        _ ≤ ∏ _i : Fin k, (D * D + 1) ^ s :=
            Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left (by have := hN2_le i; omega) s
        _ = ((D * D + 1) ^ s) ^ k := by simp
    exact_mod_cast hnat
  have hTS_card : (TSpace.card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ k := by
    have hnat : TSpace.card ≤ (D + 1) ^ k := by
      calc TSpace.card ≤ (Finset.univ : Finset (Fin k → Fin (D + 1))).card :=
            Finset.card_filter_le _ _
        _ = (D + 1) ^ k := by simp
    exact_mod_cast hnat
  set B := Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
    ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))
  have hS_le : (S_tup.card : ℝ) ≤ ((WSpace ×ˢ TSpace).card : ℝ) * B := by
    have h1 : S_tup.card ≤ ∑ pr ∈ WSpace ×ˢ TSpace, (fiber pr.1 pr.2).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h1r : (S_tup.card : ℝ) ≤ ∑ pr ∈ WSpace ×ˢ TSpace, ((fiber pr.1 pr.2).card : ℝ) := by
      exact_mod_cast h1
    calc (S_tup.card : ℝ)
        ≤ ∑ pr ∈ WSpace ×ˢ TSpace, ((fiber pr.1 pr.2).card : ℝ) := h1r
      _ ≤ ∑ _pr ∈ WSpace ×ˢ TSpace, B :=
          Finset.sum_le_sum fun pr hpr =>
            hfiber pr.1 (Finset.mem_product.mp hpr).1 pr.2 (Finset.mem_product.mp hpr).2
      _ = ((WSpace ×ˢ TSpace).card : ℝ) * B := by simp
  have hprod_r : ((WSpace ×ˢ TSpace).card : ℝ) ≤
      (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hWS_card hTS_card (Nat.cast_nonneg _) (by positivity)
  exact hS_le.trans (mul_le_mul_of_nonneg_right hprod_r (Real.exp_pos _).le)

/-- The image vertex set of a copy of a connected graph induces a connected graph in `J`. -/
private lemma inducedFin_image_connected_of_copy {k N : ℕ} {F : SimpleGraph (Fin k)}
    {J : SimpleGraph (Fin N)} (hconn : F.Connected) (φ : F.Copy J) :
    (inducedFin J (Finset.univ.image φ)).Connected := by
  let U := Finset.univ.image φ
  have hmem : ∀ u : Fin k, ∃ i : Fin U.card, U.orderEmbOfFin rfl i = φ u := by
    intro u
    have hrange : φ u ∈ Set.range (U.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem φ (Finset.mem_univ u)
    exact hrange
  have hne : Nonempty (Fin U.card) := by
    rcases hconn.nonempty with ⟨u₀⟩
    rcases hmem u₀ with ⟨i₀, _⟩
    exact ⟨i₀⟩
  refine ⟨fun i j => ?_⟩
  have hiU : U.orderEmbOfFin rfl i ∈ U := Finset.orderEmbOfFin_mem U rfl i
  have hjU : U.orderEmbOfFin rfl j ∈ U := Finset.orderEmbOfFin_mem U rfl j
  rcases Finset.mem_image.mp hiU with ⟨u, _, hu⟩
  rcases Finset.mem_image.mp hjU with ⟨v, _, hv⟩
  have hreach : F.Reachable u v := hconn u v
  rcases hreach with ⟨p⟩
  -- Lift the walk p : F.Walk u v into inducedFin J U
  suffices ∀ {x y : Fin k} (w : F.Walk x y) (ix iy : Fin U.card),
      U.orderEmbOfFin rfl ix = φ x → U.orderEmbOfFin rfl iy = φ y →
      (inducedFin J U).Reachable ix iy from this p i j hu.symm hv.symm
  intro x y w
  induction w with
  | nil =>
    intro ix iy hix hiy
    have : ix = iy := (U.orderEmbOfFin rfl).injective (hix.trans hiy.symm)
    subst this; exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj rest ih =>
    intro ix iz hix hiz
    rcases hmem y with ⟨iy, hiy⟩
    have hadj_ind : (inducedFin J U).Adj ix iy := by
      rw [inducedFin_adj, hix, hiy]
      exact φ.toHom.map_rel hadj
    exact (SimpleGraph.Adj.reachable hadj_ind).trans (ih iy iz hiy hiz)

open Classical in
/-- Every tuple-bad copy `φ : F.Copy J` has `copyImgEdges φ` in the `S_tup` set of its image `U`. -/
private lemma copyImgEdges_mem_Stup_of_tupleBad {k N a s : ℕ}
    {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J J₀ : SimpleGraph (Fin N)} [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hJ₀J : J₀ ≤ J) {ε T : ℝ} (hε : 0 ≤ ε) (hsε : (s : ℝ) * (5 * ε) ≤ 1 / 4)
    (hFa : F.edgeSet.ncard = a) (hFdeg : ∀ v : Fin k, 0 < F.degree v)
    (φ : F.Copy J) (htup : IsTupleBad J₀ s ε T a φ) :
    let U := Finset.univ.image φ
    have hU : U.card = k := by
      have hinj : Function.Injective (φ : Fin k → Fin N) := fun _ _ h => φ.injective h
      exact (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin k)
    let E_U := J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)
    let embU : Fin k ↪o Fin N := U.orderEmbOfFin hU
    copyImgEdges φ ∈ (E_U.powersetCard a).filter (fun E =>
      ∃ (W : Fin k → Finset (Fin N)),
        (∀ i, W i ⊆ (J.neighborFinset (embU i)).biUnion (fun z => J.neighborFinset z) ∧
          (W i).card ≤ s ∧ ((W i).Nonempty → ((commonNbrs J₀ (W i)).card : ℝ) ≤ T)) ∧
        (a : ℝ) / 8 ≤ ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
          ((E.filter (fun e => embU i ∈ e)).card : ℝ) ∧
        (∀ i, (W i).Nonempty →
          (3 / 4 : ℝ) * ((E.filter (fun e => embU i ∈ e)).card : ℝ) ≤
            ((E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card : ℝ))) := by
  intro U hU E_U embU
  have hEsub : copyImgEdges φ ⊆ E_U := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
    · induction e' using Sym2.ind with
      | _ u v =>
        exact φ.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp he')
    · intro w hw
      rcases Sym2.mem_map.mp hw with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem φ (Finset.mem_univ u)
  have hEcard : (copyImgEdges φ).card = a := by
    rw [card_copyImgEdges, hFa]
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hEsub, hEcard⟩, ?_⟩
  -- Build bijection inv : Fin k → Fin k such that embU i = φ (inv i)
  have hinv_ex : ∀ i : Fin k, ∃ v : Fin k, φ v = embU i := by
    intro i
    have hiU : embU i ∈ U := Finset.orderEmbOfFin_mem U hU i
    rcases Finset.mem_image.mp hiU with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  choose inv hinv using hinv_ex
  have hinv_inj : Function.Injective inv := fun i j hij =>
    embU.injective ((hinv i).symm.trans ((congrArg φ hij).trans (hinv j)))
  have hinv_bij : Function.Bijective inv :=
    ⟨hinv_inj, Finite.injective_iff_surjective.mp hinv_inj⟩
  -- For each i : Fin k, pick W i if inv i is defective, else ∅
  have hW_ex : ∀ i : Fin k, ∃ W : Finset (Fin N),
      (W ⊆ (J.neighborFinset (embU i)).biUnion (fun z => J.neighborFinset z) ∧
        W.card ≤ s ∧ (W.Nonempty → ((commonNbrs J₀ W).card : ℝ) ≤ T)) ∧
      (W.Nonempty ↔ IsDefectiveRole J₀ s ε T φ (inv i)) ∧
      (W.Nonempty →
        (3 / 4 : ℝ) * (F.degree (inv i) : ℝ) ≤
          (((F.neighborFinset (inv i)).filter (fun u => φ u ∈ commonNbrs J₀ W)).card : ℝ)) := by
    intro i
    by_cases hd : IsDefectiveRole J₀ s ε T φ (inv i)
    · rcases defectiveRole_three_quarters hJ₀J hε hsε (hFdeg (inv i)) hd with
        ⟨W, hW2, hWs, hWT, hWN2, h34⟩
      refine ⟨W, ⟨?_, hWs, fun _ => hWT⟩, ⟨fun _ => hd, fun _ => Finset.card_pos.mp (by omega)⟩,
        fun _ => h34⟩
      intro w hw
      rcases hWN2 w hw with ⟨z, hzN, hzw⟩
      rw [hinv i] at hzN
      exact Finset.mem_biUnion.mpr ⟨z, hzN, (SimpleGraph.mem_neighborFinset J z w).mpr hzw⟩
    · refine ⟨∅, ⟨Finset.empty_subset _, Nat.zero_le _,
        fun h => False.elim (Finset.not_nonempty_empty h)⟩,
        ⟨fun h => False.elim (Finset.not_nonempty_empty h), fun h => False.elim (hd h)⟩,
        fun h => False.elim (Finset.not_nonempty_empty h)⟩
  choose W hWprop hWiff hW34 using hW_ex
  -- Relate (copyImgEdges φ).filter (embU i ∈ ·) to F.neighborFinset (inv i)
  have hdeg_eq : ∀ i : Fin k,
      ((copyImgEdges φ).filter (fun e => embU i ∈ e)).card = F.degree (inv i) := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun u _ => s(φ (inv i), φ u)) ?_ ?_ ?_
    · intro u hu
      have hadj : F.Adj (inv i) u := (SimpleGraph.mem_neighborFinset F _ _).mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨s(inv i, u), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩, ?_⟩
      rw [← hinv i]
      exact Sym2.mem_mk_left _ _
    · intro u₁ _ u₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact φ.injective h2
      · exact φ.injective (h2.trans h1)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heImg, hi_mem⟩
      rcases Finset.mem_image.mp heImg with ⟨e', he'F, rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : F.Adj x y := SimpleGraph.mem_edgeFinset.mp he'F
        rw [← hinv i] at hi_mem
        rcases Sym2.mem_iff.mp hi_mem with hx | hy
        · have hx' : inv i = x := φ.injective hx
          subst hx'
          exact ⟨y, (SimpleGraph.mem_neighborFinset F _ _).mpr hxy, rfl⟩
        · have hy' : inv i = y := φ.injective hy
          subst hy'
          exact ⟨x, (SimpleGraph.mem_neighborFinset F _ _).mpr hxy.symm, Sym2.eq_swap⟩
  have hcn_eq : ∀ i : Fin k,
      ((copyImgEdges φ).filter
          (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card =
        ((F.neighborFinset (inv i)).filter (fun u => φ u ∈ commonNbrs J₀ (W i))).card := by
    intro i
    symm
    refine Finset.card_bij (fun u _ => s(φ (inv i), φ u)) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huN, huCN⟩
      have hadj : F.Adj (inv i) u := (SimpleGraph.mem_neighborFinset F _ _).mp huN
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨s(inv i, u), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩,
        ⟨φ u, huCN, by rw [hinv i]⟩⟩
    · intro u₁ _ u₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact φ.injective h2
      · exact φ.injective (h2.trans h1)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heImg, y, hyCN, rfl⟩
      rcases Finset.mem_image.mp heImg with ⟨e', he'F, he'eq⟩
      induction e' using Sym2.ind with
      | _ x z =>
        have hxz : F.Adj x z := SimpleGraph.mem_edgeFinset.mp he'F
        simp only [Sym2.map_mk] at he'eq
        rw [← hinv i] at he'eq
        rcases Sym2.eq_iff.mp he'eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx : x = inv i := φ.injective h1
          subst hx
          refine ⟨z, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hxz,
            h2.symm ▸ hyCN⟩, ?_⟩
          rw [hinv i, h2]
        · have hz : z = inv i := φ.injective h2
          subst hz
          refine ⟨x, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hxz.symm,
            h1.symm ▸ hyCN⟩, ?_⟩
          rw [hinv i, h1]
  refine ⟨W, hWprop, ?_, ?_⟩
  · have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
          (((copyImgEdges φ).filter (fun e => embU i ∈ e)).card : ℝ) =
        ∑ v ∈ Finset.univ.filter (IsDefectiveRole J₀ s ε T φ), (F.degree v : ℝ) := by
      refine Finset.sum_bij (fun i _ => inv i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hWiff i).mp (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact hinv_inj h
      · intro v hv
        rcases hinv_bij.2 v with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hWiff i).mpr (Finset.mem_filter.mp hv).2⟩, rfl⟩
      · intro i _; exact_mod_cast hdeg_eq i
    rw [hsum_eq]
    exact htup
  · intro i hWi
    rw [hdeg_eq i, hcn_eq i]
    exact hW34 i hWi

open Classical in
/-- Averaging over the diverse component family `𝒞` to pick one type `C₀ ∈ 𝒞` and a small
edge-deletion set `S_bad ⊆ J.edgeFinset` (of size `≤ budget`) eliminating all repeat-bad and
tuple-bad copies of `inducedFin G C₀`. -/
private lemma exists_good_type_and_prune {n N k a D ℓ₂ s j : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (J J₀ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hJ₀J : J₀ ≤ J) (hD : ∀ w, J.degree w ≤ D) (hDpos : 0 < D)
    (ℬ : List (ExtractedBlock N))
    (hdisj : ∀ i₁ i₂ : Fin ℬ.length, i₁ ≠ i₂ → Disjoint ℬ[i₁].E ℬ[i₂].E)
    (hBsz : ∀ i : Fin ℬ.length, ℬ[i].E.card ≤ ℓ₂ * ℓ₂)
    (𝒞 : Finset (Finset (Fin n))) (h𝒞ne : 𝒞.Nonempty)
    (h𝒞prop : ∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
      (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
      C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)
    (h𝒞noniso : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
      IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂))
    (hGdeg_pos : ∀ v : Fin n, 0 < G.degree v)
    (hkpos : 0 < k) (hapos : 0 < a)
    {θ ε T budget : ℝ} (hTpos : 0 < T) (hTD : T ≤ (D : ℝ))
    (hε : 0 ≤ ε) (hsε : (s : ℝ) * (5 * ε) ≤ 1 / 4) (hj : (j : ℝ) ≤ θ * (a : ℝ) / 6)
    (havg :
      (2 * (J.edgeFinset.card : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) * (a : ℝ)) *
        ((((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) +
          (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
          Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
            ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) ≤
        budget * (𝒞.card : ℝ)) :
    ∃ C₀ ∈ 𝒞, ∃ S_bad ⊆ J.edgeFinset, (S_bad.card : ℝ) ≤ budget ∧
      let J₁ := deleteEdgeFinset J S_bad
      ∀ φ : (inducedFin G C₀).Copy J₁,
        let φJ : (inducedFin G C₀).Copy J :=
          ⟨(SimpleGraph.Hom.ofLE (deleteEdgeFinset_le J S_bad)).comp φ.toHom, φ.injective⟩
        ¬IsRepeatBad ℬ θ a φJ ∧ ¬IsTupleBad J₀ s ε T a φJ := by
  let BadSets : Finset (Fin n) → Finset (Finset (Sym2 (Fin N))) := fun C =>
    (J.edgeFinset.powersetCard a).filter (fun E =>
      ∃ φ : (inducedFin G C).Copy J,
        copyImgEdges φ = E ∧ (IsRepeatBad ℬ θ a φ ∨ IsTupleBad J₀ s ε T a φ))
  let BadEdges : Finset (Fin n) → Finset (Sym2 (Fin N)) := fun C =>
    (BadSets C).biUnion id
  have hBadEdges_sub : ∀ C, BadEdges C ⊆ J.edgeFinset := by
    intro C e he
    rcases Finset.mem_biUnion.mp he with ⟨E, hE, heE⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1 heE
  have hBadEdges_card : ∀ C, (BadEdges C).card ≤ (BadSets C).card * a := by
    intro C
    calc (BadEdges C).card
        ≤ ∑ E ∈ BadSets C, E.card := Finset.card_biUnion_le
      _ = ∑ _E ∈ BadSets C, a :=
          Finset.sum_congr rfl fun E hE =>
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
      _ = (BadSets C).card * a := by simp
  -- Every component C ∈ 𝒞 has positive minimum degree
  have hdeg_pos_C : ∀ C ∈ 𝒞, ∀ i : Fin C.card, 0 < (inducedFin G C).degree i := by
    intro C hC i
    rw [inducedFin_degree_eq]
    have hclosed := (h𝒞prop C hC).2.2.1
    set v := C.orderEmbOfFin rfl i
    have hvC : v ∈ C := Finset.orderEmbOfFin_mem C rfl i
    have hfilt : C.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hclosed v hvC w h, h⟩⟩
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    exact hGdeg_pos v
  -- Distinct types in 𝒞 yield pairwise disjoint BadSets
  have hBadSets_disj : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint BadSets := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro E hE₁ hE₂
    rcases (Finset.mem_filter.mp hE₁).2 with ⟨φ₁, hEq₁, _⟩
    rcases (Finset.mem_filter.mp hE₂).2 with ⟨φ₂, hEq₂, _⟩
    exact copyImgEdges_ne_of_not_iso ((h𝒞prop C₁ hC₁).2.2.2.1.trans (h𝒞prop C₂ hC₂).2.2.2.1.symm)
      (hdeg_pos_C C₁ hC₁) (h𝒞noniso C₁ hC₁ C₂ hC₂ hne) φ₁ φ₂ (hEq₁.trans hEq₂.symm)
  -- Active vertices in J (degree > 0) and connected k-sets containing an active vertex
  let V_act : Finset (Fin N) := Finset.univ.filter (fun w => 0 < J.degree w)
  have hVact_card : V_act.card ≤ 2 * J.edgeFinset.card := by
    have h1 : V_act.card ≤ ∑ w ∈ V_act, J.degree w := by
      calc V_act.card = ∑ _w ∈ V_act, 1 := by simp
        _ ≤ ∑ w ∈ V_act, J.degree w :=
            Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    have h2 : ∑ w ∈ V_act, J.degree w ≤ ∑ w : Fin N, J.degree w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h3 : ∑ w : Fin N, J.degree w = 2 * J.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges J
    omega
  let ConnSets : Finset (Finset (Fin N)) :=
    V_act.biUnion (fun w => (Finset.univ : Finset (Finset (Fin N))).filter
      (fun U => U.card = k ∧ w ∈ U ∧ (inducedFin J U).Connected))
  have hConn_card : ConnSets.card ≤ 2 * J.edgeFinset.card * (4 * D) ^ (k - 1) := by
    calc ConnSets.card
        ≤ ∑ w ∈ V_act, ((Finset.univ : Finset (Finset (Fin N))).filter
            (fun U => U.card = k ∧ w ∈ U ∧ (inducedFin J U).Connected)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ V_act, (4 * D) ^ (k - 1) :=
          Finset.sum_le_sum fun w _ => card_connected_finsets_containing_le J D hD w k hkpos
      _ = V_act.card * (4 * D) ^ (k - 1) := by simp
      _ ≤ 2 * J.edgeFinset.card * (4 * D) ^ (k - 1) :=
          Nat.mul_le_mul_right _ hVact_card
  -- For each U ∈ ConnSets, define S_rep(U) and S_tup(U)
  let S_rep_on : Finset (Fin N) → Finset (Finset (Sym2 (Fin N))) := fun U =>
    let E_U := J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)
    (E_U.powersetCard a).filter (fun E =>
      ∃ Q : Finset (Finset (Sym2 (Fin N))),
        Q.card = j ∧
        (∀ p ∈ Q, p ⊆ E ∧ p.card = 2 ∧ ∃ i : Fin ℬ.length, p ⊆ ℬ[i].E) ∧
        (Q : Set (Finset (Sym2 (Fin N)))).PairwiseDisjoint id)
  let S_tup_on : (U : Finset (Fin N)) → U.card = k → Finset (Finset (Sym2 (Fin N))) := fun U hU =>
    let E_U := J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U)
    let embU : Fin k ↪o Fin N := U.orderEmbOfFin hU
    (E_U.powersetCard a).filter (fun E =>
      ∃ (W : Fin k → Finset (Fin N)),
        (∀ i, W i ⊆ (J.neighborFinset (embU i)).biUnion (fun z => J.neighborFinset z) ∧
          (W i).card ≤ s ∧ ((W i).Nonempty → ((commonNbrs J₀ (W i)).card : ℝ) ≤ T)) ∧
        (a : ℝ) / 8 ≤ ∑ i ∈ Finset.univ.filter (fun i => (W i).Nonempty),
          ((E.filter (fun e => embU i ∈ e)).card : ℝ) ∧
        (∀ i, (W i).Nonempty →
          (3 / 4 : ℝ) * ((E.filter (fun e => embU i ∈ e)).card : ℝ) ≤
            ((E.filter (fun e => ∃ y ∈ commonNbrs J₀ (W i), e = s(embU i, y))).card : ℝ)))
  let AllOn : Finset (Fin N) → Finset (Finset (Sym2 (Fin N))) := fun U =>
    if hU : U.card = k then S_rep_on U ∪ S_tup_on U hU else ∅
  have hcover_all : 𝒞.biUnion BadSets ⊆ ConnSets.biUnion AllOn := by
    intro E hE
    rcases Finset.mem_biUnion.mp hE with ⟨C, hC, hEC⟩
    rcases (Finset.mem_filter.mp hEC).2 with ⟨φ, rfl, hbad⟩
    rcases h𝒞prop C hC with ⟨hCne, hCconn, _, hCcard, hCa⟩
    let U := Finset.univ.image φ
    have hUcard : U.card = k := by
      have hinj : Function.Injective (φ : Fin C.card → Fin N) := fun _ _ h => φ.injective h
      exact (Finset.card_image_of_injective Finset.univ hinj).trans
        ((Finset.card_fin C.card).trans hCcard)
    have hUconn : (inducedFin J U).Connected := inducedFin_image_connected_of_copy hCconn φ
    -- Pick any vertex of inducedFin G C; it has degree > 0 so its image is in V_act
    have hCcard_pos : 0 < C.card := by omega
    let i₀ : Fin C.card := ⟨0, hCcard_pos⟩
    have hdeg0 : 0 < (inducedFin G C).degree i₀ := hdeg_pos_C C hC i₀
    have hnei_pos : 0 < ((inducedFin G C).neighborFinset i₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg0
    rcases Finset.card_pos.mp hnei_pos with ⟨i₁, hi₁⟩
    have hadjJ : J.Adj (φ i₀) (φ i₁) :=
      φ.toHom.map_rel ((SimpleGraph.mem_neighborFinset _ _ _).mp hi₁)
    have hφ0_act : φ i₀ ∈ V_act := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨φ i₁, (SimpleGraph.mem_neighborFinset J _ _).mpr hadjJ⟩
    have hUmem : U ∈ ConnSets := Finset.mem_biUnion.mpr ⟨φ i₀, hφ0_act,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUcard,
        Finset.mem_image_of_mem φ (Finset.mem_univ i₀), hUconn⟩⟩
    refine Finset.mem_biUnion.mpr ⟨U, hUmem, ?_⟩
    simp only [AllOn, dite_eq_left hUcard]
    rcases hbad with hrep | htup
    · refine Finset.mem_union_left _ ?_
      have hEsub : copyImgEdges φ ⊆ J.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ U) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
        · induction e' using Sym2.ind with
          | _ u v => exact φ.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp he')
        · intro w hw
          rcases Sym2.mem_map.mp hw with ⟨u, _, rfl⟩
          exact Finset.mem_image_of_mem φ (Finset.mem_univ u)
      have hEcard : (copyImgEdges φ).card = a := by rw [card_copyImgEdges, hCa]
      rcases repeatBad_exists_disjoint_pairs ℬ hdisj hrep j hj with ⟨Q, hQ1, hQ2, hQ3⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hEsub, hEcard⟩, Q, hQ1, hQ2, hQ3⟩
    · refine Finset.mem_union_right _ ?_
      -- Transport φ from Fin C.card to Fin k via finCongr hCcard
      let eC : Fin k ≃ Fin C.card := finCongr hCcard.symm
      let F' : SimpleGraph (Fin k) := (inducedFin G C).comap eC
      let iso : F' ≃g inducedFin G C :=
        { toEquiv := eC, map_rel_iff' := Iff.rfl }
      let φ' : F'.Copy J :=
        ⟨φ.toHom.comp iso.toHom, fun x y h => eC.injective (φ.injective h)⟩
      have hφ'_apply : ∀ i : Fin k, φ' i = φ (eC i) := fun _ => rfl
      have himg_eq : Finset.univ.image φ' = U := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, U]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨eC i, (hφ'_apply i).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨eC.symm i, by rw [hφ'_apply, eC.apply_symm_apply]⟩
      have hE_eq : copyImgEdges φ' = copyImgEdges φ := by
        ext e
        simp only [copyImgEdges, Finset.mem_image, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨e', he', rfl⟩
          refine ⟨Sym2.map eC e', ?_, ?_⟩
          · induction e' using Sym2.ind with
            | _ u v => exact he'
          · rw [Sym2.map_map]; rfl
        · rintro ⟨e', he', rfl⟩
          refine ⟨Sym2.map eC.symm e', ?_, ?_⟩
          · induction e' using Sym2.ind with
            | _ u v =>
              change (inducedFin G C).Adj (eC (eC.symm u)) (eC (eC.symm v))
              simpa using he'
          · rw [Sym2.map_map]
            have hcomp : ((φ' : Fin k → Fin N) ∘ eC.symm) = (φ : Fin C.card → Fin N) := by
              ext u; simp [hφ'_apply]
            rw [hcomp]
      have hF'a : F'.edgeSet.ncard = a := by
        rw [← hCa]
        have h1 := edgeSet_ncard_le_of_isContained ⟨iso.toCopy⟩
        have h2 := edgeSet_ncard_le_of_isContained ⟨iso.symm.toCopy⟩
        omega
      have hF'deg_eq : ∀ v : Fin k, F'.degree v = (inducedFin G C).degree (eC v) := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun u _ => eC u) ?_ ?_ ?_
        · intro u hu
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.mem_neighborFinset F' _ _).mp hu)
        · intro u₁ _ u₂ _ h; exact eC.injective h
        · intro u hu
          refine ⟨eC.symm u, ?_, eC.apply_symm_apply u⟩
          rw [SimpleGraph.mem_neighborFinset]
          change (inducedFin G C).Adj (eC v) (eC (eC.symm u))
          rw [eC.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      have hF'deg : ∀ v : Fin k, 0 < F'.degree v := fun v => by
        rw [hF'deg_eq v]; exact hdeg_pos_C C hC (eC v)
      have htup' : IsTupleBad J₀ s ε T a φ' := by
        have hfilt_eq : ∀ (v : Fin k) (w : Fin N),
            ((F'.neighborFinset v).filter (fun u => J₀.Adj w (φ' u))).card =
              (((inducedFin G C).neighborFinset (eC v)).filter
                (fun u => J₀.Adj w (φ u))).card := by
          intro v w
          refine Finset.card_bij (fun u _ => eC u) ?_ ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huN, hadj⟩
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.mem_neighborFinset F' _ _).mp huN), hadj⟩
          · intro u₁ _ u₂ _ h; exact eC.injective h
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huN, hadj⟩
            refine ⟨eC.symm u, Finset.mem_filter.mpr ⟨?_, ?_⟩, eC.apply_symm_apply u⟩
            · rw [SimpleGraph.mem_neighborFinset]
              change (inducedFin G C).Adj (eC v) (eC (eC.symm u))
              rw [eC.apply_symm_apply]
              exact (SimpleGraph.mem_neighborFinset _ _ _).mp huN
            · change J₀.Adj w (φ (eC (eC.symm u)))
              rw [eC.apply_symm_apply]; exact hadj
        have hdef_iff : ∀ v : Fin k,
            IsDefectiveRole J₀ s ε T φ' v ↔ IsDefectiveRole J₀ s ε T φ (eC v) := by
          intro v
          constructor <;> rintro ⟨W, h1, h2, h3, h4⟩ <;> refine ⟨W, h1, h2, h3, fun w hw => ?_⟩
          · rw [← hF'deg_eq v, ← hfilt_eq v w]; exact h4 w hw
          · rw [hF'deg_eq v, hfilt_eq v w]; exact h4 w hw
        have hsum : ∑ v ∈ Finset.univ.filter (IsDefectiveRole J₀ s ε T φ'), (F'.degree v : ℝ) =
            ∑ v ∈ Finset.univ.filter (IsDefectiveRole J₀ s ε T φ),
              ((inducedFin G C).degree v : ℝ) := by
          refine Finset.sum_bij (fun v _ => eC v) ?_ ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hdef_iff v).mp (Finset.mem_filter.mp hv).2⟩
          · intro v₁ _ v₂ _ h; exact eC.injective h
          · intro v hv
            exact ⟨eC.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hdef_iff _).mpr (by simpa using (Finset.mem_filter.mp hv).2)⟩,
              eC.apply_symm_apply v⟩
          · intro v _; exact_mod_cast hF'deg_eq v
        change (a : ℝ) / 8 ≤ _
        rw [hsum]; exact htup
      have hmem' := copyImgEdges_mem_Stup_of_tupleBad hJ₀J hε hsε hF'a hF'deg φ' htup'
      rw [← hE_eq]
      convert hmem' using 2
      exact himg_eq.symm
  -- Bound ∑ C ∈ 𝒞, (BadEdges C).card
  set PerU : ℝ :=
    (((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) +
      (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
      Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
        ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))
  have hAllOn_le : ∀ U ∈ ConnSets, ((AllOn U).card : ℝ) ≤ PerU := by
    intro U hU
    rcases Finset.mem_biUnion.mp hU with ⟨w, _, hUw⟩
    have hUcard : U.card = k := (Finset.mem_filter.mp hUw).2.1
    simp only [AllOn, dite_eq_left hUcard]
    have hunion : ((S_rep_on U ∪ S_tup_on U hUcard).card : ℝ) ≤
        ((S_rep_on U).card : ℝ) + ((S_tup_on U hUcard).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hrep_le : ((S_rep_on U).card : ℝ) ≤
        (((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) := by
      exact_mod_cast card_repeatBad_edges_on_U_le J hD ℬ hdisj hBsz U hUcard
    have htup_le := card_tupleBad_edges_on_U_le (s := s) J J₀ hD hTpos hTD
      U hUcard hDpos hkpos hapos
    linarith
  have hsum_bad : ∑ C ∈ 𝒞, ((BadEdges C).card : ℝ) ≤ budget * (𝒞.card : ℝ) := by
    have h1 : ∑ C ∈ 𝒞, (BadEdges C).card ≤ (𝒞.biUnion BadSets).card * a := by
      rw [Finset.card_biUnion hBadSets_disj, Finset.sum_mul]
      exact Finset.sum_le_sum fun C _ => hBadEdges_card C
    have h2 : (𝒞.biUnion BadSets).card ≤ ∑ U ∈ ConnSets, (AllOn U).card :=
      (Finset.card_le_card hcover_all).trans Finset.card_biUnion_le
    have h1r : ∑ C ∈ 𝒞, ((BadEdges C).card : ℝ) ≤ ((𝒞.biUnion BadSets).card : ℝ) * (a : ℝ) := by
      exact_mod_cast h1
    have h2r : ((𝒞.biUnion BadSets).card : ℝ) ≤ ∑ U ∈ ConnSets, ((AllOn U).card : ℝ) := by
      exact_mod_cast h2
    have h3r : ∑ U ∈ ConnSets, ((AllOn U).card : ℝ) ≤ (ConnSets.card : ℝ) * PerU := by
      calc ∑ U ∈ ConnSets, ((AllOn U).card : ℝ)
          ≤ ∑ _U ∈ ConnSets, PerU := Finset.sum_le_sum hAllOn_le
        _ = (ConnSets.card : ℝ) * PerU := by simp
    have h4r : (ConnSets.card : ℝ) ≤
        2 * (J.edgeFinset.card : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) := by
      exact_mod_cast hConn_card
    have hPerU_nn : 0 ≤ PerU := by positivity
    calc ∑ C ∈ 𝒞, ((BadEdges C).card : ℝ)
        ≤ ((𝒞.biUnion BadSets).card : ℝ) * (a : ℝ) := h1r
      _ ≤ (∑ U ∈ ConnSets, ((AllOn U).card : ℝ)) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg _)
      _ ≤ ((ConnSets.card : ℝ) * PerU) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right h3r (Nat.cast_nonneg _)
      _ = (ConnSets.card : ℝ) * (a : ℝ) * PerU := by ring
      _ ≤ (2 * (J.edgeFinset.card : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) * (a : ℝ)) * PerU :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4r (Nat.cast_nonneg _)) hPerU_nn
      _ ≤ budget * (𝒞.card : ℝ) := havg
  -- Pigeonhole over C ∈ 𝒞
  have hex : ∃ C₀ ∈ 𝒞, ((BadEdges C₀).card : ℝ) ≤ budget := by
    by_contra hnone
    push Not at hnone
    have hgt : budget * (𝒞.card : ℝ) < ∑ C ∈ 𝒞, ((BadEdges C).card : ℝ) := by
      calc budget * (𝒞.card : ℝ)
          = ∑ _C ∈ 𝒞, budget := by simp [mul_comm]
        _ < ∑ C ∈ 𝒞, ((BadEdges C).card : ℝ) := Finset.sum_lt_sum_of_nonempty h𝒞ne hnone
    linarith
  rcases hex with ⟨C₀, hC₀, hcard_le⟩
  refine ⟨C₀, hC₀, BadEdges C₀, hBadEdges_sub C₀, hcard_le, ?_⟩
  intro J₁ φ φJ
  have hE_disj : Disjoint (copyImgEdges φJ) (BadEdges C₀) := by
    rw [Finset.disjoint_left]
    intro e heImg heBad
    rcases Finset.mem_image.mp heImg with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj1 : J₁.Adj (φ u) (φ v) := φ.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp he')
      have hnotmem : s(φ u, φ v) ∉ BadEdges C₀ := hadj1.2
      exact hnotmem heBad
  have hE_ne : (copyImgEdges φJ).Nonempty := by
    have hca : (copyImgEdges φJ).card = a := by
      rw [card_copyImgEdges, (h𝒞prop C₀ hC₀).2.2.2.2]
    exact Finset.card_pos.mp (by omega)
  have hnotbad : ¬(IsRepeatBad ℬ θ a φJ ∨ IsTupleBad J₀ s ε T a φJ) := by
    intro hbad
    have hE_subJ : copyImgEdges φJ ⊆ J.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr
          (φJ.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp he'))
    have hE_in_BadSets : copyImgEdges φJ ∈ BadSets C₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hE_subJ, by rw [card_copyImgEdges, (h𝒞prop C₀ hC₀).2.2.2.2]⟩, φJ, rfl, hbad⟩
    rcases hE_ne with ⟨e, he⟩
    have heBad : e ∈ BadEdges C₀ := Finset.mem_biUnion.mpr ⟨copyImgEdges φJ, hE_in_BadSets, he⟩
    exact Finset.disjoint_left.mp hE_disj he heBad
  exact ⟨fun h => hnotbad (Or.inl h), fun h => hnotbad (Or.inr h)⟩

/- ### Section 4: Family 1 — High-`K` Extracted-Block LLL -/

/-- A copy `φ : F.Copy J₁` is high-`K` if it uses at least `θ * a` extracted block edges. -/
private def IsHighKCopy {k N : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J₁ : SimpleGraph (Fin N)} (ℬ : List (ExtractedBlock N)) (θ : ℝ) (a : ℕ)
    (φ : F.Copy J₁) : Prop :=
  let K_edges : Finset (Sym2 (Fin N)) := Finset.univ.biUnion (fun i : Fin ℬ.length => ℬ[i].E)
  θ * (a : ℝ) ≤ ((copyImgEdges φ ∩ K_edges).card : ℝ)

/-- Every non-repeat-bad high-`K` copy hits at least `θ * a / 2` distinct blocks. -/
private lemma card_hit_blocks_ge_of_highK {k N a : ℕ} {F : SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {J J₁ : SimpleGraph (Fin N)} (hJ₁J : J₁ ≤ J) (ℬ : List (ExtractedBlock N))
    {θ : ℝ} (φ : F.Copy J₁)
    (hhigh : IsHighKCopy ℬ θ a φ)
    (hnorep : ¬IsRepeatBad ℬ θ a ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩) :
    θ * (a : ℝ) / 2 ≤
      ((Finset.univ.filter (fun i : Fin ℬ.length =>
        ((copyImgEdges φ) ∩ ℬ[i].E).Nonempty)).card : ℝ) := by
  classical
  let E := copyImgEdges φ
  let φJ : F.Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩
  have hEeq : copyImgEdges φJ = E := rfl
  let K_edges : Finset (Sym2 (Fin N)) := Finset.univ.biUnion (fun i : Fin ℬ.length => ℬ[i].E)
  let E_rep := E.filter (fun e => ∃ i : Fin ℬ.length, e ∈ ℬ[i].E ∧ 2 ≤ (E ∩ ℬ[i].E).card)
  let E_uniq := (E ∩ K_edges) \ E_rep
  let B_hit := Finset.univ.filter (fun i : Fin ℬ.length => (E ∩ ℬ[i].E).Nonempty)
  have hrep_lt : (E_rep.card : ℝ) < θ * (a : ℝ) / 2 := by
    have hnot : ¬(θ * (a : ℝ) / 2 ≤ (E_rep.card : ℝ)) := by
      intro hge
      exact hnorep hge
    exact lt_of_not_ge hnot
  have huniq_le : E_uniq.card ≤ B_hit.card := by
    have hex_blk : ∀ e ∈ E_uniq, ∃ i ∈ B_hit, e ∈ ℬ[i].E ∧ (E ∩ ℬ[i].E).card = 1 := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heK, henotrep⟩
      rcases Finset.mem_inter.mp heK with ⟨heE, hebi⟩
      rcases Finset.mem_biUnion.mp hebi with ⟨i, _, hei⟩
      have hne : (E ∩ ℬ[i].E).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨heE, hei⟩⟩
      have hcard_lt : (E ∩ ℬ[i].E).card < 2 := by
        by_contra hge
        push Not at hge
        exact henotrep (Finset.mem_filter.mpr ⟨heE, i, hei, hge⟩)
      have hpos : 0 < (E ∩ ℬ[i].E).card := Finset.card_pos.mpr hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hei, by omega⟩
    by_cases hne : E_uniq.Nonempty
    · rcases hex_blk hne.choose hne.choose_spec with ⟨i₀, _, _, _⟩
      let f : Sym2 (Fin N) → Fin ℬ.length := fun e =>
        if h : e ∈ E_uniq then (hex_blk e h).choose else i₀
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e he
        have he' : e ∈ E_uniq := Finset.mem_coe.mp he
        simp only [f, dite_eq_left he', Finset.mem_coe]
        exact (hex_blk e he').choose_spec.1
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ E_uniq := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ E_uniq := Finset.mem_coe.mp he₂
        simp only [f, dite_eq_left he₁', dite_eq_left he₂'] at heq
        set i₁ := (hex_blk e₁ he₁').choose
        set i₂ := (hex_blk e₂ he₂').choose
        have hp₁ := (hex_blk e₁ he₁').choose_spec
        have hp₂ := (hex_blk e₂ he₂').choose_spec
        have h2e : e₂ ∈ ℬ[i₁].E := by simpa [heq] using hp₂.2.1
        have h1c : (E ∩ ℬ[i₁].E).card = 1 := hp₁.2.2
        have hm₁ : e₁ ∈ E ∩ ℬ[i₁].E :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp he₁').1).1, hp₁.2.1⟩
        have hm₂ : e₂ ∈ E ∩ ℬ[i₁].E :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp he₂').1).1, h2e⟩
        exact Finset.card_le_one.mp (by omega : (E ∩ ℬ[i₁].E).card ≤ 1) e₁ hm₁ e₂ hm₂
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsplit : (E ∩ K_edges).card ≤ E_rep.card + E_uniq.card := by
    have hsub : E ∩ K_edges ⊆ E_rep ∪ E_uniq := by
      intro e he
      by_cases h : e ∈ E_rep
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsplit_r : ((E ∩ K_edges).card : ℝ) ≤ (E_rep.card : ℝ) + (B_hit.card : ℝ) := by
    have : (E ∩ K_edges).card ≤ E_rep.card + B_hit.card :=
      hsplit.trans (Nat.add_le_add_left huniq_le _)
    exact_mod_cast this
  have hhigh' : θ * (a : ℝ) ≤ ((E ∩ K_edges).card : ℝ) := hhigh
  change θ * (a : ℝ) / 2 ≤ (B_hit.card : ℝ)
  linarith

open Classical in
/-- Family 1 (High-`K` block LLL): produces a block marking `ω₁ : Fin ℬ.length → Bool` that hits
every non-repeat-bad high-`K` copy of `F` in `J₁`, with total weighted block cost `≤ capBound`. -/
private lemma exists_family1_coloring {k N a D ℓ₂ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (hconn : F.Connected)
    (hFa : F.edgeSet.ncard = a)
    (J J₁ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₁.Adj]
    (hJ₁J : J₁ ≤ J) (hD : ∀ w, J.degree w ≤ D)
    (ℬ : List (ExtractedBlock N))
    (hdisj : ∀ i₁ i₂ : Fin ℬ.length, i₁ ≠ i₂ → Disjoint ℬ[i₁].E ℬ[i₂].E)
    (hBsz : ∀ i : Fin ℬ.length, ℬ[i].E.card ≤ ℓ₂ * ℓ₂)
    {θ pK : ℝ} (hpK0 : 0 ≤ pK) (hpK1 : pK ≤ 1)
    (cost : Fin ℬ.length → ℝ) (hcost_nn : ∀ i, 0 ≤ cost i)
    (hlll_num :
      let x := Real.exp (-pK * θ * (a : ℝ) / 4)
      x ≤ 1 / 2 ∧
      ((a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) : ℕ) : ℝ) * x ≤ 1 / 4 ∧
      2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) * x ≤ pK * θ * (a : ℝ) / 4) :
    ∃ ω₁ : Fin ℬ.length → Bool,
      (∀ φ : F.Copy J₁,
        let φJ : F.Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩
        IsHighKCopy ℬ θ a φ → ¬IsRepeatBad ℬ θ a φJ →
          ∃ i : Fin ℬ.length, ω₁ i = true ∧ ((copyImgEdges φ) ∩ ℬ[i].E).Nonempty) ∧
      (∑ i : Fin ℬ.length, if ω₁ i = true then cost i else 0) ≤
        2 * pK * ∑ i : Fin ℬ.length, cost i := by
  let instFintypeCopy : Fintype (F.Copy J₁) := Fintype.ofInjective
    (fun φ : F.Copy J₁ => (φ : Fin k → Fin N))
    (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let κ := { φ : F.Copy J₁ //
    IsHighKCopy ℬ θ a φ ∧
    ¬IsRepeatBad ℬ θ a ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩ }
  let P₁ := bernoulliDist (fun _ : Fin ℬ.length => pK) (fun _ => hpK0) (fun _ => hpK1)
  let S₁ : κ → Finset (Fin ℬ.length) := fun φ =>
    Finset.univ.filter (fun i : Fin ℬ.length => ((copyImgEdges φ.1) ∩ ℬ[i].E).Nonempty)
  let A₁ : κ → (Fin ℬ.length → Bool) → Prop := fun φ ω => ∀ i ∈ S₁ φ, ω i = false
  have hdep₁ : ∀ φ : κ, DependsOn (S₁ φ) (A₁ φ) := fun φ ω₁ ω₂ h => by
    simp only [A₁]
    exact propext (forall₂_congr fun i hi => by rw [h i hi])
  let xval : ℝ := Real.exp (-pK * θ * (a : ℝ) / 4)
  have hx0 : ∀ _ : κ, 0 < xval := fun _ => Real.exp_pos _
  have hx1 : ∀ _ : κ, xval < 1 := fun _ => lt_of_le_of_lt hlll_num.1 (by norm_num)
  have hDJ₁ : ∀ w, J₁.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJ₁J).trans (hD w)
  -- Per-block copy count N₁(i) ≤ a * (ℓ₂ * ℓ₂) * (2 * D^(k - 2))
  have hper_blk : ∀ i : Fin ℬ.length,
      (Finset.univ.filter (fun φ : κ => i ∈ S₁ φ)).card ≤
        a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) := by
    intro i
    let Pairs := F.edgeFinset ×ˢ ℬ[i].E
    let Fiber : Sym2 (Fin k) × Sym2 (Fin N) → Finset κ := fun pr =>
      Finset.univ.filter (fun φ : κ => Sym2.map φ.1 pr.1 = pr.2)
    have hcov : Finset.univ.filter (fun φ : κ => i ∈ S₁ φ) ⊆ Pairs.biUnion Fiber := by
      intro φ hφ
      have hiS : i ∈ S₁ φ := (Finset.mem_filter.mp hφ).2
      rcases (Finset.mem_filter.mp hiS).2 with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨heImg, heB⟩
      rcases Finset.mem_image.mp heImg with ⟨e', he'F, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨(e', Sym2.map φ.1 e'),
        Finset.mem_product.mpr ⟨he'F, heB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hfib_le : ∀ pr ∈ Pairs, (Fiber pr).card ≤ 2 * D ^ (k - 2) := by
      rintro ⟨eF, eJ⟩ hpr
      rcases Finset.mem_product.mp hpr with ⟨heF, _⟩
      induction eF using Sym2.ind with
      | _ u₀ v₀ =>
        induction eJ using Sym2.ind with
        | _ x₀ y₀ =>
          have huv : F.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp heF
          have hcard := card_copy_fixing_sym2_edge_le F J₁ hconn D hDJ₁ u₀ v₀ huv x₀ y₀
          let Sub := { φ : F.Copy J₁ // s(φ u₀, φ v₀) = s(x₀, y₀) }
          have hfin : Finite Sub :=
            Finite.of_injective (fun s : Sub => (s.1 : Fin k → Fin N))
              (fun _ _ h => Subtype.ext (SimpleGraph.Copy.ext (congrFun h)))
          let instSub : Fintype Sub := Fintype.ofFinite Sub
          rw [Nat.card_eq_fintype_card] at hcard
          have hinj : (Fiber (s(u₀, v₀), s(x₀, y₀))).card ≤ Fintype.card Sub := by
            by_cases hne : (Fiber (s(u₀, v₀), s(x₀, y₀))).Nonempty
            · rcases hne with ⟨φ₀, hφ₀⟩
              have h0 : s(φ₀.1 u₀, φ₀.1 v₀) = s(x₀, y₀) := by
                simpa [Fiber, Sym2.map_mk] using (Finset.mem_filter.mp hφ₀).2
              let g : κ → Sub := fun φ =>
                if h : s(φ.1 u₀, φ.1 v₀) = s(x₀, y₀) then ⟨φ.1, h⟩ else ⟨φ₀.1, h0⟩
              have hle : (Fiber (s(u₀, v₀), s(x₀, y₀))).card ≤
                  (Finset.univ : Finset Sub).card := by
                refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
                intro φ₁ hφ₁ φ₂ hφ₂ heq
                have h1 : s(φ₁.1 u₀, φ₁.1 v₀) = s(x₀, y₀) := by
                  simpa [Fiber, Sym2.map_mk] using (Finset.mem_filter.mp (Finset.mem_coe.mp hφ₁)).2
                have h2 : s(φ₂.1 u₀, φ₂.1 v₀) = s(x₀, y₀) := by
                  simpa [Fiber, Sym2.map_mk] using (Finset.mem_filter.mp (Finset.mem_coe.mp hφ₂)).2
                simp only [g, dite_eq_left h1, dite_eq_left h2] at heq
                exact Subtype.ext (congrArg (fun x : Sub => x.1) heq)
              simpa [Finset.card_univ] using hle
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              rw [hne, Finset.card_empty]; exact Nat.zero_le _
          exact hinj.trans hcard
    calc (Finset.univ.filter (fun φ : κ => i ∈ S₁ φ)).card
        ≤ (Pairs.biUnion Fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ pr ∈ Pairs, (Fiber pr).card := Finset.card_biUnion_le
      _ ≤ ∑ _pr ∈ Pairs, (2 * D ^ (k - 2)) := Finset.sum_le_sum hfib_le
      _ = Pairs.card * (2 * D ^ (k - 2)) := by simp
      _ = F.edgeFinset.card * ℬ[i].E.card * (2 * D ^ (k - 2)) := by rw [Finset.card_product]
      _ ≤ a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) := by
          have hFe : F.edgeFinset.card = a := by
            rw [← hFa, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
          rw [hFe]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hBsz i))
  -- Also |S₁ φ| ≤ a for every φ : κ
  have hS₁_card_le : ∀ φ : κ, (S₁ φ).card ≤ a := by
    intro φ
    have hcard_E : (copyImgEdges φ.1).card = a := by rw [card_copyImgEdges, hFa]
    have hle : (S₁ φ).card ≤ (copyImgEdges φ.1).card := by
      have hex : ∀ i ∈ S₁ φ, ∃ e ∈ copyImgEdges φ.1, e ∈ ℬ[i].E := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨e, he⟩
        exact ⟨e, (Finset.mem_inter.mp he).1, (Finset.mem_inter.mp he).2⟩
      by_cases hne : (S₁ φ).Nonempty
      · rcases hex hne.choose hne.choose_spec with ⟨e₀, _, _⟩
        let f : Fin ℬ.length → Sym2 (Fin N) := fun i =>
          if h : i ∈ S₁ φ then (hex i h).choose else e₀
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro i hi
          have hi' : i ∈ S₁ φ := Finset.mem_coe.mp hi
          simp only [f, dite_eq_left hi', Finset.mem_coe]
          exact (hex i hi').choose_spec.1
        · intro i₁ hi₁ i₂ hi₂ heq
          have hi₁' : i₁ ∈ S₁ φ := Finset.mem_coe.mp hi₁
          have hi₂' : i₂ ∈ S₁ φ := Finset.mem_coe.mp hi₂
          simp only [f, dite_eq_left hi₁', dite_eq_left hi₂'] at heq
          by_contra hne_i
          have hm₁ := (hex i₁ hi₁').choose_spec.2
          have hm₂ := (hex i₂ hi₂').choose_spec.2
          rw [← heq] at hm₂
          exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne_i) hm₁ hm₂
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]; exact Nat.zero_le _
    omega
  -- Per-event dependency neighborhood size ≤ a * (a * (ℓ₂ * ℓ₂) * (2 * D^(k - 2)))
  have hdep_card : ∀ φ : κ,
      (Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S₁ φ) (S₁ ψ))).card ≤
        a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) := by
    intro φ
    have hsub : Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S₁ φ) (S₁ ψ)) ⊆
        (S₁ φ).biUnion (fun i => Finset.univ.filter (fun ψ : κ => i ∈ S₁ ψ)) := by
      intro ψ hψ
      have hnd := (Finset.mem_filter.mp hψ).2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨i, hiφ, hiψ⟩
      exact Finset.mem_biUnion.mpr ⟨i, hiφ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiψ⟩⟩
    calc (Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S₁ φ) (S₁ ψ))).card
        ≤ ((S₁ φ).biUnion (fun i => Finset.univ.filter (fun ψ : κ => i ∈ S₁ ψ))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ S₁ φ, (Finset.univ.filter (fun ψ : κ => i ∈ S₁ ψ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S₁ φ, (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) :=
          Finset.sum_le_sum fun i _ => hper_blk i
      _ = (S₁ φ).card * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) := by simp
      _ ≤ a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) := Nat.mul_le_mul_right _ (hS₁_card_le φ)
  -- Verify LLL condition
  have hlll : ∀ φ : κ, prob P₁ (A₁ φ) ≤
      xval * ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S₁ φ) (S₁ ψ)),
        (1 - xval) := by
    intro φ
    have hprob_le : prob P₁ (A₁ φ) ≤ Real.exp (-pK * θ * (a : ℝ) / 2) := by
      have hpeq : prob P₁ (A₁ φ) = ∏ _i ∈ S₁ φ, (1 - pK) := by
        have hba := prob_bernoulli_all_false (fun _ : Fin ℬ.length => pK)
          (fun _ => hpK0) (fun _ => hpK1) (S₁ φ)
        exact (prob_eq_of_iff P₁ (fun _ => Iff.rfl)).trans hba
      rw [hpeq]
      have h1 : ∏ _i ∈ S₁ φ, (1 - pK) ≤ ∏ _i ∈ S₁ φ, Real.exp (-pK) :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun _ _ => one_sub_le_exp_neg pK)
      have h2 : ∏ _i ∈ S₁ φ, Real.exp (-pK) = Real.exp (-pK * ((S₁ φ).card : ℝ)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      have hSge := card_hit_blocks_ge_of_highK hJ₁J ℬ φ.1 φ.2.1 φ.2.2
      refine h1.trans (h2.le.trans (Real.exp_le_exp.mpr ?_))
      have : pK * (θ * (a : ℝ) / 2) ≤ pK * ((S₁ φ).card : ℝ) :=
        mul_le_mul_of_nonneg_left hSge hpK0
      linarith
    let Nφ := Finset.univ.filter (fun ψ : κ => ψ ≠ φ ∧ ¬Disjoint (S₁ φ) (S₁ ψ))
    have hprod_ge : Real.exp (-2 * (Nφ.card : ℝ) * xval) ≤ ∏ _ψ ∈ Nφ, (1 - xval) := by
      have h1 : ∏ _ψ ∈ Nφ, Real.exp (-2 * xval) ≤ ∏ _ψ ∈ Nφ, (1 - xval) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun _ _ => exp_neg_two_mul_le_one_sub (hx0 φ).le hlll_num.1)
      have h2 : ∏ _ψ ∈ Nφ, Real.exp (-2 * xval) = Real.exp (-2 * (Nφ.card : ℝ) * xval) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      rwa [← h2]
    have hN_r : (Nφ.card : ℝ) ≤ ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) := by
      exact_mod_cast hdep_card φ
    have hexp_le : -pK * θ * (a : ℝ) / 2 ≤ -pK * θ * (a : ℝ) / 4 + (-2 * (Nφ.card : ℝ) * xval) := by
      have : 2 * (Nφ.card : ℝ) * xval ≤
          2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) * xval :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_r (by norm_num)) (hx0 φ).le
      linarith [hlll_num.2.2]
    calc prob P₁ (A₁ φ)
        ≤ Real.exp (-pK * θ * (a : ℝ) / 2) := hprob_le
      _ ≤ Real.exp (-pK * θ * (a : ℝ) / 4 + (-2 * (Nφ.card : ℝ) * xval)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = xval * Real.exp (-2 * (Nφ.card : ℝ) * xval) := Real.exp_add _ _
      _ ≤ xval * ∏ _ψ ∈ Nφ, (1 - xval) := mul_le_mul_of_nonneg_left hprod_ge (hx0 φ).le
  -- Apply cond_lll_exists_le for the block cost
  have hBdep : ∀ i ∈ (Finset.univ : Finset (Fin ℬ.length)),
      DependsOn {i} (fun ω : Fin ℬ.length → Bool => ω i = true) :=
    fun i _ ω₁ ω₂ h => by dsimp only; rw [h i (Finset.mem_singleton_self i)]
  obtain ⟨ω₁, havoid, hcost_le⟩ := cond_lll_exists_le P₁ A₁ S₁ hdep₁
    (fun _ => xval) hx0 hx1 hlll
    Finset.univ cost (fun i _ => hcost_nn i)
    (fun i ω => ω i = true) (fun i => {i}) hBdep
  refine ⟨ω₁, ?_, ?_⟩
  · intro φ φJ hhigh hnorep
    have hnotA := havoid ⟨φ, hhigh, hnorep⟩
    simp only [A₁, not_forall] at hnotA
    rcases hnotA with ⟨i, hiS, hne_false⟩
    have htrue : ω₁ i = true := by cases h : ω₁ i <;> simp_all
    exact ⟨i, htrue, (Finset.mem_filter.mp hiS).2⟩
  · refine hcost_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpi : prob P₁ (fun ω => ω i = true) = pK :=
      prob_bernoulli_single (fun _ => pK) (fun _ => hpK0) (fun _ => hpK1) i
    rw [hpi]
    have hexp_fac :
        ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint ({i} : Finset (Fin ℬ.length)) (S₁ ψ)),
          (1 - xval)⁻¹ ≤ 2 := by
      have hvar : ∀ j ∈ ({i} : Finset (Fin ℬ.length)),
          ∑ ψ ∈ Finset.univ.filter (fun ψ : κ => j ∈ S₁ ψ), xval ≤ 1 / 4 := by
        intro j _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcr : ((Finset.univ.filter (fun ψ : κ => j ∈ S₁ ψ)).card : ℝ) ≤
            ((a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) : ℕ) : ℝ) := by exact_mod_cast hper_blk j
        exact (mul_le_mul_of_nonneg_right hcr (Real.exp_pos _).le).trans hlll_num.2.1
      have hfac := cond_lll_exp_factor S₁ (fun _ => xval) (fun φ => (hx0 φ).le) {i}
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hvar
      have hcard1 : (({i} : Finset (Fin ℬ.length)).card : ℝ) = 1 := by simp
      rw [hcard1] at hfac
      have hexp2 : Real.exp (2 * (1 / 4 : ℝ) * 1) ≤ 2 := by
        have h1 : 2 * (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
        rw [h1]
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact hfac.trans hexp2
    have hnn : 0 ≤ cost i * pK := mul_nonneg (hcost_nn i) hpK0
    calc cost i * pK *
          ∏ ψ ∈ Finset.univ.filter (fun ψ : κ => ¬Disjoint ({i} : Finset (Fin ℬ.length)) (S₁ ψ)),
            (1 - xval)⁻¹
        ≤ cost i * pK * 2 := mul_le_mul_of_nonneg_left hexp_fac hnn
      _ = 2 * pK * cost i := by ring

/- ### Section 5: Connected Seed Sampling, Tolerant Lists, and Rooted Seed Counts -/

/-- Universal additive two-sided Chernoff bound for a subset `M` of size `≤ dv` under
i.i.d. `Bernoulli(p)` trials: deviates from `p * |M|` by at least `(ε/2) * p * dv` with
probability at most `2 * exp(-ε² * p * dv / 12)`. -/
private lemma prob_bernoulli_additive_dev_le {k dv : ℕ} (M : Finset (Fin k))
    (hM : M.card ≤ dv) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let P := bernoulliDist (fun _ : Fin k => p) (fun _ => hp0.le) (fun _ => hp1)
    prob P (fun ω =>
      ((M.filter (fun u => ω u = true)).card : ℝ) ≤ p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ) ∨
      p * (M.card : ℝ) + (ε / 2) * p * (dv : ℝ) ≤ ((M.filter (fun u => ω u = true)).card : ℝ)) ≤
      2 * Real.exp (-(ε ^ 2 * p * (dv : ℝ) / 12)) := by
  intro P
  let X : Fin k → (Fin k → Bool) → ℝ := fun u ω => if ω u = true then 1 else 0
  have hX0 : ∀ u ∈ M, ∀ ω, 0 ≤ X u ω := fun _ _ _ => by dsimp only [X]; split_ifs <;> norm_num
  have hX1 : ∀ u ∈ M, ∀ ω, X u ω ≤ 1 := fun _ _ _ => by dsimp only [X]; split_ifs <;> norm_num
  have hdep : ∀ u ∈ M, DependsOn {u} (X u) := fun u _ ω₁ ω₂ h => by
    dsimp only [X]; rw [h u (Finset.mem_singleton_self u)]
  have hdisj : (M : Set (Fin k)).PairwiseDisjoint (fun u => ({u} : Finset (Fin k))) := by
    intro u _ v _ huv; dsimp only [Function.onFun]; exact Finset.disjoint_singleton.mpr huv
  have hsumX : ∀ ω, ∑ u ∈ M, X u ω = ((M.filter (fun u => ω u = true)).card : ℝ) := by
    intro ω
    simp only [X, Finset.sum_boole]
  have hexpX : ∑ u ∈ M, expect P (X u) = p * (M.card : ℝ) := by
    have h1 : ∀ u ∈ M, expect P (X u) = p := fun u _ => by
      have hi : expect P (X u) = prob P (fun ω => ω u = true) :=
        expect_indicator_eq_prob P (fun ω => ω u = true)
      rw [hi]
      exact prob_bernoulli_single (fun _ => p) (fun _ => hp0.le) (fun _ => hp1) u
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hMr : (M.card : ℝ) ≤ (dv : ℝ) := by exact_mod_cast hM
  -- Lower tail
  have hlow : prob P (fun ω =>
      ((M.filter (fun u => ω u = true)).card : ℝ) ≤
        p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ)) ≤
      Real.exp (-(ε ^ 2 * p * (dv : ℝ) / 12)) := by
    by_cases hlt : (M.card : ℝ) < (ε / 2) * (dv : ℝ)
    · have hzero : prob P (fun ω =>
          ((M.filter (fun u => ω u = true)).card : ℝ) ≤
            p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ)) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hneg : p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ) < 0 := by nlinarith
        have hnn : (0 : ℝ) ≤ ((M.filter (fun u => ω u = true)).card : ℝ) := Nat.cast_nonneg _
        rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le hneg hnn))]
      rw [hzero]; exact (Real.exp_pos _).le
    · push Not at hlt
      by_cases hdv0 : dv = 0
      · subst hdv0
        have hM0 : M.card = 0 := by omega
        simp only [hM0, Nat.cast_zero, mul_zero, sub_self, zero_div, neg_zero, Real.exp_zero]
        exact prob_le_one P _
      · have hMpos : (0 : ℝ) < (M.card : ℝ) := lt_of_lt_of_le (by positivity) hlt
        let δ : ℝ := (ε / 2) * (dv : ℝ) / (M.card : ℝ)
        have hδ0 : 0 ≤ δ := by positivity
        have hδ1 : δ ≤ 1 := (div_le_one hMpos).mpr hlt
        have hch := chernoff_lower_tail P M (fun u => {u}) X hX0 hX1 hdep hdisj hδ0 hδ1
        have hcongr : prob P (fun ω =>
            ((M.filter (fun u => ω u = true)).card : ℝ) ≤
              p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ)) =
            prob P (fun ω => ∑ u ∈ M, X u ω ≤ (1 - δ) * ∑ u ∈ M, expect P (X u)) := by
          refine prob_congr P fun ω => ?_
          rw [hsumX ω, hexpX]
          have heq : (1 - δ) * (p * (M.card : ℝ)) = p * (M.card : ℝ) - (ε / 2) * p * (dv : ℝ) := by
            dsimp only [δ]; field_simp [hMpos.ne']
          rw [heq]
        rw [hcongr]
        refine hch.trans (Real.exp_le_exp.mpr ?_)
        rw [hexpX]
        have hcalc : δ ^ 2 * (p * (M.card : ℝ)) / 2 =
            (ε ^ 2 * p * (dv : ℝ) / 8) * ((dv : ℝ) / (M.card : ℝ)) := by
          dsimp only [δ]; field_simp [hMpos.ne']; ring
        rw [hcalc]
        have hrat : (1 : ℝ) ≤ (dv : ℝ) / (M.card : ℝ) := (one_le_div hMpos).mpr hMr
        have hnn : 0 ≤ ε ^ 2 * p * (dv : ℝ) := by positivity
        nlinarith
  -- Upper tail
  have hup : prob P (fun ω =>
      p * (M.card : ℝ) + (ε / 2) * p * (dv : ℝ) ≤
        ((M.filter (fun u => ω u = true)).card : ℝ)) ≤
      Real.exp (-(ε ^ 2 * p * (dv : ℝ) / 12)) := by
    by_cases hM0 : M.card = 0
    · by_cases hdv0 : dv = 0
      · subst hdv0
        simp only [hM0, Nat.cast_zero, mul_zero, add_zero, zero_div, neg_zero, Real.exp_zero]
        exact prob_le_one P _
      · have hzero : prob P (fun ω =>
            p * (M.card : ℝ) + (ε / 2) * p * (dv : ℝ) ≤
              ((M.filter (fun u => ω u = true)).card : ℝ)) = 0 := by
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          have hf0 : (M.filter (fun u => ω u = true)).card = 0 := by
            have := Finset.card_filter_le M (fun u => ω u = true); omega
          have hpos : (0 : ℝ) < (ε / 2) * p * (dv : ℝ) := by positivity
          rw [ite_eq_right (by simp [hM0, hf0]; linarith)]
        rw [hzero]; exact (Real.exp_pos _).le
    · have hMpos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hdvpos : (0 : ℝ) < (dv : ℝ) := lt_of_lt_of_le hMpos hMr
      let δ : ℝ := (ε / 2) * (dv : ℝ) / (M.card : ℝ)
      have hδ0 : 0 ≤ δ := by positivity
      have hch := chernoff_upper_tail P M (fun u => {u}) X hX0 hX1 hdep hdisj hδ0
      have hcongr : prob P (fun ω =>
          p * (M.card : ℝ) + (ε / 2) * p * (dv : ℝ) ≤
            ((M.filter (fun u => ω u = true)).card : ℝ)) =
          prob P (fun ω => (1 + δ) * ∑ u ∈ M, expect P (X u) ≤ ∑ u ∈ M, X u ω) := by
        refine prob_congr P fun ω => ?_
        rw [hsumX ω, hexpX]
        have heq : (1 + δ) * (p * (M.card : ℝ)) = p * (M.card : ℝ) + (ε / 2) * p * (dv : ℝ) := by
          dsimp only [δ]; field_simp [hMpos.ne']
        rw [heq]
      rw [hcongr]
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      rw [hexpX]
      have hden_pos : 0 < 2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ) := by positivity
      have hden_le : 2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ) ≤ 3 * (dv : ℝ) := by nlinarith
      have hcalc : δ ^ 2 * (p * (M.card : ℝ)) / (2 + δ) =
          (ε ^ 2 * p * (dv : ℝ) ^ 2 / 4) / (2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ)) := by
        dsimp only [δ]
        have h2δ : (2 : ℝ) + (ε / 2) * (dv : ℝ) / (M.card : ℝ) =
            (2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ)) / (M.card : ℝ) := by
          field_simp [hMpos.ne']
        rw [h2δ]
        field_simp [hMpos.ne', hden_pos.ne']
        ring
      rw [hcalc]
      have hge : ε ^ 2 * p * (dv : ℝ) / 12 ≤
          (ε ^ 2 * p * (dv : ℝ) ^ 2 / 4) / (2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ)) := by
        have h1 : (ε ^ 2 * p * (dv : ℝ) ^ 2 / 4) / (3 * (dv : ℝ)) ≤
            (ε ^ 2 * p * (dv : ℝ) ^ 2 / 4) / (2 * (M.card : ℝ) + (ε / 2) * (dv : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        have h2 : (ε ^ 2 * p * (dv : ℝ) ^ 2 / 4) / (3 * (dv : ℝ)) =
            ε ^ 2 * p * (dv : ℝ) / 12 := by
          field_simp [hdvpos.ne']; ring
        linarith
      linarith
  exact (prob_or_le P _ _).trans (by linarith)

/-- Helper: adding a vertex adjacent to an existing vertex of a connected set preserves
connectedness of the induced subgraph. -/
private lemma inducedFin_connected_insert {k : ℕ} (F : SimpleGraph (Fin k))
    {S : Finset (Fin k)} (hconn : (inducedFin F S).Connected)
    {u v : Fin k} (hu : u ∈ S) (hadj : F.Adj u v) :
    (inducedFin F (insert v S)).Connected := by
  let S' := insert v S
  have hmemS' : ∀ x ∈ S', ∃ i : Fin S'.card, S'.orderEmbOfFin rfl i = x := fun x hx => by
    have : x ∈ Set.range (S'.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hne : Nonempty (Fin S'.card) := by
    rcases hmemS' u (Finset.mem_insert_of_mem hu) with ⟨i, _⟩; exact ⟨i⟩
  -- Every vertex in S' reaches the index of u in inducedFin F S'
  rcases hmemS' u (Finset.mem_insert_of_mem hu) with ⟨iu, hiu⟩
  have hreach_u : ∀ i : Fin S'.card, (inducedFin F S').Reachable i iu := by
    intro i
    have hxv : S'.orderEmbOfFin rfl i = v ∨ S'.orderEmbOfFin rfl i ∈ S :=
      Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S' rfl i)
    rcases hxv with hxv | hxS
    · have hadj' : (inducedFin F S').Adj i iu := by
        rw [inducedFin_adj, hxv, hiu]; exact hadj.symm
      exact SimpleGraph.Adj.reachable hadj'
    · have hmemS : ∀ z ∈ S, ∃ j : Fin S.card, S.orderEmbOfFin rfl j = z := fun z hz => by
        have : z ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hz
        exact this
      rcases hmemS (S'.orderEmbOfFin rfl i) hxS with ⟨jx, hjx⟩
      rcases hmemS u hu with ⟨ju, hju⟩
      rcases hconn jx ju with ⟨p⟩
      have hwalk : ∀ {a b : Fin S.card} (w : (inducedFin F S).Walk a b) (ia ib : Fin S'.card),
          S'.orderEmbOfFin rfl ia = S.orderEmbOfFin rfl a →
          S'.orderEmbOfFin rfl ib = S.orderEmbOfFin rfl b →
          (inducedFin F S').Reachable ia ib := by
        intro a b w
        induction w with
        | nil =>
          intro ia ib ha hb
          have : ia = ib := (S'.orderEmbOfFin rfl).injective (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab rest ih =>
          intro ia ic ha hc
          have hbS : S.orderEmbOfFin rfl b ∈ S := Finset.orderEmbOfFin_mem S rfl b
          rcases hmemS' (S.orderEmbOfFin rfl b) (Finset.mem_insert_of_mem hbS) with ⟨ib, hib⟩
          have hadj' : (inducedFin F S').Adj ia ib := by
            rw [inducedFin_adj, ha, hib]; exact hab
          exact (SimpleGraph.Adj.reachable hadj').trans (ih ib ic hib hc)
      exact hwalk p i iu hjx.symm (hiu.trans hju.symm)
  exact ⟨fun i j => (hreach_u i).trans (hreach_u j).symm⟩

/-- Connected seed completion via a maximal 3-packing: any subset `Flag` of a connected graph `F`
with minimum degree `d` lies in a nonempty connected vertex set `S_seed` of size at most
`3 * (k / (d + 1)) + 2 * |Flag|`. -/
private lemma exists_connected_superset {k d : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hconn : F.Connected) (hd : ∀ v : Fin k, d ≤ F.degree v) (Flag : Finset (Fin k)) :
    ∃ S_seed : Finset (Fin k), S_seed.Nonempty ∧ (inducedFin F S_seed).Connected ∧
      Flag ⊆ S_seed ∧ S_seed.card ≤ 3 * (k / (d + 1)) + 2 * Flag.card := by
  classical
  -- Ball of radius 2 around S in F
  let B1 : Finset (Fin k) → Finset (Fin k) := fun S => S ∪ S.biUnion (fun x => F.neighborFinset x)
  let B2 : Finset (Fin k) → Finset (Fin k) := fun S => B1 (B1 S)
  let closedN : Fin k → Finset (Fin k) := fun x => insert x (F.neighborFinset x)
  have hclosedN_card : ∀ x : Fin k, d + 1 ≤ (closedN x).card := by
    intro x
    have hxnot : x ∉ F.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset]
    rw [Finset.card_insert_of_notMem hxnot, SimpleGraph.card_neighborFinset_eq_degree]
    have := hd x; omega
  -- Grow (S, P) with P ⊆ S, pairwise disjoint closedN on P, S connected, S.card + 2 ≤ 3 * P.card
  -- until B2 S = Finset.univ.
  have hstep : ∀ (m : ℕ) (S P : Finset (Fin k)),
      k - S.card ≤ m →
      S.Nonempty → (inducedFin F S).Connected → P ⊆ S →
      (P : Set (Fin k)).PairwiseDisjoint closedN →
      S.card + 2 ≤ 3 * P.card →
      ∃ S' P' : Finset (Fin k),
        S'.Nonempty ∧ (inducedFin F S').Connected ∧ P' ⊆ S' ∧
        (P' : Set (Fin k)).PairwiseDisjoint closedN ∧
        S'.card + 2 ≤ 3 * P'.card ∧ B2 S' = Finset.univ := by
    intro m
    induction m with
    | zero =>
      intro S P hm hSne hSconn hPS hdisj hsz
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this ⊢; omega)
      refine ⟨S, P, hSne, hSconn, hPS, hdisj, hsz, ?_⟩
      ext x; simp [B2, B1, hSuniv]
    | succ m ih =>
      intro S P hm hSne hSconn hPS hdisj hsz
      by_cases hfull : B2 S = Finset.univ
      · exact ⟨S, P, hSne, hSconn, hPS, hdisj, hsz, hfull⟩
      · -- There is a vertex outside B2 S; pick one adjacent to B2 S (since F is connected)
        have hex_out : (Finset.univ \ B2 S).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
          exact hfull (Finset.eq_univ_iff_forall.mpr fun x => hne (Finset.mem_univ x))
        rcases hex_out with ⟨z_out, hz_out⟩
        rcases hSne with ⟨s₀, hs₀⟩
        rcases hconn s₀ z_out with ⟨walk⟩
        -- Extract the first edge of `walk` crossing from B2 S to outside B2 S
        have hcross : ∀ {a b : Fin k} (w : F.Walk a b), a ∈ B2 S → b ∉ B2 S →
            ∃ x ∈ B2 S, ∃ y ∉ B2 S, F.Adj x y := by
          intro a b w
          induction w with
          | nil => intro ha hb; exact False.elim (hb ha)
          | @cons a b c hab rest ihw =>
            intro ha hc
            by_cases hb : b ∈ B2 S
            · exact ihw hb hc
            · exact ⟨a, ha, b, hb, hab⟩
        have hs₀B2 : s₀ ∈ B2 S :=
          Finset.mem_union_left _ (Finset.mem_union_left _ hs₀)
        rcases hcross walk hs₀B2 (Finset.mem_sdiff.mp hz_out).2 with ⟨x₂, hx₂B2, y, hyNotB2, hx₂y⟩
        -- Since y ∉ B2 S and F.Adj x₂ y, x₂ ∉ B1 S (otherwise y ∈ B1 (B1 S) = B2 S)
        have hx₂NotB1 : x₂ ∉ B1 S := fun hx₂B1 =>
          hyNotB2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x₂, hx₂B1, (SimpleGraph.mem_neighborFinset F x₂ y).mpr hx₂y⟩))
        -- So x₂ ∈ B2 S \ B1 S implies ∃ x₁ ∈ B1 S, F.Adj x₁ x₂
        have hx₂_bi : x₂ ∈ (B1 S).biUnion (fun x => F.neighborFinset x) :=
          (Finset.mem_union.mp hx₂B2).resolve_left hx₂NotB1
        rcases Finset.mem_biUnion.mp hx₂_bi with ⟨x₁, hx₁B1, hx₁x₂'⟩
        have hx₁x₂ : F.Adj x₁ x₂ := (SimpleGraph.mem_neighborFinset F x₁ x₂).mp hx₁x₂'
        -- Also x₁ ∉ S (otherwise x₂ ∈ B1 S)
        have hx₁NotS : x₁ ∉ S := fun hx₁S =>
          hx₂NotB1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x₁, hx₁S, (SimpleGraph.mem_neighborFinset F x₁ x₂).mpr hx₁x₂⟩))
        have hx₁_bi : x₁ ∈ S.biUnion (fun x => F.neighborFinset x) :=
          (Finset.mem_union.mp hx₁B1).resolve_left hx₁NotS
        rcases Finset.mem_biUnion.mp hx₁_bi with ⟨s₁, hs₁S, hs₁x₁'⟩
        have hs₁x₁ : F.Adj s₁ x₁ := (SimpleGraph.mem_neighborFinset F s₁ x₁).mp hs₁x₁'
        -- Form S1 = insert y (insert x₂ (insert x₁ S)), P1 = insert y P
        let S₁ := insert x₁ S
        let S₂ := insert x₂ S₁
        let S₃ := insert y S₂
        have hconn₁ : (inducedFin F S₁).Connected :=
          inducedFin_connected_insert F hSconn hs₁S hs₁x₁
        have hconn₂ : (inducedFin F S₂).Connected :=
          inducedFin_connected_insert F hconn₁ (Finset.mem_insert_self x₁ S) hx₁x₂
        have hconn₃ : (inducedFin F S₃).Connected :=
          inducedFin_connected_insert F hconn₂ (Finset.mem_insert_self x₂ S₁) hx₂y
        have hyNotS : y ∉ S := fun hyS =>
          hyNotB2 (Finset.mem_union_left _ (Finset.mem_union_left _ hyS))
        have hyNotP : y ∉ P := fun hyP => hyNotS (hPS hyP)
        -- closedN y is disjoint from closedN p for all p ∈ P ⊆ S
        have hdisj_y : ∀ p ∈ P, Disjoint (closedN y) (closedN p) := by
          intro p hpP
          have hpS : p ∈ S := hPS hpP
          rw [Finset.disjoint_left]
          intro z hzy hzp
          rcases Finset.mem_insert.mp hzy with rfl | hzyN
          · rcases Finset.mem_insert.mp hzp with rfl | hzpN
            · exact hyNotS hpS
            · have hpz : F.Adj p z := (SimpleGraph.mem_neighborFinset F p z).mp hzpN
              exact hyNotB2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p, hpS, (SimpleGraph.mem_neighborFinset F p z).mpr hpz⟩)))
          · have hyz : F.Adj y z := (SimpleGraph.mem_neighborFinset F y z).mp hzyN
            rcases Finset.mem_insert.mp hzp with rfl | hzpN
            · exact hyNotB2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨z, hpS,
                  (SimpleGraph.mem_neighborFinset F z y).mpr hyz.symm⟩)))
            · have hpz : F.Adj p z := (SimpleGraph.mem_neighborFinset F p z).mp hzpN
              have hzB1 : z ∈ B1 S := Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p, hpS, (SimpleGraph.mem_neighborFinset F p z).mpr hpz⟩)
              exact hyNotB2 (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨z, hzB1,
                  (SimpleGraph.mem_neighborFinset F z y).mpr hyz.symm⟩))
        have hdisj₃ : ((insert y P : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint closedN := by
          intro a ha b hb hab
          dsimp only [Function.onFun]
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haP
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbP
            · exact False.elim (hab rfl)
            · exact hdisj_y b hbP
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbP
            · exact (hdisj_y a haP).symm
            · exact hdisj (Finset.mem_coe.mpr haP) (Finset.mem_coe.mpr hbP) hab
        have hcard_grow : S.card < S₃.card := by
          have hsub : S ⊂ S₃ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem hz)), fun heq => hyNotS (heq ▸ Finset.mem_insert_self y S₂)⟩
          exact Finset.card_lt_card hsub
        have hcard_le3 : S₃.card ≤ S.card + 3 := by
          have h1 := Finset.card_insert_le y S₂
          have h2 := Finset.card_insert_le x₂ S₁
          have h3 := Finset.card_insert_le x₁ S
          dsimp only [S₃, S₂, S₁] at h1 h2 h3 ⊢
          omega
        have hPcard : (insert y P).card = P.card + 1 := Finset.card_insert_of_notMem hyNotP
        refine ih S₃ (insert y P) (by omega) ⟨y, Finset.mem_insert_self y S₂⟩ hconn₃ ?_ hdisj₃
          (by omega)
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact Finset.mem_insert_self z S₂
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hPS hzP)))
  -- Initialize with any vertex v₀ : Fin k
  rcases hconn.nonempty with ⟨v₀⟩
  have hconn0 : (inducedFin F {v₀}).Connected := by
    have hcard1 : ({v₀} : Finset (Fin k)).card = 1 := Finset.card_singleton v₀
    have hne : Nonempty (Fin ({v₀} : Finset (Fin k)).card) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun i j => by
      have : i = j := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _⟩
  have hdisj0 : (({v₀} : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint closedN := by
    intro a ha b hb hab
    have h1 := Finset.mem_singleton.mp (Finset.mem_coe.mp ha)
    have h2 := Finset.mem_singleton.mp (Finset.mem_coe.mp hb)
    exact False.elim (hab (h1.trans h2.symm))
  rcases hstep k {v₀} {v₀} (Nat.sub_le k _) (Finset.singleton_nonempty v₀) hconn0
    (Finset.Subset.refl _) hdisj0 (by simp) with
    ⟨S_base, P_pack, hSne, hSconn, _, hdisjP, hSsz, hB2full⟩
  have hP_le : P_pack.card ≤ k / (d + 1) := by
    have hmul : P_pack.card * (d + 1) ≤ k := by
      calc P_pack.card * (d + 1)
          = ∑ _x ∈ P_pack, (d + 1) := by simp
        _ ≤ ∑ x ∈ P_pack, (closedN x).card := Finset.sum_le_sum fun x _ => hclosedN_card x
        _ = (P_pack.biUnion closedN).card := (Finset.card_biUnion hdisjP).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Finset.card_fin k
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr hmul
  have hSbase_le : S_base.card ≤ 3 * (k / (d + 1)) := by omega
  -- Now inductively attach each u ∈ Flag via a path of length ≤ 2 from S_base
  suffices ∀ (T : Finset (Fin k)), ∃ S_seed : Finset (Fin k),
      S_base ⊆ S_seed ∧ S_seed.Nonempty ∧ (inducedFin F S_seed).Connected ∧
      T ⊆ S_seed ∧ S_seed.card ≤ S_base.card + 2 * T.card by
    rcases this Flag with ⟨S_seed, _, hne', hconn', hFsub, hcard'⟩
    exact ⟨S_seed, hne', hconn', hFsub, by omega⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨S_base, Finset.Subset.refl _, hSne, hSconn, Finset.empty_subset _, by simp⟩
  | @insert u T' huT ih =>
    rcases ih with ⟨S_cur, hbase_sub, hne_cur, hconn_cur, hTsub, hcard_cur⟩
    have huB2 : u ∈ B2 S_base := hB2full ▸ Finset.mem_univ u
    by_cases huS : u ∈ S_cur
    · refine ⟨S_cur, hbase_sub, hne_cur, hconn_cur, Finset.insert_subset huS hTsub, ?_⟩
      rw [Finset.card_insert_of_notMem huT]; omega
    · rcases Finset.mem_union.mp huB2 with huB1 | hu_bi2
      · rcases Finset.mem_union.mp huB1 with hu_base | hu_bi1
        · exact False.elim (huS (hbase_sub hu_base))
        · rcases Finset.mem_biUnion.mp hu_bi1 with ⟨s, hsBase, hsu'⟩
          have hsu : F.Adj s u := (SimpleGraph.mem_neighborFinset F s u).mp hsu'
          refine ⟨insert u S_cur, hbase_sub.trans (Finset.subset_insert u S_cur),
            ⟨u, Finset.mem_insert_self u S_cur⟩,
            inducedFin_connected_insert F hconn_cur (hbase_sub hsBase) hsu,
            Finset.insert_subset_insert u hTsub, ?_⟩
          rw [Finset.card_insert_of_notMem huT]
          have := Finset.card_insert_le u S_cur; omega
      · rcases Finset.mem_biUnion.mp hu_bi2 with ⟨m, hmB1, hmu'⟩
        have hmu : F.Adj m u := (SimpleGraph.mem_neighborFinset F m u).mp hmu'
        rcases Finset.mem_union.mp hmB1 with hm_base | hm_bi1
        · refine ⟨insert u S_cur, hbase_sub.trans (Finset.subset_insert u S_cur),
            ⟨u, Finset.mem_insert_self u S_cur⟩,
            inducedFin_connected_insert F hconn_cur (hbase_sub hm_base) hmu,
            Finset.insert_subset_insert u hTsub, ?_⟩
          rw [Finset.card_insert_of_notMem huT]
          have := Finset.card_insert_le u S_cur; omega
        · rcases Finset.mem_biUnion.mp hm_bi1 with ⟨s, hsBase, hsm'⟩
          have hsm : F.Adj s m := (SimpleGraph.mem_neighborFinset F s m).mp hsm'
          let S_mid := insert m S_cur
          have hconn_mid : (inducedFin F S_mid).Connected :=
            inducedFin_connected_insert F hconn_cur (hbase_sub hsBase) hsm
          have hconn_new : (inducedFin F (insert u S_mid)).Connected :=
            inducedFin_connected_insert F hconn_mid (Finset.mem_insert_self m S_cur) hmu
          refine ⟨insert u S_mid,
            hbase_sub.trans ((Finset.subset_insert m S_cur).trans (Finset.subset_insert u S_mid)),
            ⟨u, Finset.mem_insert_self u S_mid⟩, hconn_new,
            Finset.insert_subset (Finset.mem_insert_self u S_mid)
              (hTsub.trans ((Finset.subset_insert m S_cur).trans (Finset.subset_insert u S_mid))),
            ?_⟩
          rw [Finset.card_insert_of_notMem huT]
          have h1 := Finset.card_insert_le u S_mid
          have h2 := Finset.card_insert_le m S_cur
          dsimp only [S_mid] at h1 ⊢
          omega

/-- A connected seed configuration `(S, Flag, emb)` of size `≤ m_seed` inside `J₁`. -/
private structure SeedConfig {k N : ℕ} (F : SimpleGraph (Fin k))
    (J₁ : SimpleGraph (Fin N)) (m_seed : ℕ) where
  S : Finset (Fin k)
  hSne : S.Nonempty
  hSconn : (inducedFin F S).Connected
  hScard : S.card ≤ m_seed
  Flag : Finset (Fin k)
  hFlag : Flag ⊆ S
  emb : (inducedFin F S).Copy J₁

/-- Image of a seed vertex `u ∈ σ.S` under `σ.emb`. -/
private noncomputable def SeedConfig.img {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed) (u : Fin k) (hu : u ∈ σ.S) : Fin N :=
  have hex : ∃ i : Fin σ.S.card, σ.S.orderEmbOfFin rfl i = u := by
    have : u ∈ Set.range (σ.S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  σ.emb hex.choose

private lemma SeedConfig.img_orderEmb {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed) (i : Fin σ.S.card) :
    σ.img (σ.S.orderEmbOfFin rfl i) (Finset.orderEmbOfFin_mem σ.S rfl i) = σ.emb i := by
  dsimp only [SeedConfig.img]
  generalize_proofs _ hex
  congr 1
  exact (σ.S.orderEmbOfFin rfl).injective hex.choose_spec

private lemma SeedConfig.img_eq_of_eq {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed) {u₁ u₂ : Fin k}
    (h : u₁ = u₂) (h₁ : u₁ ∈ σ.S) (h₂ : u₂ ∈ σ.S) : σ.img u₁ h₁ = σ.img u₂ h₂ := by
  subst h; rfl

/-- Agreement between a full copy `φ : F.Copy J₁` and a seed configuration `σ`. -/
private def SeedConfig.Agrees {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed) (φ : F.Copy J₁) : Prop :=
  ∀ i : Fin σ.S.card, φ (σ.S.orderEmbOfFin rfl i) = σ.emb i

private lemma SeedConfig.img_eq_of_agrees {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    {J₁ : SimpleGraph (Fin N)} {σ : SeedConfig F J₁ m_seed} {φ : F.Copy J₁}
    (h : σ.Agrees φ) {u : Fin k} (hu : u ∈ σ.S) :
    σ.img u hu = φ u := by
  have hex : ∃ i : Fin σ.S.card, σ.S.orderEmbOfFin rfl i = u := by
    have : u ∈ Set.range (σ.S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  rcases hex with ⟨i, rfl⟩
  rw [σ.img_orderEmb i, h i]

open Classical in
/-- Tolerant candidate list `L_raw(σ, v)` determined purely by the seed configuration `σ`.
For `v ∈ σ.S`, this is `{σ.img v}`; for `v ∉ σ.S`, it consists of host vertices `J₀`-adjacent
to at least `(1 - 4ε)` of `σ.Flag ∩ N_F(v)` (requiring `σ.Flag ∩ N_F(v)` nonempty). -/
private noncomputable def SeedConfig.rawList {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    [DecidableRel F.Adj] {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed)
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] (ε : ℝ) (v : Fin k) : Finset (Fin N) :=
  if hv : v ∈ σ.S then {σ.img v hv}
  else
    let Fv := σ.Flag ∩ F.neighborFinset v
    if Fv.Nonempty then
      Finset.univ.filter (fun w : Fin N =>
        (1 - 4 * ε) * (Fv.card : ℝ) ≤
          ((Fv.filter (fun u =>
            ∃ hu : u ∈ σ.S, J₀.Adj w (σ.img u hu))).card : ℝ))
    else ∅

open Classical in
/-- If `y ∈ σ.rawList J₀ ε v` (with `ε < 1/4`), then `σ` maps some vertex of `σ.S` into
`insert y (J₀.neighborFinset y)`. -/
private lemma SeedConfig.mem_rawList_pins_nbr {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    [DecidableRel F.Adj] {J₁ : SimpleGraph (Fin N)} (σ : SeedConfig F J₁ m_seed)
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] {ε : ℝ} (hε : ε < 1 / 4)
    {v : Fin k} {y : Fin N} (hy : y ∈ σ.rawList J₀ ε v) :
    ∃ i : Fin σ.S.card, σ.emb i ∈ insert y (J₀.neighborFinset y) := by
  unfold SeedConfig.rawList at hy
  by_cases hv : v ∈ σ.S
  · rw [dite_eq_left hv, Finset.mem_singleton] at hy
    have hex : ∃ i : Fin σ.S.card, σ.S.orderEmbOfFin rfl i = v := by
      have : v ∈ Set.range (σ.S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hv
      exact this
    rcases hex with ⟨i, hi⟩
    have himg : σ.img v hv = σ.emb i := by
      subst hi; exact σ.img_orderEmb i
    refine ⟨i, ?_⟩
    rw [← himg, ← hy]
    exact Finset.mem_insert_self y (J₀.neighborFinset y)
  · rw [dite_eq_right hv] at hy
    dsimp only at hy
    by_cases hFv : (σ.Flag ∩ F.neighborFinset v).Nonempty
    · rw [ite_eq_left hFv] at hy
      have hge := (Finset.mem_filter.mp hy).2
      have hpos_r : (0 : ℝ) < ((σ.Flag ∩ F.neighborFinset v).filter
          (fun u => ∃ hu : u ∈ σ.S, J₀.Adj y (σ.img u hu))).card := by
        have hFvpos : (0 : ℝ) < ((σ.Flag ∩ F.neighborFinset v).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hFv)
        have h14 : (0 : ℝ) < 1 - 4 * ε := by linarith
        exact lt_of_lt_of_le (mul_pos h14 hFvpos) hge
      have hpos : 0 < ((σ.Flag ∩ F.neighborFinset v).filter
          (fun u => ∃ hu : u ∈ σ.S, J₀.Adj y (σ.img u hu))).card := by exact_mod_cast hpos_r
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨huS, hadj⟩
      have hex : ∃ i : Fin σ.S.card, σ.S.orderEmbOfFin rfl i = u := by
        have : u ∈ Set.range (σ.S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact huS
        exact this
      rcases hex with ⟨i, hi⟩
      have himg : σ.img u huS = σ.emb i := by
        subst hi; exact σ.img_orderEmb i
      rw [himg] at hadj
      exact ⟨i, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset J₀ y (σ.emb i)).mpr hadj)⟩
    · rw [ite_eq_right hFv] at hy
      exact False.elim (Finset.notMem_empty y hy)

open Classical in
/-- `SeedConfig F J₁ m_seed` is finite. -/
private noncomputable instance instFintypeSeedConfig {k N m_seed : ℕ}
    (F : SimpleGraph (Fin k)) (J₁ : SimpleGraph (Fin N)) :
    Fintype (SeedConfig F J₁ m_seed) := by
  let enc : SeedConfig F J₁ m_seed →
      Finset (Fin k) × Finset (Fin k) × (Fin k → Option (Fin N)) := fun σ =>
    (σ.S, σ.Flag, fun u => if hu : u ∈ σ.S then some (σ.img u hu) else none)
  have hinj : Function.Injective enc := by
    intro σ₁ σ₂ heq
    have hS : σ₁.S = σ₂.S := congrArg Prod.fst heq
    have hFlag : σ₁.Flag = σ₂.Flag := congrArg (fun x => x.2.1) heq
    have hmap := congrArg (fun x => x.2.2) heq
    cases σ₁ with
    | mk S₁ hSne₁ hSconn₁ hScard₁ Flag₁ hFlag₁ emb₁ =>
      cases σ₂ with
      | mk S₂ hSne₂ hSconn₂ hScard₂ Flag₂ hFlag₂ emb₂ =>
        dsimp only at hS hFlag hmap
        subst hS; subst hFlag
        congr 1
        apply SimpleGraph.Copy.ext
        intro i
        have hi := congrFun hmap (S₁.orderEmbOfFin rfl i)
        have hmem := Finset.orderEmbOfFin_mem S₁ rfl i
        dsimp only [enc] at hi
        rw [dite_eq_left hmem, dite_eq_left hmem] at hi
        have hval := Option.some.inj hi
        rw [SeedConfig.img_orderEmb, SeedConfig.img_orderEmb] at hval
        exact hval
  exact Fintype.ofInjective enc hinj

open Classical in
/-- Rooted count of seed configurations `σ : SeedConfig F J₁ m_seed` that place some vertex of
`σ.S` at a fixed host vertex `x₀ : Fin N`. -/
private lemma card_seedConfig_at_vertex_le {k N D m_seed : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj]
    (hDpos : 0 < D)
    (hDF : ∀ v : Fin k, F.degree v ≤ D) (hDJ₁ : ∀ w : Fin N, J₁.degree w ≤ D)
    (x₀ : Fin N) :
    (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
      ∃ i : Fin σ.S.card, σ.emb i = x₀)).card ≤
      m_seed * k * (8 * D * D) ^ m_seed := by
  let Rooted := Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
    ∃ i : Fin σ.S.card, σ.emb i = x₀)
  -- Partition by (r ∈ Fin (m_seed + 1) with 1 ≤ r, u₀ : Fin k, S connected of size r with u₀ ∈ S,
  -- Flag ⊆ S), then bound embeddings fixing u₀ ↦ x₀ by D^(r - 1)
  let Rng := (Finset.Icc 1 m_seed) ×ˢ (Finset.univ : Finset (Fin k))
  let ByRU : ℕ × Fin k → Finset (SeedConfig F J₁ m_seed) := fun pr =>
    Rooted.filter (fun σ => σ.S.card = pr.1 ∧
      ∃ hu : pr.2 ∈ σ.S, σ.img pr.2 hu = x₀)
  have hcov1 : Rooted ⊆ Rng.biUnion ByRU := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨i, hi⟩
    have hr1 : 1 ≤ σ.S.card := Finset.card_pos.mpr σ.hSne
    let u₀ := σ.S.orderEmbOfFin rfl i
    have hu₀ : u₀ ∈ σ.S := Finset.orderEmbOfFin_mem σ.S rfl i
    refine Finset.mem_biUnion.mpr ⟨(σ.S.card, u₀),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, σ.hScard⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hσ, rfl, hu₀, (σ.img_orderEmb i).trans hi⟩⟩
  have hByRU_le : ∀ pr ∈ Rng, (ByRU pr).card ≤ (8 * D * D) ^ m_seed := by
    rintro ⟨r, u₀⟩ hpr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_product.mp hpr).1).1
    have hrm : r ≤ m_seed := (Finset.mem_Icc.mp (Finset.mem_product.mp hpr).1).2
    let ConnS := (Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => S.card = r ∧ u₀ ∈ S ∧ (inducedFin F S).Connected)
    have hConnS_le : ConnS.card ≤ (4 * D) ^ (r - 1) :=
      card_connected_finsets_containing_le F D hDF u₀ r hr1
    let ByS : Finset (Fin k) → Finset (SeedConfig F J₁ m_seed) := fun S =>
      (ByRU (r, u₀)).filter (fun σ => σ.S = S)
    have hcovS : ByRU (r, u₀) ⊆ ConnS.biUnion ByS := by
      intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨_, hcard, hu₀, _⟩
      exact Finset.mem_biUnion.mpr ⟨σ.S,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hu₀, σ.hSconn⟩,
        Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
    have hByS_le : ∀ S ∈ ConnS, (ByS S).card ≤ 2 ^ r * D ^ (r - 1) := by
      intro S hS
      rcases (Finset.mem_filter.mp hS).2 with ⟨hScard, hu₀S, hSconn⟩
      have hex_i0 : ∃ i₀ : Fin S.card, S.orderEmbOfFin rfl i₀ = u₀ := by
        have : u₀ ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hu₀S
        exact this
      rcases hex_i0 with ⟨i₀, hi₀⟩
      let Embs := { φ : (inducedFin F S).Copy J₁ // φ i₀ = x₀ }
      have hfinE : Finite Embs :=
        Finite.of_injective (fun e : Embs => (e.1 : Fin S.card → Fin N))
          (fun _ _ h => Subtype.ext (SimpleGraph.Copy.ext (congrFun h)))
      let instE : Fintype Embs := Fintype.ofFinite Embs
      have hEmbs_le : Fintype.card Embs ≤ D ^ (r - 1) := by
        rw [← Nat.card_eq_fintype_card, ← hScard]
        exact card_copy_fixing_vertex_le (inducedFin F S) J₁ hSconn D hDJ₁ i₀ x₀
      let ProdFE := S.powerset ×ˢ (Finset.univ : Finset Embs)
      by_cases hne : (ByS S).Nonempty
      · rcases hne with ⟨σ₀, hσ₀⟩
        have hS₀ : σ₀.S = S := (Finset.mem_filter.mp hσ₀).2
        have himg₀ : ∃ hu : u₀ ∈ σ₀.S, σ₀.img u₀ hu = x₀ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₀).1).2.2
        -- Map σ ∈ ByS S injectively to (σ.Flag, ⟨transport σ.emb, ...⟩) ∈ ProdFE
        have hmk : ∀ (σ : SeedConfig F J₁ m_seed) (hσ : σ ∈ ByS S), ∃ e : Embs,
            ∀ i : Fin S.card,
              e.1 i = σ.img (S.orderEmbOfFin rfl i)
                ((Finset.mem_filter.mp hσ).2.symm ▸ Finset.orderEmbOfFin_mem S rfl i) := by
          intro σ hσ
          have hσS : σ.S = S := (Finset.mem_filter.mp hσ).2
          have hσimg := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.2
          let emb' : (inducedFin F S).Copy J₁ := hσS ▸ σ.emb
          have hemb'_eq : ∀ i : Fin S.card,
              emb' i = σ.img (S.orderEmbOfFin rfl i)
                (hσS.symm ▸ Finset.orderEmbOfFin_mem S rfl i) := by
            intro i
            cases σ with
            | mk S' hSne' hSconn' hScard' Flag' hFlag' emb =>
              dsimp only at hσS emb'
              subst hσS
              exact (SeedConfig.img_orderEmb
                ⟨S', hSne', hSconn', hScard', Flag', hFlag', emb⟩ i).symm
          have hi0_eq : emb' i₀ = x₀ := by
            rw [hemb'_eq i₀]
            rcases hσimg with ⟨hu', hval⟩
            exact (σ.img_eq_of_eq hi₀ _ hu').trans hval
          exact ⟨⟨emb', hi0_eq⟩, fun i => hemb'_eq i⟩
        rcases hmk σ₀ hσ₀ with ⟨e₀, _⟩
        let f : SeedConfig F J₁ m_seed → Finset (Fin k) × Embs := fun σ =>
          if h : σ ∈ ByS S then (σ.Flag, (hmk σ h).choose) else (∅, e₀)
        have hcard_le : (ByS S).card ≤ ProdFE.card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro σ hσ
            have hσ' : σ ∈ ByS S := Finset.mem_coe.mp hσ
            simp only [f, dite_eq_left hσ', Finset.mem_coe]
            have hσS : σ.S = S := (Finset.mem_filter.mp hσ').2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (hσS ▸ σ.hFlag), Finset.mem_univ _⟩
          · intro σ₁ hσ₁ σ₂ hσ₂ heq
            have hσ₁' : σ₁ ∈ ByS S := Finset.mem_coe.mp hσ₁
            have hσ₂' : σ₂ ∈ ByS S := Finset.mem_coe.mp hσ₂
            simp only [f, dite_eq_left hσ₁', dite_eq_left hσ₂'] at heq
            have hFlag_eq : σ₁.Flag = σ₂.Flag := congrArg Prod.fst heq
            have he_eq : (hmk σ₁ hσ₁').choose = (hmk σ₂ hσ₂').choose := congrArg Prod.snd heq
            have hS₁ : σ₁.S = S := (Finset.mem_filter.mp hσ₁').2
            have hS₂ : σ₂.S = S := (Finset.mem_filter.mp hσ₂').2
            have h1spec := (hmk σ₁ hσ₁').choose_spec
            have h2spec := (hmk σ₂ hσ₂').choose_spec
            cases σ₁ with
            | mk S₁ _ _ _ Flag₁ _ emb₁ =>
              cases σ₂ with
              | mk S₂ _ _ _ Flag₂ _ emb₂ =>
                dsimp only at hS₁ hS₂ hFlag_eq
                subst hS₁; subst hS₂; subst hFlag_eq
                congr 1
                apply SimpleGraph.Copy.ext
                intro i
                have hi1 := h1spec i
                have hi2 := h2spec i
                rw [he_eq] at hi1
                rw [SeedConfig.img_orderEmb] at hi1 hi2
                exact hi1.symm.trans hi2
        calc (ByS S).card
            ≤ ProdFE.card := hcard_le
          _ = S.powerset.card * Fintype.card Embs := by rw [Finset.card_product, Finset.card_univ]
          _ = 2 ^ r * Fintype.card Embs := by rw [Finset.card_powerset, hScard]
          _ ≤ 2 ^ r * D ^ (r - 1) := Nat.mul_le_mul_left _ hEmbs_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]; exact Nat.zero_le _
    calc (ByRU (r, u₀)).card
        ≤ (ConnS.biUnion ByS).card := Finset.card_le_card hcovS
      _ ≤ ∑ S ∈ ConnS, (ByS S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ ConnS, (2 ^ r * D ^ (r - 1)) := Finset.sum_le_sum hByS_le
      _ = ConnS.card * (2 ^ r * D ^ (r - 1)) := by simp
      _ ≤ (4 * D) ^ (r - 1) * (2 ^ r * D ^ (r - 1)) := Nat.mul_le_mul_right _ hConnS_le
      _ ≤ (4 * D) ^ m_seed * (2 ^ m_seed * D ^ m_seed) := by
          have hD1 : 1 ≤ D := hDpos
          refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hrm)
              (Nat.pow_le_pow_right hD1 (by omega)))
      _ = (8 * D * D) ^ m_seed := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]; congr 1; ring
  calc Rooted.card
      ≤ (Rng.biUnion ByRU).card := Finset.card_le_card hcov1
    _ ≤ ∑ pr ∈ Rng, (ByRU pr).card := Finset.card_biUnion_le
    _ ≤ ∑ _pr ∈ Rng, (8 * D * D) ^ m_seed := Finset.sum_le_sum hByRU_le
    _ = Rng.card * (8 * D * D) ^ m_seed := by simp
    _ = m_seed * k * (8 * D * D) ^ m_seed := by
        rw [Finset.card_product, Nat.card_Icc, Finset.card_fin]; simp

open Classical in
/-- Rooted count of seed configurations `σ` for which some role `v : Fin k` has `y ∈ σ.rawList`. -/
private lemma card_seedConfig_listing_vertex_le {k N D m_seed : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hDpos : 0 < D)
    (hDF : ∀ v : Fin k, F.degree v ≤ D)
    (hDJ₀ : ∀ w : Fin N, J₀.degree w ≤ D) (hDJ₁ : ∀ w : Fin N, J₁.degree w ≤ D)
    {ε : ℝ} (hε : ε < 1 / 4) (y : Fin N) :
    (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
      ∃ v : Fin k, y ∈ σ.rawList J₀ ε v)).card ≤
      (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed) := by
  let S_y := insert y (J₀.neighborFinset y)
  have hSy_le : S_y.card ≤ D + 1 :=
    (Finset.card_insert_le y _).trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hDJ₀ y; omega)
  have hcov : Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
      ∃ v : Fin k, y ∈ σ.rawList J₀ ε v) ⊆
      S_y.biUnion (fun x₀ => Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
        ∃ i : Fin σ.S.card, σ.emb i = x₀)) := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨v, hv⟩
    rcases σ.mem_rawList_pins_nbr J₀ hε hv with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨σ.emb i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩⟩
  calc (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
          ∃ v : Fin k, y ∈ σ.rawList J₀ ε v)).card
      ≤ (S_y.biUnion (fun x₀ => Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
          ∃ i : Fin σ.S.card, σ.emb i = x₀))).card := Finset.card_le_card hcov
    _ ≤ ∑ x₀ ∈ S_y, (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
          ∃ i : Fin σ.S.card, σ.emb i = x₀)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x₀ ∈ S_y, (m_seed * k * (8 * D * D) ^ m_seed) :=
        Finset.sum_le_sum fun x₀ _ => card_seedConfig_at_vertex_le F J₁ hDpos hDF hDJ₁ x₀
    _ = S_y.card * (m_seed * k * (8 * D * D) ^ m_seed) := by simp
    _ ≤ (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed) := Nat.mul_le_mul_right _ hSy_le

open Classical in
/-- Helper for `exists_good_seedConfig`: samples `Flag ⊆ Fin k` via LLL so that
`|Flag| ≤ ⌊2 p_s k⌋` and every neighborhood `N_F(v)` and filtered neighborhood
`{u ∈ N_F(v) : J₀.Adj w (φ u)}` (for `w ∈ Cand₀ v`) concentrates within `±(ε/2) p_s deg_F(v)`. -/
private lemma exists_good_flag {k N d D Δ : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hd : ∀ v : Fin k, d ≤ F.degree v) (hΔ : ∀ v : Fin k, F.degree v ≤ Δ)
    (J J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hJ₀J : J₀ ≤ J) (hJ₁J : J₁ ≤ J) (hD : ∀ w, J.degree w ≤ D)
    {ε p_s : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p_s) (hp1 : p_s ≤ 1)
    (hlll_seed :
      let x := Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 24))
      x ≤ 1 / 2 ∧
      ((Δ * Δ + 1 : ℕ) : ℝ) * x ≤ 1 / 4 ∧
      (2 * ((D * D + 1 : ℕ) : ℝ)) * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) ≤
        x * Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x))
    (φ : F.Copy J₁) :
    let Cand₀ : Fin k → Finset (Fin N) := fun v =>
      (F.neighborFinset v).biUnion (fun u => J₀.neighborFinset (φ u))
    ∃ Flag : Finset (Fin k),
      Flag.card ≤ Nat.floor (2 * p_s * (k : ℝ)) ∧
      (∀ v : Fin k,
        (1 - ε / 2) * p_s * (F.degree v : ℝ) ≤ ((Flag ∩ F.neighborFinset v).card : ℝ) ∧
        ((Flag ∩ F.neighborFinset v).card : ℝ) ≤ (1 + ε / 2) * p_s * (F.degree v : ℝ)) ∧
      (∀ v : Fin k, ∀ w ∈ Cand₀ v,
        let M := (F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))
        p_s * (M.card : ℝ) - (ε / 2) * p_s * (F.degree v : ℝ) ≤
          (((Flag ∩ F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) ∧
        (((Flag ∩ F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) ≤
          p_s * (M.card : ℝ) + (ε / 2) * p_s * (F.degree v : ℝ)) := by
  intro Cand₀
  let P_s := bernoulliDist (fun _ : Fin k => p_s) (fun _ => hp0.le) (fun _ => hp1)
  have hCand₀_le : ∀ v : Fin k, (Cand₀ v).card ≤ D * D := fun v => by
    have hN2 : Cand₀ v ⊆ (J.neighborFinset (φ v)).biUnion (fun z => J.neighborFinset z) := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨u, huN, hwu⟩
      have hJvu : J.Adj (φ v) (φ u) :=
        hJ₁J (φ.toHom.map_rel ((SimpleGraph.mem_neighborFinset F v u).mp huN))
      have hJuw : J.Adj (φ u) w := hJ₀J ((SimpleGraph.mem_neighborFinset J₀ (φ u) w).mp hwu)
      exact Finset.mem_biUnion.mpr ⟨φ u, (SimpleGraph.mem_neighborFinset J _ _).mpr hJvu,
        (SimpleGraph.mem_neighborFinset J _ _).mpr hJuw⟩
    calc (Cand₀ v).card
        ≤ ((J.neighborFinset (φ v)).biUnion (fun z => J.neighborFinset z)).card :=
          Finset.card_le_card hN2
      _ ≤ ∑ z ∈ J.neighborFinset (φ v), (J.neighborFinset z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ J.neighborFinset (φ v), D :=
          Finset.sum_le_sum fun z _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hD z
      _ = (J.neighborFinset (φ v)).card * D := by simp
      _ = J.degree (φ v) * D := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ D * D := Nat.mul_le_mul_right D (hD (φ v))
  let Dev : Finset (Fin k) → ℕ → (Fin k → Bool) → Prop := fun M dv ω =>
    ((M.filter (fun u => ω u = true)).card : ℝ) ≤ p_s * (M.card : ℝ) - (ε / 2) * p_s * (dv : ℝ) ∨
    p_s * (M.card : ℝ) + (ε / 2) * p_s * (dv : ℝ) ≤ ((M.filter (fun u => ω u = true)).card : ℝ)
  let B_ev : Fin k → (Fin k → Bool) → Prop := fun v ω =>
    Dev (F.neighborFinset v) (F.degree v) ω ∨
    ∃ w ∈ Cand₀ v, Dev ((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))) (F.degree v) ω
  have hBdep : ∀ v : Fin k, DependsOn (F.neighborFinset v) (B_ev v) := by
    intro v ω₁ ω₂ h
    have hdev_eq : ∀ M ⊆ F.neighborFinset v,
        Dev M (F.degree v) ω₁ = Dev M (F.degree v) ω₂ := fun M hM => by
      have hf : M.filter (fun u => ω₁ u = true) = M.filter (fun u => ω₂ u = true) := by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨huM, h1⟩ => ⟨huM, by rwa [← h u (hM huM)]⟩,
          fun ⟨huM, h2⟩ => ⟨huM, by rwa [h u (hM huM)]⟩⟩
      simp only [Dev, hf]
    dsimp only [B_ev]
    rw [hdev_eq (F.neighborFinset v) (Finset.Subset.refl _)]
    congr 1
    exact propext (exists_congr fun w => and_congr_right fun _ =>
      by rw [hdev_eq _ (Finset.filter_subset _ _)])
  let x_s : ℝ := Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 24))
  have hxs0 : 0 < x_s := Real.exp_pos _
  have hxs1 : x_s < 1 := lt_of_le_of_lt hlll_seed.1 (by norm_num)
  have hdep_deg : ∀ v : Fin k,
      (Finset.univ.filter (fun v' : Fin k =>
        v' ≠ v ∧ ¬Disjoint (F.neighborFinset v) (F.neighborFinset v'))).card ≤ Δ * Δ := by
    intro v
    have hsub : Finset.univ.filter (fun v' : Fin k =>
        v' ≠ v ∧ ¬Disjoint (F.neighborFinset v) (F.neighborFinset v')) ⊆
        (F.neighborFinset v).biUnion (fun u => F.neighborFinset u) := by
      intro v' hv'
      have hnd := (Finset.mem_filter.mp hv').2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨u, huv, huv'⟩
      exact Finset.mem_biUnion.mpr ⟨u, huv,
        (SimpleGraph.mem_neighborFinset F u v').mpr
          ((SimpleGraph.mem_neighborFinset F v' u).mp huv').symm⟩
    calc (Finset.univ.filter (fun v' : Fin k =>
            v' ≠ v ∧ ¬Disjoint (F.neighborFinset v) (F.neighborFinset v'))).card
        ≤ ((F.neighborFinset v).biUnion (fun u => F.neighborFinset u)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ F.neighborFinset v, (F.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ F.neighborFinset v, Δ :=
          Finset.sum_le_sum fun u _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ u
      _ = (F.neighborFinset v).card * Δ := by simp
      _ = F.degree v * Δ := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hΔ v)
  have hprob_Bv : ∀ v : Fin k,
      prob P_s (B_ev v) ≤
        (2 * ((D * D + 1 : ℕ) : ℝ)) * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) := by
    intro v
    have hdv_ge : (d : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast hd v
    have hexp_mono : Real.exp (-(ε ^ 2 * p_s * (F.degree v : ℝ) / 12)) ≤
        Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) := by
      refine Real.exp_le_exp.mpr ?_
      have : ε ^ 2 * p_s * (d : ℝ) ≤ ε ^ 2 * p_s * (F.degree v : ℝ) :=
        mul_le_mul_of_nonneg_left hdv_ge (by positivity)
      linarith
    have h1 : prob P_s (Dev (F.neighborFinset v) (F.degree v)) ≤
        2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) := by
      have h1a := prob_bernoulli_additive_dev_le (F.neighborFinset v)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]) hp0 hp1 hε0 hε1
      exact (prob_congr P_s (fun _ => Iff.rfl)).le.trans
        (h1a.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num)))
    let Ew : Fin N → (Fin k → Bool) → Prop :=
      fun w ω => Dev ((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))) (F.degree v) ω
    have h2 : prob P_s (fun ω => ∃ w ∈ Cand₀ v, Ew w ω) ≤
        ((Cand₀ v).card : ℝ) * (2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12))) := by
      have h2u := prob_finset_exists_le P_s (Cand₀ v) Ew
      have h2sum : ∑ w ∈ Cand₀ v, prob P_s (Ew w) ≤
          ((Cand₀ v).card : ℝ) * (2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12))) := by
        calc ∑ w ∈ Cand₀ v, prob P_s (Ew w)
            ≤ ∑ _w ∈ Cand₀ v, (2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12))) := by
              refine Finset.sum_le_sum fun w _ => ?_
              have hcard_le : ((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card ≤
                  F.degree v :=
                (Finset.card_filter_le _ _).trans
                  (by rw [SimpleGraph.card_neighborFinset_eq_degree])
              have ha := prob_bernoulli_additive_dev_le _ hcard_le hp0 hp1 hε0 hε1
              exact (prob_congr P_s (fun _ => Iff.rfl)).le.trans
                (ha.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num)))
          _ = ((Cand₀ v).card : ℝ) * (2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12))) := by simp
      exact (prob_eq_of_iff P_s (fun _ => Iff.rfl)).le.trans (h2u.trans h2sum)
    have hCand_r : ((Cand₀ v).card : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast hCand₀_le v
    have hsum_le : prob P_s (B_ev v) ≤
        (((Cand₀ v).card : ℝ) + 1) * (2 * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12))) := by
      have hor := prob_or_le P_s (Dev (F.neighborFinset v) (F.degree v))
        (fun ω => ∃ w ∈ Cand₀ v, Ew w ω)
      have hle : prob P_s (B_ev v) ≤
          prob P_s (Dev (F.neighborFinset v) (F.degree v)) +
            prob P_s (fun ω => ∃ w ∈ Cand₀ v, Ew w ω) :=
        (prob_eq_of_iff P_s (fun _ => Iff.rfl)).le.trans hor
      linarith
    refine hsum_le.trans ?_
    have hcast : ((D * D + 1 : ℕ) : ℝ) = ((D * D : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hnn : 0 ≤ Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) := (Real.exp_pos _).le
    nlinarith
  have hlll : ∀ v : Fin k, prob P_s (B_ev v) ≤
      x_s * ∏ v' ∈ Finset.univ.filter (fun v' : Fin k =>
        v' ≠ v ∧ ¬Disjoint (F.neighborFinset v) (F.neighborFinset v')), (1 - x_s) := by
    intro v
    let Nv := Finset.univ.filter (fun v' : Fin k =>
      v' ≠ v ∧ ¬Disjoint (F.neighborFinset v) (F.neighborFinset v'))
    have hprod_ge : Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x_s) ≤ ∏ _v' ∈ Nv, (1 - x_s) := by
      have h1 : ∏ _v' ∈ Nv, Real.exp (-2 * x_s) ≤ ∏ _v' ∈ Nv, (1 - x_s) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun _ _ => exp_neg_two_mul_le_one_sub hxs0.le hlll_seed.1)
      have h2 : ∏ _v' ∈ Nv, Real.exp (-2 * x_s) = Real.exp (-2 * (Nv.card : ℝ) * x_s) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      have hN_r : (Nv.card : ℝ) ≤ ((Δ * Δ : ℕ) : ℝ) := by exact_mod_cast hdep_deg v
      have h3 : Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x_s) ≤ Real.exp (-2 * (Nv.card : ℝ) * x_s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [h1, h2, h3]
    exact (hprob_Bv v).trans (hlll_seed.2.2.trans (mul_le_mul_of_nonneg_left hprod_ge hxs0.le))
  have hBcost_dep : ∀ u ∈ (Finset.univ : Finset (Fin k)),
      DependsOn {u} (fun ω : Fin k → Bool => ω u = true) :=
    fun u _ ω₁ ω₂ h => by dsimp only; rw [h u (Finset.mem_singleton_self u)]
  obtain ⟨ω_s, havoid_s, hFlag_cost⟩ := cond_lll_exists_le P_s B_ev (fun v => F.neighborFinset v)
    hBdep (fun _ => x_s) (fun _ => hxs0) (fun _ => hxs1) hlll
    Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun u ω => ω u = true) (fun u => {u}) hBcost_dep
  let Flag : Finset (Fin k) := Finset.univ.filter (fun u => ω_s u = true)
  have hFlag_card_r : (Flag.card : ℝ) ≤ 2 * p_s * (k : ℝ) := by
    have hsum_eq : (∑ u : Fin k, if ω_s u = true then (1 : ℝ) else 0) = (Flag.card : ℝ) := by
      simp [Flag]
    rw [← hsum_eq]
    refine hFlag_cost.trans ?_
    have hterm : ∀ u : Fin k,
        (1 : ℝ) * prob P_s (fun ω => ω u = true) *
          ∏ v ∈ Finset.univ.filter (fun v : Fin k =>
            ¬Disjoint ({u} : Finset (Fin k)) (F.neighborFinset v)),
            (1 - x_s)⁻¹ ≤ 2 * p_s := by
      intro u
      have hpu : prob P_s (fun ω => ω u = true) = p_s :=
        prob_bernoulli_single (fun _ => p_s) (fun _ => hp0.le) (fun _ => hp1) u
      rw [one_mul, hpu]
      have hvar : ∀ u' ∈ ({u} : Finset (Fin k)),
          ∑ v ∈ Finset.univ.filter (fun v : Fin k => u' ∈ F.neighborFinset v), x_s ≤ 1 / 4 := by
        intro u' _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcnt : (Finset.univ.filter (fun v : Fin k => u' ∈ F.neighborFinset v)).card ≤
            Δ * Δ + 1 := by
          have heq : Finset.univ.filter (fun v : Fin k => u' ∈ F.neighborFinset v) =
              F.neighborFinset u' := by
            ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
          have := hΔ u'; nlinarith
        have hcr : ((Finset.univ.filter (fun v : Fin k => u' ∈ F.neighborFinset v)).card : ℝ) ≤
            ((Δ * Δ + 1 : ℕ) : ℝ) := by exact_mod_cast hcnt
        exact (mul_le_mul_of_nonneg_right hcr hxs0.le).trans hlll_seed.2.1
      have hfac := cond_lll_exp_factor (fun v => F.neighborFinset v)
        (fun _ => x_s) (fun _ => hxs0.le) {u}
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hvar
      have hcard1 : (({u} : Finset (Fin k)).card : ℝ) = 1 := by simp
      rw [hcard1] at hfac
      have hexp2 : Real.exp (2 * (1 / 4 : ℝ) * 1) ≤ 2 := by
        have h1 : 2 * (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
        rw [h1]
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 := hfac.trans hexp2
      nlinarith
    calc ∑ u : Fin k, (1 : ℝ) * prob P_s (fun ω => ω u = true) *
          ∏ v ∈ Finset.univ.filter (fun v : Fin k =>
            ¬Disjoint ({u} : Finset (Fin k)) (F.neighborFinset v)),
            (1 - x_s)⁻¹
        ≤ ∑ _u : Fin k, (2 * p_s) := Finset.sum_le_sum fun u _ => hterm u
      _ = 2 * p_s * (k : ℝ) := by simp [mul_comm]
  refine ⟨Flag, Nat.le_floor hFlag_card_r, ?_, ?_⟩
  · intro v
    have hnot : ¬Dev (F.neighborFinset v) (F.degree v) ω_s := fun h => havoid_s v (Or.inl h)
    dsimp only [Dev] at hnot
    push Not at hnot
    have heq : (F.neighborFinset v).filter (fun u => ω_s u = true) = Flag ∩ F.neighborFinset v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter, Flag, Finset.mem_univ, true_and]; tauto
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree] at hnot
    exact ⟨by linarith, by linarith⟩
  · intro v w hw M
    have hnot : ¬Dev M (F.degree v) ω_s := fun h => havoid_s v (Or.inr ⟨w, hw, h⟩)
    dsimp only [Dev] at hnot
    push Not at hnot
    have heq : M.filter (fun u => ω_s u = true) =
        (Flag ∩ F.neighborFinset v).filter (fun u => J₀.Adj w (φ u)) := by
      ext u; simp only [M, Flag, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    rw [heq] at hnot
    exact ⟨hnot.1.le, hnot.2.le⟩

open Classical in
/-- Existence of a tolerant connected seed configuration `σ : SeedConfig F J₁ m_seed` for any
non-high-`K`, non-tuple-bad copy `φ : F.Copy J₁`. -/
private lemma exists_good_seedConfig {k N d a D Δ ℓ₁ s m_seed : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (hconn : F.Connected)
    (hd : ∀ v : Fin k, d ≤ F.degree v) (hΔ : ∀ v : Fin k, F.degree v ≤ Δ)
    (J J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hJ₀J : J₀ ≤ J) (hJ₁J : J₁ ≤ J) (hD : ∀ w, J.degree w ≤ D)
    (ℬ : List (ExtractedBlock N))
    (hpart : ∀ x y : Fin N, J.Adj x y → J₀.Adj x y ∨ ∃ i : Fin ℬ.length, s(x, y) ∈ ℬ[i].E)
    (hnodense₁ : ∀ A B : Finset (Fin N), A.card = ℓ₁ → B.card = ℓ₁ → Disjoint A B →
      ((∑ b ∈ B, (A.filter (J₀.Adj b)).card : ℕ) : ℝ) < (1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2)
    {θ ε T p_s : ℝ} (hε0 : 0 < ε) (hε_small : ε ≤ 1 / 20)
    (hp0 : 0 < p_s) (hp1 : p_s ≤ 1)
    (hℓ₁_ge2 : 2 ≤ ℓ₁) (hℓ₁_le : 4 * ℓ₁ ≤ d)
    (hseed_sz : 3 * (k / (d + 1)) + 2 * Nat.floor (2 * p_s * (k : ℝ)) ≤ m_seed)
    (hlll_seed :
      let x := Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 24))
      x ≤ 1 / 2 ∧
      ((Δ * Δ + 1 : ℕ) : ℝ) * x ≤ 1 / 4 ∧
      (2 * ((D * D + 1 : ℕ) : ℝ)) * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) ≤
        x * Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x))
    (φ : F.Copy J₁)
    (hlowK : ¬IsHighKCopy ℬ θ a φ)
    (hnotup : ¬IsTupleBad J₀ s ε T a ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩) :
    let Exc := Finset.univ.filter (fun v : Fin k =>
      2 * ε * (F.degree v : ℝ) <
        (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ))
    ∃ σ : SeedConfig F J₁ m_seed,
      σ.Agrees φ ∧
      (∑ v ∈ Exc, (F.degree v : ℝ)) ≤ θ * (a : ℝ) / ε ∧
      (Exc.card : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) ∧
      (∀ v : Fin k, v ∉ σ.S → (σ.Flag ∩ F.neighborFinset v).Nonempty) ∧
      (∀ v : Fin k, v ∉ Exc → φ v ∈ σ.rawList J₀ ε v) ∧
      (∀ v : Fin k, v ∉ σ.S → ∀ w ∈ σ.rawList J₀ ε v,
        (1 - 5 * ε) * (F.degree v : ℝ) ≤
          (((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ)) ∧
      (∀ v : Fin k, (σ.rawList J₀ ε v).card < ℓ₁) ∧
      (∑ v ∈ Finset.univ.filter (fun v : Fin k =>
          σ.rawList J₀ ε v = ∅ ∨
          ∃ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card ∧ W.card ≤ s ∧
            ((commonNbrs J₀ W).card : ℝ) ≤ T), (F.degree v : ℝ)) ≤
        (a : ℝ) / 8 + θ * (a : ℝ) / ε := by
  intro Exc
  have hd_pos : 0 < d := by omega
  -- 1. Bound exceptional degree volume and count
  have hExc_vol : (∑ v ∈ Exc, (F.degree v : ℝ)) ≤ θ * (a : ℝ) / ε := by
    let K_edges : Finset (Sym2 (Fin N)) := Finset.univ.biUnion (fun i : Fin ℬ.length => ℬ[i].E)
    have hK_lt : ((copyImgEdges φ ∩ K_edges).card : ℝ) < θ * (a : ℝ) :=
      lt_of_not_ge hlowK
    have hsum_nonJ0 : ∑ v : Fin k,
        ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card ≤
        2 * (copyImgEdges φ ∩ K_edges).card := by
      have h1 : ∀ v : Fin k,
          ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card ≤
          ((copyImgEdges φ ∩ K_edges).filter (fun e => φ v ∈ e)).card := by
        intro v
        refine Finset.card_le_card_of_injOn (fun u => s(φ v, φ u)) ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huN, hnotJ0⟩
          have hvu : F.Adj v u := (SimpleGraph.mem_neighborFinset F v u).mp huN
          have hJvu : J.Adj (φ v) (φ u) := hJ₁J (φ.toHom.map_rel hvu)
          have hKvu : s(φ v, φ u) ∈ K_edges := by
            rcases (hpart (φ v) (φ u) hJvu).resolve_left hnotJ0 with ⟨i, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
          have hImg : s(φ v, φ u) ∈ copyImgEdges φ :=
            Finset.mem_image.mpr ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hvu, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨hImg, hKvu⟩, Sym2.mem_mk_left _ _⟩)
        · intro u₁ _ u₂ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact φ.injective h2
          · exact φ.injective (h2.trans h1)
      calc ∑ v : Fin k, ((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card
          ≤ ∑ v : Fin k, ((copyImgEdges φ ∩ K_edges).filter (fun e => φ v ∈ e)).card :=
            Finset.sum_le_sum fun v _ => h1 v
        _ = ∑ e ∈ copyImgEdges φ ∩ K_edges,
            (Finset.univ.filter (fun v : Fin k => φ v ∈ e)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ _e ∈ copyImgEdges φ ∩ K_edges, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ x y =>
              have hsub : Finset.univ.filter (fun v : Fin k => φ v ∈ s(x, y)) ⊆
                  (Finset.univ.filter (fun v => φ v = x)) ∪
                  (Finset.univ.filter (fun v => φ v = y)) := by
                intro v hv
                rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with h | h
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hc1 : (Finset.univ.filter (fun v : Fin k => φ v = x)).card ≤ 1 :=
                Finset.card_le_one.mpr fun a ha b hb =>
                  φ.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
              have hc2 : (Finset.univ.filter (fun v : Fin k => φ v = y)).card ≤ 1 :=
                Finset.card_le_one.mpr fun a ha b hb =>
                  φ.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
              exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        _ = 2 * (copyImgEdges φ ∩ K_edges).card := by simp [mul_comm]
    have h2ε : 2 * ε * ∑ v ∈ Exc, (F.degree v : ℝ) ≤ 2 * θ * (a : ℝ) := by
      have h1 : 2 * ε * ∑ v ∈ Exc, (F.degree v : ℝ) ≤
          ∑ v ∈ Exc, (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
      have h2 : ∑ v ∈ Exc, (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) ≤
          ∑ v : Fin k, (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have h3 : ∑ v : Fin k,
          (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) ≤
          2 * ((copyImgEdges φ ∩ K_edges).card : ℝ) := by exact_mod_cast hsum_nonJ0
      linarith
    rw [le_div_iff₀ hε0]; linarith
  have hExc_card : (Exc.card : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) := by
    have h1 : (Exc.card : ℝ) * (d : ℝ) ≤ ∑ v ∈ Exc, (F.degree v : ℝ) := by
      calc (Exc.card : ℝ) * (d : ℝ) = ∑ _v ∈ Exc, (d : ℝ) := by simp
        _ ≤ ∑ v ∈ Exc, (F.degree v : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hd v
    have h2 : (Exc.card : ℝ) * (d : ℝ) ≤ θ * (a : ℝ) / ε := h1.trans hExc_vol
    have hεd : 0 < ε * (d : ℝ) := by positivity
    rw [le_div_iff₀ hεd]
    have h3 := mul_le_mul_of_nonneg_right h2 hε0.le
    rw [div_mul_cancel₀ _ hε0.ne'] at h3
    linarith
  -- 2. Sample Flag ⊆ Fin k via `exists_good_flag`
  let Cand₀ : Fin k → Finset (Fin N) := fun v =>
    (F.neighborFinset v).biUnion (fun u => J₀.neighborFinset (φ u))
  obtain ⟨Flag, hFlag_card_le, hZ_bounds, hZw_bounds⟩ :=
    exists_good_flag F hd hΔ J J₀ J₁ hJ₀J hJ₁J hD hε0 (by linarith) hp0 hp1 hlll_seed φ
  -- 3. Complete Flag into connected S_seed of size ≤ m_seed
  rcases exists_connected_superset F hconn hd Flag with
    ⟨S_seed, hSne, hSconn, hFlag_sub, hSsz⟩
  have hScard_le : S_seed.card ≤ m_seed := by omega
  let emb : (inducedFin F S_seed).Copy J₁ :=
    ⟨φ.toHom.comp ⟨S_seed.orderEmbOfFin rfl, fun h => h⟩,
      fun i j h => (S_seed.orderEmbOfFin rfl).injective (φ.injective h)⟩
  let σ : SeedConfig F J₁ m_seed :=
    ⟨S_seed, hSne, hSconn, hScard_le, Flag, hFlag_sub, emb⟩
  have hAgrees : σ.Agrees φ := fun _ => rfl
  have hFv_ne : ∀ v : Fin k, (Flag ∩ F.neighborFinset v).Nonempty := by
    intro v
    have h1 := (hZ_bounds v).1
    have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr (by have := hd v; omega)
    have hpos_prod : (0 : ℝ) < (1 - ε / 2) * p_s * (F.degree v : ℝ) :=
      mul_pos (mul_pos (by linarith) hp0) hdv_pos
    have hpos_r : (0 : ℝ) < ((Flag ∩ F.neighborFinset v).card : ℝ) :=
      lt_of_lt_of_le hpos_prod h1
    exact Finset.card_pos.mp (by exact_mod_cast hpos_r)
  have hfilt_σ : ∀ (v : Fin k) (w : Fin N),
      ((Flag ∩ F.neighborFinset v).filter
          (fun u => ∃ hu : u ∈ σ.S, J₀.Adj w (σ.img u hu))) =
        (Flag ∩ F.neighborFinset v).filter (fun u => J₀.Adj w (φ u)) := by
    intro v w
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, huS, hadj⟩
      rw [σ.img_eq_of_agrees hAgrees huS] at hadj
      exact ⟨hu, hadj⟩
    · rintro ⟨hu, hadj⟩
      have huS : u ∈ σ.S := hFlag_sub (Finset.mem_inter.mp hu).1
      exact ⟨hu, huS, by rw [σ.img_eq_of_agrees hAgrees huS]; exact hadj⟩
  -- 4. True image inclusion for non-exceptional roles
  have htrue_in : ∀ v : Fin k, v ∉ Exc → φ v ∈ σ.rawList J₀ ε v := by
    intro v hvExc
    unfold SeedConfig.rawList
    by_cases hvS : v ∈ σ.S
    · rw [dite_eq_left hvS, Finset.mem_singleton, σ.img_eq_of_agrees hAgrees hvS]
    · rw [dite_eq_right hvS, ite_eq_left (hFv_ne v)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hfilt_σ v (φ v)]
      have hnotExc : (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) ≤
          2 * ε * (F.degree v : ℝ) := by
        have := Finset.mem_filter.not.mp hvExc
        simp only [Finset.mem_univ, true_and, not_lt] at this
        exact this
      have hcomp := Finset.card_filter_add_card_filter_not (s := F.neighborFinset v)
        (fun u => J₀.Adj (φ v) (φ u))
      have hcr : (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) +
          (((F.neighborFinset v).filter (fun u => ¬J₀.Adj (φ v) (φ u))).card : ℝ) =
          (F.degree v : ℝ) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hcomp
      have hMge : (1 - 2 * ε) * (F.degree v : ℝ) ≤
          (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) := by linarith
      have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr (by have := hd v; omega)
      have hφv_cand : φ v ∈ Cand₀ v := by
        have hpos_r :
            (0 : ℝ) < (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) :=
          lt_of_lt_of_le (by nlinarith) hMge
        rcases Finset.card_pos.mp (by exact_mod_cast hpos_r) with ⟨u, hu⟩
        rcases Finset.mem_filter.mp hu with ⟨huN, hadj⟩
        exact Finset.mem_biUnion.mpr
          ⟨u, huN, (SimpleGraph.mem_neighborFinset J₀ (φ u) (φ v)).mpr hadj.symm⟩
      have hlb := (hZw_bounds v (φ v) hφv_cand).1
      have hub := (hZ_bounds v).2
      have hpsd_pos : 0 < p_s * (F.degree v : ℝ) := mul_pos hp0 hdv_pos
      have hstep1 : (1 - 4 * ε) * ((Flag ∩ F.neighborFinset v).card : ℝ) ≤
          (1 - 4 * ε) * ((1 + ε / 2) * p_s * (F.degree v : ℝ)) :=
        mul_le_mul_of_nonneg_left hub (by linarith)
      have hstep2 : (1 - 4 * ε) * ((1 + ε / 2) * p_s * (F.degree v : ℝ)) ≤
          (1 - 5 / 2 * ε) * p_s * (F.degree v : ℝ) := by
        have hcoef : (1 - 4 * ε) * (1 + ε / 2) ≤ 1 - 5 / 2 * ε := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcoef hpsd_pos.le
        linarith
      have hstep3 : (1 - 5 / 2 * ε) * p_s * (F.degree v : ℝ) ≤
          p_s * (((F.neighborFinset v).filter (fun u => J₀.Adj (φ v) (φ u))).card : ℝ) -
            (ε / 2) * p_s * (F.degree v : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hMge hp0.le
        linarith
      change (1 - 4 * ε) * ((Flag ∩ F.neighborFinset v).card : ℝ) ≤ _
      linarith
  -- 5. Actual-neighbor density (1 - 5ε) for every listed candidate at v ∉ σ.S
  have h5eps : ∀ v : Fin k, v ∉ σ.S → ∀ w ∈ σ.rawList J₀ ε v,
      (1 - 5 * ε) * (F.degree v : ℝ) ≤
        (((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) := by
    intro v hvS w hw
    unfold SeedConfig.rawList at hw
    rw [dite_eq_right hvS, ite_eq_left (hFv_ne v)] at hw
    have hge := (Finset.mem_filter.mp hw).2
    rw [hfilt_σ v w] at hge
    change (1 - 4 * ε) * ((Flag ∩ F.neighborFinset v).card : ℝ) ≤ _ at hge
    have hdv_pos : (0 : ℝ) < (F.degree v : ℝ) := Nat.cast_pos.mpr (by have := hd v; omega)
    have hZlb := (hZ_bounds v).1
    have hpsd_pos : 0 < p_s * (F.degree v : ℝ) := mul_pos hp0 hdv_pos
    have hprod_pos : (0 : ℝ) < (1 - 4 * ε) * ((1 - ε / 2) * p_s * (F.degree v : ℝ)) :=
      mul_pos (by linarith) (mul_pos (mul_pos (by linarith) hp0) hdv_pos)
    have hstep1 : (1 - 4 * ε) * ((1 - ε / 2) * p_s * (F.degree v : ℝ)) ≤
        (1 - 4 * ε) * ((Flag ∩ F.neighborFinset v).card : ℝ) :=
      mul_le_mul_of_nonneg_left hZlb (by linarith)
    have hpos_r :
        (0 : ℝ) < (((Flag ∩ F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) :=
      lt_of_lt_of_le hprod_pos (hstep1.trans hge)
    have hwcand : w ∈ Cand₀ v := by
      rcases Finset.card_pos.mp (by exact_mod_cast hpos_r) with ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨huIF, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp huIF).2,
        (SimpleGraph.mem_neighborFinset J₀ (φ u) w).mpr hadj.symm⟩
    have hub := (hZw_bounds v w hwcand).2
    have hcoef : 1 - 5 * ε ≤ (1 - 4 * ε) * (1 - ε / 2) - ε / 2 := by nlinarith
    have hmul : p_s * ((1 - 5 * ε) * (F.degree v : ℝ)) ≤
        p_s * (((F.neighborFinset v).filter (fun u => J₀.Adj w (φ u))).card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcoef hpsd_pos.le
      linarith
    exact le_of_mul_le_mul_left hmul hp0
  -- 6. List size < ℓ₁ via no (ℓ₁, 1/4)-dense pair in J₀
  have hlist_lt : ∀ v : Fin k, (σ.rawList J₀ ε v).card < ℓ₁ := by
    intro v
    by_cases hvS : v ∈ σ.S
    · have h1 : (σ.rawList J₀ ε v).card = 1 := by
        unfold SeedConfig.rawList; rw [dite_eq_left hvS, Finset.card_singleton]
      omega
    · by_contra hge
      push Not at hge
      rcases Finset.exists_subset_card_eq hge with ⟨B, hBsub, hBcard⟩
      let Uv : Finset (Fin N) := ((F.neighborFinset v).image φ) \ B
      have hUv_card : F.degree v - ℓ₁ ≤ Uv.card := by
        have himg_card : ((F.neighborFinset v).image φ).card = F.degree v := by
          have hinj : Function.Injective (φ : Fin k → Fin N) := fun _ _ h => φ.injective h
          rw [Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := Finset.card_sdiff_add_card_inter ((F.neighborFinset v).image φ) B
        have h2 : (((F.neighborFinset v).image φ) ∩ B).card ≤ ℓ₁ := by
          rw [← hBcard]; exact Finset.card_le_card Finset.inter_subset_right
        dsimp only [Uv]
        omega
      have hdv_ge : 4 * ℓ₁ ≤ F.degree v := hℓ₁_le.trans (hd v)
      have hUv_ge_ℓ₁ : ℓ₁ ≤ Uv.card := by omega
      have hUv_le_dv : Uv.card ≤ F.degree v := by
        have himg_card : ((F.neighborFinset v).image φ).card = F.degree v := by
          have hinj : Function.Injective (φ : Fin k → Fin N) := fun _ _ h => φ.injective h
          rw [Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card Finset.sdiff_subset).trans himg_card.le
      have hdeg_b : ∀ b ∈ B,
          (1 / 2 : ℝ) * (F.degree v : ℝ) ≤ ((Uv.filter (J₀.Adj b)).card : ℝ) := by
        intro b hb
        have h5 := h5eps v hvS b (hBsub hb)
        let M := (F.neighborFinset v).filter (fun u => J₀.Adj b (φ u))
        have hM_le : M.card ≤ (Uv.filter (J₀.Adj b)).card + B.card := by
          have hsub : M.image φ ⊆ (Uv.filter (J₀.Adj b)) ∪ B := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, huM, rfl⟩
            by_cases hB : φ u ∈ B
            · exact Finset.mem_union_right _ hB
            · rcases Finset.mem_filter.mp huM with ⟨huN, hadj⟩
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ huN, hB⟩, hadj⟩)
          have h1 : (M.image φ).card = M.card :=
            Finset.card_image_of_injective _ (fun _ _ h => φ.injective h)
          rw [← h1]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hM_r : (M.card : ℝ) ≤ ((Uv.filter (J₀.Adj b)).card : ℝ) + (ℓ₁ : ℝ) := by
          rw [← hBcard]; exact_mod_cast hM_le
        have hℓdv : 4 * (ℓ₁ : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast hdv_ge
        nlinarith
      have hsum_gt : (Uv.card : ℝ) * ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) <
          (ℓ₁ : ℝ) * ∑ b ∈ B, ((Uv.filter (fun u => J₀.Adj u b)).card : ℝ) := by
        have hsum_ge : (1 / 2 : ℝ) * (ℓ₁ : ℝ) * (F.degree v : ℝ) ≤
            ∑ b ∈ B, ((Uv.filter (fun u => J₀.Adj u b)).card : ℝ) := by
          calc (1 / 2 : ℝ) * (ℓ₁ : ℝ) * (F.degree v : ℝ)
              = ∑ _b ∈ B, (1 / 2 : ℝ) * (F.degree v : ℝ) := by
                  rw [Finset.sum_const, hBcard, nsmul_eq_mul]; ring
            _ ≤ ∑ b ∈ B, ((Uv.filter (fun u => J₀.Adj u b)).card : ℝ) := by
                refine Finset.sum_le_sum fun b hb => ?_
                have heq : Uv.filter (fun u => J₀.Adj u b) = Uv.filter (J₀.Adj b) := by
                  ext u; simp [SimpleGraph.adj_comm]
                rw [heq]; exact hdeg_b b hb
        have hUvr : (Uv.card : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast hUv_le_dv
        have hℓpos : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ₁)
        have hdvpos : (0 : ℝ) < (F.degree v : ℝ) := by exact_mod_cast (by omega : 0 < F.degree v)
        have h1 : (Uv.card : ℝ) * ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) <
            (F.degree v : ℝ) * ((1 / 2 : ℝ) * (ℓ₁ : ℝ) ^ 2) := by
          have hℓ2 : (0 : ℝ) < (ℓ₁ : ℝ) ^ 2 := sq_pos_of_pos hℓpos
          nlinarith [mul_pos hdvpos hℓ2]
        have h2 : (ℓ₁ : ℝ) * ((1 / 2 : ℝ) * (ℓ₁ : ℝ) * (F.degree v : ℝ)) ≤
            (ℓ₁ : ℝ) * ∑ b ∈ B, ((Uv.filter (fun u => J₀.Adj u b)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge hℓpos.le
        linarith
      rcases exists_subset_card_sum_gt Uv B J₀.Adj (by omega : 1 ≤ ℓ₁) hUv_ge_ℓ₁
          ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) hsum_gt
        with ⟨A, hAmem, hAdense⟩
      rcases Finset.mem_powersetCard.mp hAmem with ⟨hAUv, hAcard⟩
      have hdisjAB : Disjoint A B := Finset.sdiff_disjoint.mono_left hAUv
      have hno := hnodense₁ A B hAcard hBcard hdisjAB
      have hsum_eq : ∑ b ∈ B, ((A.filter (fun u => J₀.Adj u b)).card : ℝ) =
          ((∑ b ∈ B, (A.filter (J₀.Adj b)).card : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2; ext u; simp [SimpleGraph.adj_comm]
      rw [hsum_eq] at hAdense
      linarith
  -- 7. Ignored degree volume ≤ a/8 + θa/ε
  have hign_vol : (∑ v ∈ Finset.univ.filter (fun v : Fin k =>
      σ.rawList J₀ ε v = ∅ ∨
      ∃ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card ∧ W.card ≤ s ∧
        ((commonNbrs J₀ W).card : ℝ) ≤ T), (F.degree v : ℝ)) ≤
      (a : ℝ) / 8 + θ * (a : ℝ) / ε := by
    let φJ : F.Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩
    let DefSet := Finset.univ.filter (IsDefectiveRole J₀ s ε T φJ)
    have hsub : Finset.univ.filter (fun v : Fin k =>
        σ.rawList J₀ ε v = ∅ ∨
        ∃ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card ∧ W.card ≤ s ∧
          ((commonNbrs J₀ W).card : ℝ) ≤ T) ⊆ DefSet ∪ Exc := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with hemp | ⟨W, hWsub, hW2, hWs, hWT⟩
      · refine Finset.mem_union_right _ ?_
        by_contra hnotExc
        have hmem := htrue_in v hnotExc
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hvNotS : v ∉ σ.S := by
          intro hvS
          have hcard1 : (σ.rawList J₀ ε v).card = 1 := by
            unfold SeedConfig.rawList; rw [dite_eq_left hvS, Finset.card_singleton]
          have hle := Finset.card_le_card hWsub
          omega
        exact ⟨W, hW2, hWs, hWT, fun w hw => h5eps v hvNotS w (hWsub hw)⟩
    have hdef_lt : ∑ v ∈ DefSet, (F.degree v : ℝ) < (a : ℝ) / 8 :=
      lt_of_not_ge hnotup
    calc ∑ v ∈ Finset.univ.filter (fun v : Fin k =>
            σ.rawList J₀ ε v = ∅ ∨
            ∃ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card ∧ W.card ≤ s ∧
              ((commonNbrs J₀ W).card : ℝ) ≤ T), (F.degree v : ℝ)
        ≤ ∑ v ∈ DefSet ∪ Exc, (F.degree v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (∑ v ∈ DefSet, (F.degree v : ℝ)) + (∑ v ∈ Exc, (F.degree v : ℝ)) := by
          rw [← Finset.sum_union_inter]
          have hnn : (0 : ℝ) ≤ ∑ v ∈ DefSet ∩ Exc, (F.degree v : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      _ ≤ (a : ℝ) / 8 + θ * (a : ℝ) / ε := by linarith
  exact ⟨σ, hAgrees, hExc_vol, hExc_card, fun v _ => hFv_ne v, htrue_in, h5eps, hlist_lt, hign_vol⟩

/- ### Section 6: Family 2 — Common-Neighborhood Intersection Covering LLL -/

open Classical in
/-- Conditioning lower bound on a product space: if `E_pre` depends only on coordinates in `S`
and for every `ω₀` satisfying `E_pre ω₀` the conditional slice event on `Sᶜ` has probability at
least `c`, then `c * prob P E_pre ≤ prob P (fun ω => E_pre ω ∧ E_post ω)`. -/
private lemma prob_cond_slice_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProdDist ι α) (S : Finset ι)
    (E_pre E_post : (∀ i, α i) → Prop)
    [dPre : DecidablePred E_pre]
    [dBoth : DecidablePred (fun ω => E_pre ω ∧ E_post ω)]
    {dSlice : ∀ ω₀ : ∀ i, α i,
      DecidablePred (fun ω : ∀ i, α i => E_post (fun i => if i ∈ S then ω₀ i else ω i))}
    (hdep : DependsOn S E_pre) {c : ℝ}
    (hslice : ∀ ω₀, E_pre ω₀ →
      c ≤ @prob ι _ _ α _ P
        (fun ω : ∀ i, α i => E_post (fun i => if i ∈ S then ω₀ i else ω i)) (dSlice ω₀)) :
    c * @prob ι _ _ α _ P E_pre dPre ≤ @prob ι _ _ α _ P (fun ω => E_pre ω ∧ E_post ω) dBoth := by
  have hsplit : ∀ (E : (∀ i, α i) → Prop) {dE : DecidablePred E},
      @prob ι _ _ α _ P E dE = ∑ ω₁ : ∀ i : {i // i ∈ S}, α i,
        (∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁ i)) *
        ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
          @ite ℝ (E (mergeAssign S ω₁ ω₂)) (Classical.propDecidable _)
            (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0 := by
    intro E dE
    have heq := @prob_eq_of_iff ι _ _ α _ P E E dE (Classical.decPred E) (fun _ => Iff.rfl)
    rw [heq]
    unfold prob
    rw [← Equiv.sum_comp (splitEquiv S), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    simp only [splitEquiv, Equiv.coe_fn_mk, prodWeight_merge]
    split_ifs <;> ring
  rw [hsplit (fun ω => E_pre ω ∧ E_post ω) (dE := dBoth), hsplit E_pre (dE := dPre),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ω₁ _ => ?_
  have hw₁_nn : 0 ≤ ∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁ i) :=
    Finset.prod_nonneg fun i _ => P.nonneg i.1 (ω₁ i)
  rw [← mul_assoc, mul_comm c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw₁_nn
  by_cases hex : ∃ ω₂₀ : ∀ i : {i // i ∉ S}, α i, E_pre (mergeAssign S ω₁ ω₂₀)
  · rcases hex with ⟨ω₂₀, hpre₀⟩
    let ω₀ := mergeAssign S ω₁ ω₂₀
    have hpre_all : ∀ ω₂ : ∀ i : {i // i ∉ S}, α i, E_pre (mergeAssign S ω₁ ω₂) := by
      intro ω₂
      have heq : E_pre (mergeAssign S ω₁ ω₂) = E_pre ω₀ :=
        hdep _ _ fun i hi => by simp [ω₀, mergeAssign, hi]
      exact heq.symm ▸ hpre₀
    have hsum_pre :
        (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
          @ite ℝ (E_pre (mergeAssign S ω₁ ω₂)) (Classical.propDecidable _)
            (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0) = 1 := by
      calc ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
            @ite ℝ (E_pre (mergeAssign S ω₁ ω₂)) (Classical.propDecidable _)
              (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0
          = ∑ ω₂ : ∀ i : {i // i ∉ S}, α i, ∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i) :=
            Finset.sum_congr rfl fun ω₂ _ => ite_eq_left (hpre_all ω₂)
        _ = 1 := sum_prod_part_one P (fun i => i ∉ S)
    rw [hsum_pre, mul_one]
    have hslice_eq :
        @prob ι _ _ α _ P (fun ω => E_post (fun i => if i ∈ S then ω₀ i else ω i)) (dSlice ω₀) =
        ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
          @ite ℝ (E_pre (mergeAssign S ω₁ ω₂) ∧ E_post (mergeAssign S ω₁ ω₂))
            (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0 := by
      rw [hsplit (fun ω => E_post (fun i => if i ∈ S then ω₀ i else ω i)) (dE := dSlice ω₀)]
      have hinner : ∀ ω₁' : ∀ i : {i // i ∈ S}, α i,
          (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
            @ite ℝ (E_post (fun i => if i ∈ S then ω₀ i else mergeAssign S ω₁' ω₂ i))
              (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0) =
          ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
            @ite ℝ (E_pre (mergeAssign S ω₁ ω₂) ∧ E_post (mergeAssign S ω₁ ω₂))
              (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0 := by
        intro ω₁'
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        have hfn : (fun i => if i ∈ S then ω₀ i else mergeAssign S ω₁' ω₂ i) =
            mergeAssign S ω₁ ω₂ := by
          funext i
          by_cases hi : i ∈ S <;> simp [ω₀, mergeAssign, hi]
        by_cases hp : E_post (mergeAssign S ω₁ ω₂)
        · rw [ite_eq_left (hfn.symm ▸ hp), ite_eq_left ⟨hpre_all ω₂, hp⟩]
        · rw [ite_eq_right (fun h => hp (hfn ▸ h)), ite_eq_right (fun h => hp h.2)]
      calc ∑ ω₁' : ∀ i : {i // i ∈ S}, α i,
            (∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁' i)) *
              (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
                @ite ℝ (E_post (fun i => if i ∈ S then ω₀ i else mergeAssign S ω₁' ω₂ i))
                  (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0)
          = (∑ ω₁' : ∀ i : {i // i ∈ S}, α i, ∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁' i)) *
              (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
                @ite ℝ (E_pre (mergeAssign S ω₁ ω₂) ∧ E_post (mergeAssign S ω₁ ω₂))
                  (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun ω₁' _ => by rw [hinner ω₁']
        _ = _ := by
              have h1 : (∑ ω₁' : ∀ i : {i // i ∈ S}, α i,
                  ∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁' i)) = 1 := by
                convert sum_prod_part_one P (fun i => i ∈ S)
              rw [h1, one_mul]
    rw [← hslice_eq]
    exact hslice ω₀ hpre₀
  · push Not at hex
    have h1 : (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
        @ite ℝ (E_pre (mergeAssign S ω₁ ω₂)) (Classical.propDecidable _)
          (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0) = 0 :=
      Finset.sum_eq_zero fun ω₂ _ => ite_eq_right (hex ω₂)
    have h2 : (∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
        @ite ℝ (E_pre (mergeAssign S ω₁ ω₂) ∧ E_post (mergeAssign S ω₁ ω₂))
          (Classical.propDecidable _) (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) 0) = 0 :=
      Finset.sum_eq_zero fun ω₂ _ => ite_eq_right (fun h => hex ω₂ h.1)
    rw [h1, h2, mul_zero]

/-- Host vertices of `J₀`-degree at least `T`. -/
private noncomputable def highDegVerts {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (T : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => T ≤ (J₀.degree x : ℝ))

/-- Common-neighborhood block `B_S = X ∩ ⋂_{z ∈ S} N_{J₀}(z)`. -/
private noncomputable def blockOf {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (T : ℝ) (S : Finset (Fin N)) : Finset (Fin N) :=
  (highDegVerts J₀ T).filter (fun x => ∀ z ∈ S, J₀.Adj z x)

/-- Retained `t`-center variables `S` with `1 ≤ |B_S| ≤ q`. -/
private abbrev Var0 {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (T : ℝ) (t q : ℕ) : Type :=
  { S : Finset (Fin N) // S.card = t ∧ 1 ≤ (blockOf J₀ T S).card ∧ (blockOf J₀ T S).card ≤ q }

/-- High-codegree partners `N_Q(x) = {y ≠ x : |N_{J₀}(x) ∩ N_{J₀}(y)| > T'}`. -/
private noncomputable def codegNbrs {N : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (T' : ℝ) (x : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase x).filter (fun y =>
    T' < ((J₀.neighborFinset x ∩ J₀.neighborFinset y).card : ℝ))

/-- By Lemma 2.6 (`residual_codegrees`), every vertex has fewer than `q` high-codegree partners. -/
private lemma card_codegNbrs_lt {N D q : ℕ} (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (hq : 1 ≤ q) {ρ₂ T' : ℝ} (hDpos : 0 < D) (hρ₂ : 0 ≤ ρ₂)
    (hT'q : 2 * (q : ℝ) ≤ T') (hT'ρ : ρ₂ < (T' - (q : ℝ)) / (D : ℝ))
    (hdeg : ∀ w : Fin N, J₀.degree w ≤ D)
    (hnodense : ∀ A B : Finset (Fin N), A.card = q → B.card = q → Disjoint A B →
      ((∑ b ∈ B, (A.filter (J₀.Adj b)).card : ℕ) : ℝ) < ρ₂ * (q : ℝ) ^ 2)
    (x : Fin N) :
    (codegNbrs J₀ T' x).card < q := by
  have hres := residual_codegrees J₀ Finset.univ Finset.univ hq
    (Nat.cast_pos.mpr hDpos) hρ₂ hT'q hT'ρ
    (fun y _ => by
      have heq : Finset.univ.filter (J₀.Adj y) = J₀.neighborFinset y := by
        ext z; simp [SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hdeg y)
    (fun A _ hAc B _ hBc hdisj => hnodense A B hAc hBc hdisj)
    x (Finset.mem_univ x)
  have heq : codegNbrs J₀ T' x = (Finset.univ.erase x).filter (fun y' =>
      T' < ((Finset.univ.filter (J₀.Adj x) ∩ Finset.univ.filter (J₀.Adj y')).card : ℝ)) := by
    ext y; simp only [codegNbrs, Finset.mem_filter]
    have h1 : ∀ z, Finset.univ.filter (J₀.Adj z) = J₀.neighborFinset z := fun z => by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [h1 x, h1 y]
  rw [heq]
  exact hres

open Classical in
/-- Each host vertex `x` lies in at most `D ^ t` blocks `B_S` of variables `S : Var0`. -/
private lemma card_var0_containing_le {N D t q : ℕ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] (T : ℝ)
    (hdeg : ∀ w : Fin N, J₀.degree w ≤ D) (x : Fin N) :
    (Finset.univ.filter (fun S : Var0 J₀ T t q => x ∈ blockOf J₀ T S.1)).card ≤ D ^ t := by
  have hinj : (Finset.univ.filter (fun S : Var0 J₀ T t q => x ∈ blockOf J₀ T S.1)).card ≤
      ((J₀.neighborFinset x).powersetCard t).card := by
    refine Finset.card_le_card_of_injOn (fun S : Var0 J₀ T t q => S.1) ?_ ?_
    · intro S hS
      have hxB : x ∈ blockOf J₀ T S.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      have hsub : S.1 ⊆ J₀.neighborFinset x := by
        intro z hz
        exact (SimpleGraph.mem_neighborFinset J₀ x z).mpr
          (((Finset.mem_filter.mp hxB).2 z hz).symm)
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hsub, S.2.1⟩)
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
  calc (Finset.univ.filter (fun S : Var0 J₀ T t q => x ∈ blockOf J₀ T S.1)).card
      ≤ ((J₀.neighborFinset x).powersetCard t).card := hinj
    _ = (J₀.degree x).choose t := by
        rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (J₀.degree x) ^ t := by
        have h1 : (J₀.degree x).choose t ≤ (J₀.degree x).descFactorial t := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)
        exact h1.trans (Nat.descFactorial_le_pow _ _)
    _ ≤ D ^ t := Nat.pow_le_pow_left (hdeg x) t

open Classical in
/-- Sum of block sizes `∑ S : Var0, |B_S| ≤ (2 * |E(J)| / T) * D ^ t`. -/
private lemma sum_blockOf_card_le {N D t q : ℕ}
    (J J₀ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj]
    (hJ₀J : J₀ ≤ J) (hdeg : ∀ w : Fin N, J₀.degree w ≤ D) {T : ℝ} (hTpos : 0 < T) :
    ∑ S : Var0 J₀ T t q, ((blockOf J₀ T S.1).card : ℝ) ≤
      (2 * (J.edgeFinset.card : ℝ) / T) * (D : ℝ) ^ t := by
  have hX_le : ((highDegVerts J₀ T).card : ℝ) ≤ 2 * (J.edgeFinset.card : ℝ) / T := by
    rw [le_div_iff₀ hTpos]
    have hsum_deg : ∑ x ∈ highDegVerts J₀ T, J₀.degree x ≤ 2 * J.edgeFinset.card := by
      calc ∑ x ∈ highDegVerts J₀ T, J₀.degree x
          ≤ ∑ x : Fin N, J₀.degree x :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * J₀.edgeFinset.card := J₀.sum_degrees_eq_twice_card_edges
        _ ≤ 2 * J.edgeFinset.card := Nat.mul_le_mul_left 2
            (Finset.card_le_card (SimpleGraph.edgeFinset_mono hJ₀J))
    calc ((highDegVerts J₀ T).card : ℝ) * T
        = ∑ _x ∈ highDegVerts J₀ T, T := by simp
      _ ≤ ∑ x ∈ highDegVerts J₀ T, (J₀.degree x : ℝ) :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ 2 * (J.edgeFinset.card : ℝ) := by exact_mod_cast hsum_deg
  have hswap : ∑ S : Var0 J₀ T t q, (blockOf J₀ T S.1).card =
      ∑ x ∈ highDegVerts J₀ T,
        (Finset.univ.filter (fun S : Var0 J₀ T t q => x ∈ blockOf J₀ T S.1)).card := by
    have h1 : ∀ S : Var0 J₀ T t q, (blockOf J₀ T S.1).card =
        ∑ x ∈ highDegVerts J₀ T, if x ∈ blockOf J₀ T S.1 then 1 else 0 := fun S => by
      rw [← Finset.card_filter]
      congr 1; ext x; simp only [blockOf, Finset.mem_filter]; tauto
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
  have hnat : ∑ S : Var0 J₀ T t q, (blockOf J₀ T S.1).card ≤
      (highDegVerts J₀ T).card * D ^ t := by
    rw [hswap]
    calc ∑ x ∈ highDegVerts J₀ T,
          (Finset.univ.filter (fun S : Var0 J₀ T t q => x ∈ blockOf J₀ T S.1)).card
        ≤ ∑ _x ∈ highDegVerts J₀ T, D ^ t :=
          Finset.sum_le_sum fun x _ => card_var0_containing_le J₀ T hdeg x
      _ = (highDegVerts J₀ T).card * D ^ t := by simp
  have hr : ∑ S : Var0 J₀ T t q, ((blockOf J₀ T S.1).card : ℝ) ≤
      ((highDegVerts J₀ T).card : ℝ) * (D : ℝ) ^ t := by exact_mod_cast hnat
  exact hr.trans (mul_le_mul_of_nonneg_right hX_le (by positivity))

open Classical in
/-- One-round eligible `t`-center variables: for any nonempty subset `Y` of a non-ignored
nonsingleton candidate list `L`, there are at least `(1 / (2 t! 8^t)) T^t` variables `S : Var0`
whose block covers all of `Y` (when `|Y| ≤ s`) or leaves at most `t ϑ |Y|` vertices uncovered
(when `|Y| > s`). -/
private lemma exists_eligible_t_sets {N D s t q : ℕ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    {T T' : ℝ} (hDpos : 0 < D) (hs2 : 2 ≤ s) (ht1 : 1 ≤ t)
    (hTpos : 0 < T) (hT_big : 8 * (t : ℝ) ≤ T) (hT'0 : 0 ≤ T')
    (hdeg : ∀ w : Fin N, J₀.degree w ≤ D)
    (hcodeg : ∀ x : Fin N, (codegNbrs J₀ T' x).card < q)
    (hbad_frac : ((D : ℝ) ^ 2) * (4 * T' / T) ^ t ≤ 1 / 2)
    (hϑ_small : Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    {L Y : Finset (Fin N)} (hL2 : 2 ≤ L.card)
    (hLgood : ∀ W ⊆ L, 2 ≤ W.card → W.card ≤ s → T < ((commonNbrs J₀ W).card : ℝ))
    (hYL : Y ⊆ L) (hYne : Y.Nonempty) :
    let ϑ := Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ)
    ∃ Elig : Finset (Var0 J₀ T t q),
      (1 / (2 * (t.factorial : ℝ) * (8 : ℝ) ^ t)) * T ^ t ≤ (Elig.card : ℝ) ∧
      (∀ S ∈ Elig,
        (Y.card ≤ s → Y ⊆ blockOf J₀ T S.1) ∧
        (s < Y.card → ((Y \ blockOf J₀ T S.1).card : ℝ) ≤ (t : ℝ) * ϑ * (Y.card : ℝ))) := by
  intro ϑ
  -- Every x ∈ L lies in highDegVerts J₀ T
  have hLX : L ⊆ highDegVerts J₀ T := by
    intro x hx
    have hex_y : ∃ y ∈ L, y ≠ x := by
      have hpos : 0 < (L.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
      exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩
    rcases hex_y with ⟨y, hyL, hyx⟩
    have hWsub : ({x, y} : Finset (Fin N)) ⊆ L := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]; exact hyL
    have hWcard : ({x, y} : Finset (Fin N)).card = 2 := Finset.card_pair hyx.symm
    have hcn := hLgood {x, y} hWsub (by omega) (by omega)
    have hsub : commonNbrs J₀ {x, y} ⊆ J₀.neighborFinset x := by
      intro z hz
      exact (SimpleGraph.mem_neighborFinset J₀ x z).mpr
        ((Finset.mem_filter.mp hz).2 x (Finset.mem_insert_self x _))
    have hle : ((commonNbrs J₀ {x, y}).card : ℝ) ≤ (J₀.degree x : ℝ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_le_card hsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcn.trans_le hle).le⟩
  -- Build the center set W of size ≥ T/2
  have hW_exists : ∃ W : Finset (Fin N), T / 2 ≤ (W.card : ℝ) ∧
      (Y.card ≤ s → ∀ z ∈ W, ∀ y ∈ Y, J₀.Adj z y) ∧
      (s < Y.card → ∀ z ∈ W, (1 - ϑ) * (Y.card : ℝ) ≤ ((Y.filter (J₀.Adj z)).card : ℝ)) := by
    by_cases hYs : Y.card ≤ s
    · refine ⟨commonNbrs J₀ Y, ?_, fun _ z hz y hy => ((Finset.mem_filter.mp hz).2 y hy).symm,
        fun h => False.elim (by omega)⟩
      by_cases hY2 : 2 ≤ Y.card
      · have hgt := hLgood Y hYL hY2 hYs; linarith
      · have hY1 : Y.card = 1 := by have := Finset.card_pos.mpr hYne; omega
        rcases Finset.card_eq_one.mp hY1 with ⟨y₀, rfl⟩
        have hy₀L : y₀ ∈ L := hYL (Finset.mem_singleton_self y₀)
        have hpos : 0 < (L.erase y₀).card := by rw [Finset.card_erase_of_mem hy₀L]; omega
        rcases Finset.card_pos.mp hpos with ⟨y₁, hy₁⟩
        have hWsub : ({y₀, y₁} : Finset (Fin N)) ⊆ L := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hy₀L
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_of_mem_erase hy₁
        have hWcard : ({y₀, y₁} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hy₁).1.symm
        have hgt := hLgood {y₀, y₁} hWsub (by omega) (by omega)
        have hsub : commonNbrs J₀ {y₀, y₁} ⊆ commonNbrs J₀ {y₀} := by
          intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy =>
            (Finset.mem_filter.mp hz).2 y (Finset.mem_insert_self y₀ _ |> fun h =>
              by rwa [Finset.mem_singleton.mp hy])⟩
        have hle : ((commonNbrs J₀ {y₀, y₁}).card : ℝ) ≤ ((commonNbrs J₀ {y₀}).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
    · push Not at hYs
      have hcenters := centers_for_candidate_list J₀ Finset.univ Y
        (Nat.cast_pos.mpr hDpos) hTpos hs2 hYs
        (fun y _ => by
          have heq : Finset.univ.filter (fun x => J₀.Adj x y) = J₀.neighborFinset y := by
            ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg y)
        (fun S hS => by
          rcases Finset.mem_powersetCard.mp hS with ⟨hSY, hSc⟩
          have heq : Finset.univ.filter (fun x => ∀ y ∈ S, J₀.Adj x y) = commonNbrs J₀ S := by
            ext x; simp [commonNbrs, SimpleGraph.adj_comm]
          rw [heq]
          exact (hLgood S (hSY.trans hYL) (by omega) (by omega)).le)
        (lt_of_le_of_lt hϑ_small (by norm_num))
      refine ⟨Finset.univ.filter (fun z =>
        (1 - ϑ) * (Y.card : ℝ) ≤ ((Y.filter (J₀.Adj z)).card : ℝ)),
        hcenters, fun h => False.elim (by omega), fun _ z hz => (Finset.mem_filter.mp hz).2⟩
  rcases hW_exists with ⟨W, hWcard, hWsmall, hWlarge⟩
  -- Every z ∈ W sees at least (1/2) * |Y| vertices of Y
  have hW_half : ∀ z ∈ W, (1 / 2 : ℝ) * (Y.card : ℝ) ≤ ((Y.filter (J₀.Adj z)).card : ℝ) := by
    intro z hz
    by_cases hYs : Y.card ≤ s
    · have heq : Y.filter (J₀.Adj z) = Y :=
        Finset.filter_eq_self.mpr fun y hy => hWsmall hYs z hz y hy
      rw [heq]; linarith [(Nat.cast_nonneg Y.card : (0 : ℝ) ≤ (Y.card : ℝ))]
    · push Not at hYs
      have h1 := hWlarge hYs z hz
      have hnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  -- Pick x₀ ∈ Y seeing at least T/4 centers of W
  have hex_x0 : ∃ x₀ ∈ Y, T / 4 ≤ ((W.filter (fun z => J₀.Adj z x₀)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsum1 : ∑ x ∈ Y, ((W.filter (fun z => J₀.Adj z x)).card : ℝ) < (Y.card : ℝ) * (T / 4) := by
      calc ∑ x ∈ Y, ((W.filter (fun z => J₀.Adj z x)).card : ℝ)
          < ∑ _x ∈ Y, (T / 4) := Finset.sum_lt_sum_of_nonempty hYne hnone
        _ = (Y.card : ℝ) * (T / 4) := by simp
    have hswap : ∑ x ∈ Y, (W.filter (fun z => J₀.Adj z x)).card =
        ∑ z ∈ W, (Y.filter (J₀.Adj z)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum2 : (1 / 2 : ℝ) * (Y.card : ℝ) * (W.card : ℝ) ≤
        ∑ z ∈ W, ((Y.filter (J₀.Adj z)).card : ℝ) := by
      calc (1 / 2 : ℝ) * (Y.card : ℝ) * (W.card : ℝ)
          = ∑ _z ∈ W, (1 / 2 : ℝ) * (Y.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ z ∈ W, ((Y.filter (J₀.Adj z)).card : ℝ) := Finset.sum_le_sum hW_half
    have hswap_r : ∑ x ∈ Y, ((W.filter (fun z => J₀.Adj z x)).card : ℝ) =
        ∑ z ∈ W, ((Y.filter (J₀.Adj z)).card : ℝ) := by exact_mod_cast hswap
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hYne)
    nlinarith
  rcases hex_x0 with ⟨x₀, hx₀Y, hx₀_deg⟩
  let Wx := W.filter (fun z => J₀.Adj z x₀)
  have ht_le_Wx : t ≤ Wx.card := by
    have h1 : (2 * t : ℝ) ≤ (Wx.card : ℝ) := by linarith
    have h2 : 2 * t ≤ Wx.card := by exact_mod_cast h1
    omega
  -- Filter t-subsets S ⊆ Wx whose block is contained in insert x₀ (codegNbrs J₀ T' x₀)
  let GoodS := (Wx.powersetCard t).filter (fun S =>
    blockOf J₀ T S ⊆ insert x₀ (codegNbrs J₀ T' x₀))
  let TwoHop := (J₀.neighborFinset x₀).biUnion (fun z => J₀.neighborFinset z)
  have hTwoHop_le : TwoHop.card ≤ D * D := by
    calc TwoHop.card
        ≤ ∑ z ∈ J₀.neighborFinset x₀, (J₀.neighborFinset z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ J₀.neighborFinset x₀, D :=
          Finset.sum_le_sum fun z _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg z
      _ = J₀.degree x₀ * D := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
      _ ≤ D * D := Nat.mul_le_mul_right D (hdeg x₀)
  let BadY := TwoHop \ insert x₀ (codegNbrs J₀ T' x₀)
  have hbad_cov : (Wx.powersetCard t) \ GoodS ⊆
      BadY.biUnion (fun y => (Wx ∩ J₀.neighborFinset y).powersetCard t) := by
    intro S hS
    rcases Finset.mem_sdiff.mp hS with ⟨hSp, hnotG⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSWx, hSc⟩
    have hnotSub : ¬(blockOf J₀ T S ⊆ insert x₀ (codegNbrs J₀ T' x₀)) := fun h =>
      hnotG (Finset.mem_filter.mpr ⟨hSp, h⟩)
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨y, hyB, hynot⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨z₀, hz₀S⟩
    have hz₀x₀ : J₀.Adj z₀ x₀ := (Finset.mem_filter.mp (hSWx hz₀S)).2
    have hz₀y : J₀.Adj z₀ y := (Finset.mem_filter.mp hyB).2 z₀ hz₀S
    have hy2 : y ∈ TwoHop := Finset.mem_biUnion.mpr ⟨z₀,
      (SimpleGraph.mem_neighborFinset J₀ x₀ z₀).mpr hz₀x₀.symm,
      (SimpleGraph.mem_neighborFinset J₀ z₀ y).mpr hz₀y⟩
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hynot⟩,
      Finset.mem_powersetCard.mpr ⟨fun z hz => Finset.mem_inter.mpr ⟨hSWx hz,
        (SimpleGraph.mem_neighborFinset J₀ y z).mpr ((Finset.mem_filter.mp hyB).2 z hz).symm⟩, hSc⟩⟩
  have hWx_ch_pos : (0 : ℝ) < (Wx.card.choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht_le_Wx)
  have hbad_card : (((Wx.powersetCard t) \ GoodS).card : ℝ) ≤
      (1 / 2 : ℝ) * (Wx.card.choose t : ℝ) := by
    have hnat : ((Wx.powersetCard t) \ GoodS).card ≤
        ∑ y ∈ BadY, (Wx ∩ J₀.neighborFinset y).card.choose t := by
      calc ((Wx.powersetCard t) \ GoodS).card
          ≤ (BadY.biUnion (fun y => (Wx ∩ J₀.neighborFinset y).powersetCard t)).card :=
            Finset.card_le_card hbad_cov
        _ ≤ ∑ y ∈ BadY, ((Wx ∩ J₀.neighborFinset y).powersetCard t).card := Finset.card_biUnion_le
        _ = ∑ y ∈ BadY, (Wx ∩ J₀.neighborFinset y).card.choose t := by
            simp [Finset.card_powersetCard]
    have hr : (((Wx.powersetCard t) \ GoodS).card : ℝ) ≤
        ∑ y ∈ BadY, ((Wx ∩ J₀.neighborFinset y).card.choose t : ℝ) := by exact_mod_cast hnat
    have hterm : ∀ y ∈ BadY,
        ((Wx ∩ J₀.neighborFinset y).card.choose t : ℝ) ≤
          (4 * T' / T) ^ t * (Wx.card.choose t : ℝ) := by
      intro y hy
      have hynot := (Finset.mem_sdiff.mp hy).2
      have hyne : y ≠ x₀ := fun h => by subst h; exact hynot (Finset.mem_insert_self y _)
      have hynotC : y ∉ codegNbrs J₀ T' x₀ := fun h => hynot (Finset.mem_insert_of_mem h)
      have hcodeg_le : ((J₀.neighborFinset x₀ ∩ J₀.neighborFinset y).card : ℝ) ≤ T' := by
        by_contra hgt
        push Not at hgt
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ _⟩, hgt⟩)
      have hsub_cn : Wx ∩ J₀.neighborFinset y ⊆ J₀.neighborFinset x₀ ∩ J₀.neighborFinset y := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzWx, hzy⟩
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset J₀ x₀ z).mpr (Finset.mem_filter.mp hzWx).2.symm, hzy⟩
      have ha_le_T' : ((Wx ∩ J₀.neighborFinset y).card : ℝ) ≤ T' :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_cn)).trans hcodeg_le
      have hrat := choose_ratio_le_pow' (a := (Wx ∩ J₀.neighborFinset y).card)
        (m := Wx.card) (s := t) (Finset.card_le_card Finset.inter_subset_left) ht_le_Wx
      have hdiv_le : ((Wx ∩ J₀.neighborFinset y).card : ℝ) / (Wx.card : ℝ) ≤ 4 * T' / T := by
        have hWxpos : (0 : ℝ) < (Wx.card : ℝ) := by linarith
        have h1 : ((Wx ∩ J₀.neighborFinset y).card : ℝ) / (Wx.card : ℝ) ≤ T' / (T / 4) :=
          div_le_div₀ hT'0 ha_le_T' (by linarith) hx₀_deg
        have h2 : T' / (T / 4) = 4 * T' / T := by ring
        linarith
      have hpow : (((Wx ∩ J₀.neighborFinset y).card : ℝ) / (Wx.card : ℝ)) ^ t ≤ (4 * T' / T) ^ t :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hdiv_le t
      have hmul := mul_le_mul_of_nonneg_right (hrat.trans hpow) hWx_ch_pos.le
      rwa [div_mul_cancel₀ _ hWx_ch_pos.ne'] at hmul
    have hBadY_le : (BadY.card : ℝ) ≤ (D : ℝ) ^ 2 := by
      have h1 : BadY.card ≤ D * D := (Finset.card_le_card Finset.sdiff_subset).trans hTwoHop_le
      have h2 : (BadY.card : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [sq] using h2
    calc (((Wx.powersetCard t) \ GoodS).card : ℝ)
        ≤ ∑ y ∈ BadY, ((Wx ∩ J₀.neighborFinset y).card.choose t : ℝ) := hr
      _ ≤ ∑ _y ∈ BadY, ((4 * T' / T) ^ t * (Wx.card.choose t : ℝ)) := Finset.sum_le_sum hterm
      _ = (BadY.card : ℝ) * ((4 * T' / T) ^ t * (Wx.card.choose t : ℝ)) := by simp
      _ ≤ ((D : ℝ) ^ 2) * ((4 * T' / T) ^ t * (Wx.card.choose t : ℝ)) :=
          mul_le_mul_of_nonneg_right hBadY_le (by positivity)
      _ = (((D : ℝ) ^ 2) * (4 * T' / T) ^ t) * (Wx.card.choose t : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * (Wx.card.choose t : ℝ) :=
          mul_le_mul_of_nonneg_right hbad_frac hWx_ch_pos.le
  have hGood_card : (1 / 2 : ℝ) * (Wx.card.choose t : ℝ) ≤ (GoodS.card : ℝ) := by
    have hadd : ((Wx.powersetCard t) \ GoodS).card + GoodS.card = Wx.card.choose t := by
      have h1 := Finset.card_sdiff_add_card_inter (Wx.powersetCard t) GoodS
      have h2 : (Wx.powersetCard t) ∩ GoodS = GoodS :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [h2, Finset.card_powersetCard] at h1; exact h1
    have hadd_r : (((Wx.powersetCard t) \ GoodS).card : ℝ) + (GoodS.card : ℝ) =
        (Wx.card.choose t : ℝ) := by exact_mod_cast hadd
    linarith
  have hWx_choose_ge : (T / 8) ^ t / (t.factorial : ℝ) ≤ (Wx.card.choose t : ℝ) := by
    refine le_trans ?_ (choose_ge_pow_div_factorial (m := Wx.card) (t := t))
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ t
    have hsub : ((Wx.card - t : ℕ) : ℝ) = (Wx.card : ℝ) - (t : ℝ) :=
      Nat.cast_sub ht_le_Wx
    rw [hsub]; linarith
  -- Package GoodS as a Finset of Var0 J₀ T t q
  have hGood_var : ∀ S ∈ GoodS, S.card = t ∧ 1 ≤ (blockOf J₀ T S).card ∧
      (blockOf J₀ T S).card ≤ q := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hBsub⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSWx, hSc⟩
    have hx₀B : x₀ ∈ blockOf J₀ T S := Finset.mem_filter.mpr
      ⟨hLX (hYL hx₀Y), fun z hz => (Finset.mem_filter.mp (hSWx hz)).2⟩
    have hB1 : 1 ≤ (blockOf J₀ T S).card := Finset.card_pos.mpr ⟨x₀, hx₀B⟩
    have hBq : (blockOf J₀ T S).card ≤ q := by
      have h1 := (Finset.card_le_card hBsub).trans (Finset.card_insert_le x₀ _)
      have h2 := hcodeg x₀
      omega
    exact ⟨hSc, hB1, hBq⟩
  let Elig : Finset (Var0 J₀ T t q) := Finset.univ.filter (fun S => S.1 ∈ GoodS)
  have hElig_card : Elig.card = GoodS.card := by
    refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
    · intro S hS; exact (Finset.mem_filter.mp hS).2
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro S hS; exact ⟨⟨S, hGood_var S hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  refine ⟨Elig, ?_, ?_⟩
  · rw [hElig_card]
    have hcalc : (1 / (2 * (t.factorial : ℝ) * (8 : ℝ) ^ t)) * T ^ t =
        (1 / 2 : ℝ) * ((T / 8) ^ t / (t.factorial : ℝ)) := by
      rw [div_pow]; ring
    rw [hcalc]
    exact (mul_le_mul_of_nonneg_left hWx_choose_ge (by norm_num)).trans hGood_card
  · intro S hS
    have hSGood : S.1 ∈ GoodS := (Finset.mem_filter.mp hS).2
    have hSWx : S.1 ⊆ Wx := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSGood).1).1
    have hSW : S.1 ⊆ W := hSWx.trans (Finset.filter_subset _ _)
    constructor
    · intro hYs y hy
      exact Finset.mem_filter.mpr ⟨hLX (hYL hy), fun z hz => hWsmall hYs z (hSW hz) y hy⟩
    · intro hYs
      have hsub : Y \ blockOf J₀ T S.1 ⊆
          S.1.biUnion (fun z => Y.filter (fun y => ¬J₀.Adj z y)) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyY, hynotB⟩
        have hyX : y ∈ highDegVerts J₀ T := hLX (hYL hyY)
        have hnotall : ¬(∀ z ∈ S.1, J₀.Adj z y) := fun h =>
          hynotB (Finset.mem_filter.mpr ⟨hyX, h⟩)
        push Not at hnotall
        rcases hnotall with ⟨z, hzS, hnotadj⟩
        exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨hyY, hnotadj⟩⟩
      have hnat : (Y \ blockOf J₀ T S.1).card ≤
          ∑ z ∈ S.1, (Y.filter (fun y => ¬J₀.Adj z y)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hr : ((Y \ blockOf J₀ T S.1).card : ℝ) ≤
          ∑ z ∈ S.1, ((Y.filter (fun y => ¬J₀.Adj z y)).card : ℝ) := by exact_mod_cast hnat
      refine hr.trans ?_
      calc ∑ z ∈ S.1, ((Y.filter (fun y => ¬J₀.Adj z y)).card : ℝ)
          ≤ ∑ _z ∈ S.1, (ϑ * (Y.card : ℝ)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hcomp := Finset.card_filter_add_card_filter_not (s := Y) (J₀.Adj z)
            have hcr : ((Y.filter (J₀.Adj z)).card : ℝ) +
                ((Y.filter (fun y => ¬J₀.Adj z y)).card : ℝ) = (Y.card : ℝ) := by
              exact_mod_cast hcomp
            have hge := hWlarge hYs z (hSW hz)
            linarith
        _ = (t : ℝ) * ϑ * (Y.card : ℝ) := by
            rw [Finset.sum_const, S.2.1, nsmul_eq_mul]; ring

open Classical in
/-- Multi-round covering probability: after `h` independent rounds of marking `Var0` variables at
rate `p₂`, every non-ignored nonsingleton candidate list `L` of size `≤ ℓ₁` is completely covered
with probability at least `p_step ^ h`. -/
private lemma prob_list_covered_ge {N D s t q h ℓ₁ : ℕ}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    {T T' p₂ : ℝ} (hDpos : 0 < D) (hs2 : 2 ≤ s) (ht1 : 1 ≤ t) (hh1 : 1 ≤ h)
    (hTpos : 0 < T) (hT_big : 8 * (t : ℝ) ≤ T) (hT'0 : 0 ≤ T')
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hdeg : ∀ w : Fin N, J₀.degree w ≤ D)
    (hcodeg : ∀ x : Fin N, (codegNbrs J₀ T' x).card < q)
    (hbad_frac : ((D : ℝ) ^ 2) * (4 * T' / T) ^ t ≤ 1 / 2)
    (hϑ_nn : 0 ≤ Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ))
    (hϑ_small : Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hshrink : ((t : ℝ) * (Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ))) ^ (h - 1) *
      (ℓ₁ : ℝ) ≤ (s : ℝ))
    {L : Finset (Fin N)} (hL2 : 2 ≤ L.card) (hLℓ₁ : L.card ≤ ℓ₁)
    (hLgood : ∀ W ⊆ L, 2 ≤ W.card → W.card ≤ s → T < ((commonNbrs J₀ W).card : ℝ)) :
    let P₂ := bernoulliDist (fun _ : Fin h × Var0 J₀ T t q => p₂) (fun _ => hp₂0) (fun _ => hp₂1)
    let c_t : ℝ := 1 / (2 * (t.factorial : ℝ) * (8 : ℝ) ^ t)
    let p_step : ℝ := (1 / 2 : ℝ) * min 1 (p₂ * (c_t * T ^ t))
    p_step ^ h ≤ prob P₂ (fun ω =>
      ∀ y ∈ L, ∃ (j : Fin h) (S : Var0 J₀ T t q), ω (j, S) = true ∧ y ∈ blockOf J₀ T S.1) := by
  intro P₂ c_t p_step
  let ϑ : ℝ := Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ)
  have hpstep0 : 0 ≤ p_step := by positivity
  have hpstep1 : p_step ≤ 1 := by
    dsimp only [p_step]
    have : min 1 (p₂ * (c_t * T ^ t)) ≤ 1 := min_le_left _ _
    linarith
  let Uncov : (Fin h × Var0 J₀ T t q → Bool) → ℕ → Finset (Fin N) := fun ω r =>
    L.filter (fun y => ∀ (j : Fin h) (S : Var0 J₀ T t q),
      j.1 < r → ω (j, S) = true → y ∉ blockOf J₀ T S.1)
  let Pref : ℕ → Finset (Fin h × Var0 J₀ T t q) := fun r =>
    Finset.univ.filter (fun c => c.1.1 < r)
  have hUncov_dep : ∀ r ω₁ ω₂, (∀ c ∈ Pref r, ω₁ c = ω₂ c) → Uncov ω₁ r = Uncov ω₂ r := by
    intro r ω₁ ω₂ h
    ext y; simp only [Uncov, Finset.mem_filter]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun S =>
      forall_congr' fun hj => ?_
    rw [h (j, S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)]
  -- Helper: probability of hitting at least one variable of `Elig` in round `r` is ≥ p_step
  have hhit_round : ∀ (r : Fin h) (Elig : Finset (Var0 J₀ T t q)),
      c_t * T ^ t ≤ (Elig.card : ℝ) →
      p_step ≤ prob P₂ (fun ω => ∃ S ∈ Elig, ω (r, S) = true) := by
    intro r Elig hElig_ge
    let Coord : Finset (Fin h × Var0 J₀ T t q) := Elig.image (fun S => (r, S))
    have hCoord_card : Coord.card = Elig.card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    have hnone_eq : prob P₂ (fun ω => ¬∃ S ∈ Elig, ω (r, S) = true) =
        ∏ _c ∈ Coord, (1 - p₂) := by
      have hba := prob_bernoulli_all_false (fun _ : Fin h × Var0 J₀ T t q => p₂)
        (fun _ => hp₂0) (fun _ => hp₂1) Coord
      refine (prob_eq_of_iff P₂ fun ω => ?_).trans hba
      simp only [Coord, Finset.mem_image, not_exists, not_and]
      constructor
      · rintro h c ⟨S, hSE, rfl⟩
        have hne := h S hSE; cases hc : ω (r, S) <;> simp_all
      · intro h S hSE ht
        have hf := h (r, S) ⟨S, hSE, rfl⟩; simp [ht] at hf
    have hnone_le : prob P₂ (fun ω => ¬∃ S ∈ Elig, ω (r, S) = true) ≤
        Real.exp (-(p₂ * (c_t * T ^ t))) := by
      rw [hnone_eq]
      have h1 : ∏ _c ∈ Coord, (1 - p₂) ≤ ∏ _c ∈ Coord, Real.exp (-p₂) :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun _ _ => one_sub_le_exp_neg p₂)
      have h2 : ∏ _c ∈ Coord, Real.exp (-p₂) = Real.exp (-(p₂ * (Elig.card : ℝ))) := by
        rw [Finset.prod_const, hCoord_card, ← Real.exp_nat_mul]; congr 1; ring
      refine h1.trans (h2.le.trans (Real.exp_le_exp.mpr ?_))
      have := mul_le_mul_of_nonneg_left hElig_ge hp₂0
      linarith
    have hcompl := prob_compl P₂ (fun ω => ∃ S ∈ Elig, ω (r, S) = true)
    have hhalf := one_sub_exp_neg_ge_half_min (z := p₂ * (c_t * T ^ t)) (by positivity)
    dsimp only [p_step]; linarith
  -- Induction for rounds 0 ≤ r ≤ h - 1: |Uncov ω r| ≤ (t * ϑ)^r * |L|
  have hind : ∀ r : ℕ, r ≤ h - 1 →
      p_step ^ r ≤ prob P₂ (fun ω =>
        ((Uncov ω r).card : ℝ) ≤ ((t : ℝ) * ϑ) ^ r * (L.card : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hfull : prob P₂
          (fun ω => ((Uncov ω 0).card : ℝ) ≤ ((t : ℝ) * ϑ) ^ 0 * (L.card : ℝ)) = 1 := by
        have h1 : prob P₂ (fun _ => True) = 1 := by
          unfold prob; simp [sum_prodWeight_eq_one]
        exact (prob_eq_of_iff P₂ fun ω => by
          simp only [pow_zero, one_mul, iff_true]
          exact_mod_cast Finset.card_filter_le L _).trans h1
      rw [pow_zero, hfull]
    | succ r ih =>
      intro hr
      have hr_lt : r < h := by omega
      let E_pre : (Fin h × Var0 J₀ T t q → Bool) → Prop := fun ω =>
        ((Uncov ω r).card : ℝ) ≤ ((t : ℝ) * ϑ) ^ r * (L.card : ℝ)
      let E_post : (Fin h × Var0 J₀ T t q → Bool) → Prop := fun ω =>
        ((Uncov ω (r + 1)).card : ℝ) ≤ ((t : ℝ) * ϑ) ^ (r + 1) * (L.card : ℝ)
      have hdep_pre : DependsOn (Pref r) E_pre := fun ω₁ ω₂ heq => by
        dsimp only [E_pre]; rw [hUncov_dep r ω₁ ω₂ heq]
      have hslice : ∀ ω₀, E_pre ω₀ →
          p_step ≤ prob P₂ (fun ω => E_post (fun c => if c ∈ Pref r then ω₀ c else ω c)) := by
        intro ω₀ hpre₀
        let Y := Uncov ω₀ r
        by_cases hYne : Y.Nonempty
        · rcases exists_eligible_t_sets J₀ hDpos hs2 ht1 hTpos hT_big hT'0 hdeg hcodeg
            hbad_frac hϑ_small hL2 hLgood (Finset.filter_subset _ _) hYne with
            ⟨Elig, hElig_card, hElig_cov⟩
          refine (hhit_round ⟨r, hr_lt⟩ Elig hElig_card).trans (prob_mono P₂ fun ω hhit => ?_)
          rcases hhit with ⟨S, hSE, htrue⟩
          let ω' : Fin h × Var0 J₀ T t q → Bool := fun c => if c ∈ Pref r then ω₀ c else ω c
          have hsub : Uncov ω' (r + 1) ⊆ Y \ blockOf J₀ T S.1 := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyL, hnotcov⟩
            have hyY : y ∈ Y := Finset.mem_filter.mpr ⟨hyL, fun j S' hj h1 => by
              have hmem : (j, S') ∈ Pref r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
              have h1' : ω' (j, S') = true := by simp [ω', hmem, h1]
              exact hnotcov j S' (by omega) h1'⟩
            have hnotr : (⟨r, hr_lt⟩, S) ∉ Pref r := by simp [Pref]
            have h1' : ω' (⟨r, hr_lt⟩, S) = true := by simp [ω', hnotr, htrue]
            exact Finset.mem_sdiff.mpr ⟨hyY, hnotcov ⟨r, hr_lt⟩ S (Nat.lt_succ_self r) h1'⟩
          have hle_diff : ((Uncov ω' (r + 1)).card : ℝ) ≤ ((Y \ blockOf J₀ T S.1).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          by_cases hYs : Y.card ≤ s
          · have hemp : Y \ blockOf J₀ T S.1 = ∅ :=
              Finset.sdiff_eq_empty_iff_subset.mpr ((hElig_cov S hSE).1 hYs)
            rw [hemp, Finset.card_empty, Nat.cast_zero] at hle_diff
            exact hle_diff.trans (by positivity)
          · push Not at hYs
            have hshr := (hElig_cov S hSE).2 hYs
            have hmul : (t : ℝ) * ϑ * (Y.card : ℝ) ≤ ((t : ℝ) * ϑ) ^ (r + 1) * (L.card : ℝ) := by
              rw [pow_succ']
              have hnn : 0 ≤ (t : ℝ) * ϑ := by positivity
              have := mul_le_mul_of_nonneg_left hpre₀ hnn
              linarith
            exact hle_diff.trans (hshr.trans hmul)
        · rw [Finset.not_nonempty_iff_eq_empty] at hYne
          have h1 : prob P₂ (fun ω => E_post (fun c => if c ∈ Pref r then ω₀ c else ω c)) = 1 := by
            have hall : ∀ ω : Fin h × Var0 J₀ T t q → Bool,
                E_post (fun c => if c ∈ Pref r then ω₀ c else ω c) := fun ω => by
              let ω' : Fin h × Var0 J₀ T t q → Bool := fun c => if c ∈ Pref r then ω₀ c else ω c
              have hsub : Uncov ω' (r + 1) ⊆ Y := by
                intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hyL, hnotcov⟩
                exact Finset.mem_filter.mpr ⟨hyL, fun j S' hj h1 => by
                  have hmem : (j, S') ∈ Pref r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
                  exact hnotcov j S' (by omega) (by simp [ω', hmem, h1])⟩
              rw [hYne, Finset.subset_empty] at hsub
              dsimp only [E_post]; rw [hsub, Finset.card_empty, Nat.cast_zero]; positivity
            have htrue : prob P₂ (fun _ => True) = 1 := by
              unfold prob; simp [sum_prodWeight_eq_one]
            exact (prob_eq_of_iff P₂ fun ω => iff_true_intro (hall ω)).trans htrue
          linarith
      have hcond := prob_cond_slice_ge P₂ (Pref r) E_pre E_post hdep_pre hslice
      have hmono : prob P₂ (fun ω => E_pre ω ∧ E_post ω) ≤ prob P₂ E_post :=
        prob_mono P₂ fun _ h => h.2
      have hih := ih (by omega)
      calc p_step ^ (r + 1)
          = p_step * p_step ^ r := by rw [pow_succ']
        _ ≤ p_step * prob P₂ E_pre := mul_le_mul_of_nonneg_left hih hpstep0
        _ ≤ prob P₂ (fun ω => E_pre ω ∧ E_post ω) := hcond
        _ ≤ prob P₂ E_post := hmono
  -- Final round r = h - 1: Y.card ≤ s, so one hit covers all of Y
  have hpre_fin := hind (h - 1) le_rfl
  let E_pre_f : (Fin h × Var0 J₀ T t q → Bool) → Prop := fun ω =>
    ((Uncov ω (h - 1)).card : ℝ) ≤ ((t : ℝ) * ϑ) ^ (h - 1) * (L.card : ℝ)
  let E_fin : (Fin h × Var0 J₀ T t q → Bool) → Prop := fun ω =>
    ∀ y ∈ L, ∃ (j : Fin h) (S : Var0 J₀ T t q), ω (j, S) = true ∧ y ∈ blockOf J₀ T S.1
  have hdep_f : DependsOn (Pref (h - 1)) E_pre_f := fun ω₁ ω₂ heq => by
    dsimp only [E_pre_f]; rw [hUncov_dep (h - 1) ω₁ ω₂ heq]
  have hslice_f : ∀ ω₀, E_pre_f ω₀ →
      p_step ≤ prob P₂ (fun ω => E_fin (fun c => if c ∈ Pref (h - 1) then ω₀ c else ω c)) := by
    intro ω₀ hpre₀
    let Y := Uncov ω₀ (h - 1)
    have hYs : Y.card ≤ s := by
      have h1 : (Y.card : ℝ) ≤ ((t : ℝ) * ϑ) ^ (h - 1) * (ℓ₁ : ℝ) :=
        hpre₀.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLℓ₁) (by positivity))
      exact_mod_cast (h1.trans hshrink)
    by_cases hYne : Y.Nonempty
    · rcases exists_eligible_t_sets J₀ hDpos hs2 ht1 hTpos hT_big hT'0 hdeg hcodeg
        hbad_frac hϑ_small hL2 hLgood (Finset.filter_subset _ _) hYne with
        ⟨Elig, hElig_card, hElig_cov⟩
      refine (hhit_round ⟨h - 1, by omega⟩ Elig hElig_card).trans (prob_mono P₂ fun ω hhit => ?_)
      rcases hhit with ⟨S, hSE, htrue⟩
      intro y hyL
      by_cases hyY : y ∈ Y
      · have hnotr : (⟨h - 1, by omega⟩, S) ∉ Pref (h - 1) := by simp [Pref]
        refine ⟨⟨h - 1, by omega⟩, S, by simp [hnotr, htrue], (hElig_cov S hSE).1 hYs hyY⟩
      · have hnot := Finset.mem_filter.not.mp hyY
        simp only [hyL, true_and, not_forall] at hnot
        rcases hnot with ⟨j, S', hj, h1, hmem⟩
        push Not at hmem
        have hpref : (j, S') ∈ Pref (h - 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact ⟨j, S', by simp [hpref, h1], hmem⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      have hall : ∀ ω : Fin h × Var0 J₀ T t q → Bool,
          E_fin (fun c => if c ∈ Pref (h - 1) then ω₀ c else ω c) := fun ω y hyL => by
        have hnot : y ∉ Y := by rw [hYne]; exact Finset.notMem_empty y
        have hnot' := Finset.mem_filter.not.mp hnot
        simp only [hyL, true_and, not_forall] at hnot'
        rcases hnot' with ⟨j, S', hj, h1, hmem⟩
        push Not at hmem
        have hpref : (j, S') ∈ Pref (h - 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact ⟨j, S', by simp [hpref, h1], hmem⟩
      have htrue : prob P₂ (fun _ => True) = 1 := by
        unfold prob; simp [sum_prodWeight_eq_one]
      have h1 : prob P₂ (fun ω => E_fin (fun c => if c ∈ Pref (h - 1) then ω₀ c else ω c)) = 1 :=
        (prob_eq_of_iff P₂ fun ω => iff_true_intro (hall ω)).trans htrue
      linarith
  have hcond_f := prob_cond_slice_ge P₂ (Pref (h - 1)) E_pre_f E_fin hdep_f hslice_f
  have hmono_f : prob P₂ (fun ω => E_pre_f ω ∧ E_fin ω) ≤ prob P₂ E_fin :=
    prob_mono P₂ fun _ h => h.2
  have hpow_eq : p_step ^ h = p_step * p_step ^ (h - 1) := by
    have : h = (h - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  calc p_step ^ h
      = p_step * p_step ^ (h - 1) := hpow_eq
    _ ≤ p_step * prob P₂ E_pre_f := mul_le_mul_of_nonneg_left hpre_fin hpstep0
    _ ≤ prob P₂ (fun ω => E_pre_f ω ∧ E_fin ω) := hcond_f
    _ ≤ prob P₂ E_fin := hmono_f

open Classical in
/-- Non-ignored nonsingleton roles of a seed configuration `σ`. -/
private noncomputable def NonIgnNonSing {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    [DecidableRel F.Adj] {J₁ : SimpleGraph (Fin N)}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] (s : ℕ) (ε T : ℝ)
    (σ : SeedConfig F J₁ m_seed) : Finset (Fin k) :=
  Finset.univ.filter (fun v : Fin k =>
    2 ≤ (σ.rawList J₀ ε v).card ∧
    ∀ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card → W.card ≤ s → T < ((commonNbrs J₀ W).card : ℝ))

open Classical in
/-- Family-2 eligibility of a seed configuration `σ`: all candidate lists have size `< ℓ₁`, and
there is a matching `(M, f)` of at least `a / (16 Δ)` non-ignored nonsingleton roles into their
candidate lists. -/
private def IsFam2Eligible {k N m_seed : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj]
    (s ℓ₁ a Δ : ℕ) (ε T : ℝ) (σ : SeedConfig F J₁ m_seed) : Prop :=
  (∀ v : Fin k, (σ.rawList J₀ ε v).card < ℓ₁) ∧
  ∃ (M : Finset (Fin k)) (f : Fin k → Fin N),
    M ⊆ NonIgnNonSing J₀ s ε T σ ∧
    Set.InjOn f M ∧
    (∀ v ∈ M, f v ∈ σ.rawList J₀ ε v) ∧
    (a : ℝ) / (16 * (Δ : ℝ)) ≤ (M.card : ℝ)

open Classical in
/-- Family 2 (Common-neighborhood intersection covering LLL): produces an outcome
`ω₂ : Fin h × Var0 J₀ T t q → Bool` avoiding all Family-2 red events (every eligible `σ` has
strictly more than `u` matched non-ignored nonsingleton roles completely covered) while keeping
total marked target capacity `∑_{(j, S) marked} Δ * |B_S| ≤ 4 * h * Δ * p₂ * (2|E(J)|/T) * D^t`. -/
private lemma exists_family2_coloring {k N a D Δ ℓ₁ s t q h u m_seed : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hJ₀J : J₀ ≤ J) (hDpos : 0 < D) (hΔpos : 0 < Δ)
    (hDF : ∀ v : Fin k, F.degree v ≤ D)
    (hDJ₀ : ∀ w : Fin N, J₀.degree w ≤ D) (hDJ₁ : ∀ w : Fin N, J₁.degree w ≤ D)
    (hs2 : 2 ≤ s) (ht1 : 1 ≤ t) (hq1 : 1 ≤ q) (hh1 : 1 ≤ h)
    {ε T T' p₂ β : ℝ} (hε : ε < 1 / 4)
    (hTpos : 0 < T) (hT_big : 8 * (t : ℝ) ≤ T) (hT'0 : 0 ≤ T') (hT'leT : T' ≤ T)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hβ0 : 0 ≤ β)
    (hcodeg : ∀ x : Fin N, (codegNbrs J₀ T' x).card < q)
    (hbad_frac : ((D : ℝ) ^ 2) * (4 * T' / T) ^ t ≤ 1 / 2)
    (hϑ_nn : 0 ≤ Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ))
    (hϑ_small : Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hshrink : ((t : ℝ) * (Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ))) ^ (h - 1) *
      (ℓ₁ : ℝ) ≤ (s : ℝ))
    (hβ_le : ((1 / 2 : ℝ) * min 1
      (p₂ * ((1 / (2 * (t.factorial : ℝ) * (8 : ℝ) ^ t)) * T ^ t))) ^ h ≥ β)
    (hu_le : (u : ℝ) ≤ (β * (a : ℝ) / (16 * (Δ : ℝ))) / 2)
    (hlll₂ :
      let μ₀ : ℝ := β * (a : ℝ) / (16 * (Δ : ℝ))
      let x₂ : ℝ := Real.exp (-μ₀ / (16 * ((q * q : ℕ) : ℝ)))
      let R_var : ℕ := q * ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed))
      let S_sz : ℕ := k * (h * ℓ₁ * D ^ t)
      x₂ ≤ 1 / 2 ∧
      (R_var : ℝ) * x₂ ≤ 1 / 4 ∧
      Real.exp (-μ₀ / (8 * ((q * q : ℕ) : ℝ))) ≤
        x₂ * Real.exp (-2 * ((S_sz * R_var : ℕ) : ℝ) * x₂)) :
    ∃ ω₂ : Fin h × Var0 J₀ T t q → Bool,
      (∀ σ : SeedConfig F J₁ m_seed,
        IsFam2Eligible F J₀ J₁ s ℓ₁ a Δ ε T σ →
        ∃ M : Finset (Fin k), M ⊆ NonIgnNonSing J₀ s ε T σ ∧
          u < (M.filter (fun v => ∀ y ∈ σ.rawList J₀ ε v,
            ∃ (j : Fin h) (S : Var0 J₀ T t q),
              ω₂ (j, S) = true ∧ y ∈ blockOf J₀ T S.1)).card) ∧
      (∑ c : Fin h × Var0 J₀ T t q,
        if ω₂ c = true then (Δ : ℝ) * ((blockOf J₀ T c.2.1).card : ℝ) else 0) ≤
        2 * (h : ℝ) * (Δ : ℝ) * p₂ * ((2 * (J.edgeFinset.card : ℝ) / T) * (D : ℝ) ^ t) := by
  let ι₂ := Fin h × Var0 J₀ T t q
  let P₂ := bernoulliDist (fun _ : ι₂ => p₂) (fun _ => hp₂0) (fun _ => hp₂1)
  let κ₂ := { σ : SeedConfig F J₁ m_seed // IsFam2Eligible F J₀ J₁ s ℓ₁ a Δ ε T σ }
  let M_of : κ₂ → Finset (Fin k) := fun σ => σ.2.2.choose
  let f_of : κ₂ → Fin k → Fin N := fun σ => σ.2.2.choose_spec.choose
  have hMf_spec : ∀ σ : κ₂,
      M_of σ ⊆ NonIgnNonSing J₀ s ε T σ.1 ∧
      Set.InjOn (f_of σ) (M_of σ) ∧
      (∀ v ∈ M_of σ, f_of σ v ∈ σ.1.rawList J₀ ε v) ∧
      (a : ℝ) / (16 * (Δ : ℝ)) ≤ ((M_of σ).card : ℝ) := fun σ =>
    σ.2.2.choose_spec.choose_spec
  let Covered : Finset (Fin N) → (ι₂ → Bool) → Prop := fun L ω =>
    ∀ y ∈ L, ∃ (j : Fin h) (S : Var0 J₀ T t q), ω (j, S) = true ∧ y ∈ blockOf J₀ T S.1
  let SuppList : Finset (Fin N) → Finset ι₂ := fun L =>
    Finset.univ.filter (fun c : ι₂ => (L ∩ blockOf J₀ T c.2.1).Nonempty)
  have hSupp_dep : ∀ L : Finset (Fin N), DependsOn (SuppList L) (Covered L) := by
    intro L ω₁ ω₂ h
    apply propext
    refine forall_congr' fun y => imp_congr_right fun hyL =>
      exists_congr fun j => exists_congr fun S => and_congr_left fun hyB => ?_
    have hmem : (j, S) ∈ SuppList L :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, Finset.mem_inter.mpr ⟨hyL, hyB⟩⟩⟩
    rw [h (j, S) hmem]
  have hSupp_card : ∀ L : Finset (Fin N), (SuppList L).card ≤ h * L.card * D ^ t := by
    intro L
    have hsub : SuppList L ⊆
        (Finset.univ : Finset (Fin h)) ×ˢ
          (L.biUnion (fun y =>
            Finset.univ.filter (fun S : Var0 J₀ T t q => y ∈ blockOf J₀ T S.1))) := by
      rintro ⟨j, S⟩ hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨y, hy⟩
      rcases Finset.mem_inter.mp hy with ⟨hyL, hyB⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨y, hyL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩⟩⟩
    calc (SuppList L).card
        ≤ ((Finset.univ : Finset (Fin h)) ×ˢ
            (L.biUnion (fun y => Finset.univ.filter
              (fun S : Var0 J₀ T t q => y ∈ blockOf J₀ T S.1)))).card := Finset.card_le_card hsub
      _ = h * (L.biUnion (fun y => Finset.univ.filter
            (fun S : Var0 J₀ T t q => y ∈ blockOf J₀ T S.1))).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ h * ∑ y ∈ L, (Finset.univ.filter (fun S : Var0 J₀ T t q => y ∈ blockOf J₀ T S.1)).card :=
          Nat.mul_le_mul_left h Finset.card_biUnion_le
      _ ≤ h * ∑ _y ∈ L, D ^ t :=
          Nat.mul_le_mul_left h (Finset.sum_le_sum fun y _ => card_var0_containing_le J₀ T hDJ₀ y)
      _ = h * L.card * D ^ t := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  -- Support S₂ σ and bad event A₂ σ
  let S₂ : κ₂ → Finset ι₂ := fun σ => (M_of σ).biUnion (fun v => SuppList (σ.1.rawList J₀ ε v))
  let A₂ : κ₂ → (ι₂ → Bool) → Prop := fun σ ω =>
    ((M_of σ).filter (fun v => Covered (σ.1.rawList J₀ ε v) ω)).card ≤ u
  have hdep₂ : ∀ σ : κ₂, DependsOn (S₂ σ) (A₂ σ) := by
    intro σ ω₁ ω₂ h
    dsimp only [A₂]
    congr 2
    ext v; simp only [Finset.mem_filter]
    refine and_congr_right fun hv => ?_
    have heq := hSupp_dep (σ.1.rawList J₀ ε v) ω₁ ω₂ fun c hc =>
      h c (Finset.mem_biUnion.mpr ⟨v, hv, hc⟩)
    exact eq_iff_iff.mp heq
  let μ₀ : ℝ := β * (a : ℝ) / (16 * (Δ : ℝ))
  let x₂ : ℝ := Real.exp (-μ₀ / (16 * ((q * q : ℕ) : ℝ)))
  let R_var : ℕ := q * ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed))
  let S_sz : ℕ := k * (h * ℓ₁ * D ^ t)
  have hx₂0 : ∀ _ : κ₂, 0 < x₂ := fun _ => Real.exp_pos _
  have hx₂1 : ∀ _ : κ₂, x₂ < 1 := fun _ => lt_of_le_of_lt hlll₂.1 (by norm_num)
  -- Per-event support size ≤ S_sz
  have hS₂_card : ∀ σ : κ₂, (S₂ σ).card ≤ S_sz := by
    intro σ
    calc (S₂ σ).card
        ≤ ∑ v ∈ M_of σ, (SuppList (σ.1.rawList J₀ ε v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ M_of σ, (h * ℓ₁ * D ^ t) := by
          refine Finset.sum_le_sum fun v _ => (hSupp_card _).trans ?_
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left h (σ.2.1 v).le)
      _ = (M_of σ).card * (h * ℓ₁ * D ^ t) := by simp
      _ ≤ k * (h * ℓ₁ * D ^ t) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  -- Per-coordinate event count ≤ R_var
  have hper_var : ∀ c : ι₂, (Finset.univ.filter (fun σ : κ₂ => c ∈ S₂ σ)).card ≤ R_var := by
    intro c
    let ByY : Fin N → Finset κ₂ := fun y =>
      Finset.univ.filter (fun σ : κ₂ => ∃ v : Fin k, y ∈ σ.1.rawList J₀ ε v)
    have hcov : Finset.univ.filter (fun σ : κ₂ => c ∈ S₂ σ) ⊆
        (blockOf J₀ T c.2.1).biUnion ByY := by
      intro σ hσ
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hσ).2 with ⟨v, _, hcv⟩
      rcases (Finset.mem_filter.mp hcv).2 with ⟨y, hy⟩
      rcases Finset.mem_inter.mp hy with ⟨hyL, hyB⟩
      exact Finset.mem_biUnion.mpr ⟨y, hyB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hyL⟩⟩
    have hByY_le : ∀ y : Fin N, (ByY y).card ≤ (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed) := by
      intro y
      have hinj : (ByY y).card ≤ (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
          ∃ v : Fin k, y ∈ σ.rawList J₀ ε v)).card := by
        refine Finset.card_le_card_of_injOn (fun σ : κ₂ => σ.1) ?_ ?_
        · intro σ hσ
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2⟩)
        · intro σ₁ _ σ₂ _ h; exact Subtype.ext h
      exact hinj.trans (card_seedConfig_listing_vertex_le F J₀ J₁ hDpos hDF hDJ₀ hDJ₁ hε y)
    calc (Finset.univ.filter (fun σ : κ₂ => c ∈ S₂ σ)).card
        ≤ ((blockOf J₀ T c.2.1).biUnion ByY).card := Finset.card_le_card hcov
      _ ≤ ∑ y ∈ blockOf J₀ T c.2.1, (ByY y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ blockOf J₀ T c.2.1, ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)) :=
          Finset.sum_le_sum fun y _ => hByY_le y
      _ = (blockOf J₀ T c.2.1).card * ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)) := by simp
      _ ≤ q * ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)) :=
          Nat.mul_le_mul_right _ c.2.2.2.2
  -- Probability bound for A₂ σ via read-(q^2) lower tail
  have hprob₂ : ∀ σ : κ₂, prob P₂ (A₂ σ) ≤ Real.exp (-μ₀ / (8 * ((q * q : ℕ) : ℝ))) := by
    intro σ
    rcases hMf_spec σ with ⟨hMsub, hfinj, hfin, hMcard⟩
    let X : { v : Fin k // v ∈ M_of σ } → (ι₂ → Bool) → ℝ := fun v ω =>
      if Covered (σ.1.rawList J₀ ε v.1) ω then 1 else 0
    have hX0 : ∀ v ω, 0 ≤ X v ω := fun _ _ => by dsimp only [X]; split_ifs <;> norm_num
    have hX1 : ∀ v ω, X v ω ≤ 1 := fun _ _ => by dsimp only [X]; split_ifs <;> norm_num
    let Sv : { v : Fin k // v ∈ M_of σ } → Finset ι₂ := fun v => SuppList (σ.1.rawList J₀ ε v.1)
    have hdepv : ∀ v, DependsOn (Sv v) (X v) := fun v ω₁ ω₂ h => by
      dsimp only [X]
      have heq := hSupp_dep (σ.1.rawList J₀ ε v.1) ω₁ ω₂ h
      simp only [heq]
    -- Read-(q*q) bound on Sv using clique property + injectivity of f_of σ
    have hread : ∀ c : ι₂, (Finset.univ.filter (fun v : { v // v ∈ M_of σ } => c ∈ Sv v)).card ≤
        q * q := by
      intro c
      let ByY : Fin N → Finset { v // v ∈ M_of σ } := fun y =>
        Finset.univ.filter (fun v => y ∈ σ.1.rawList J₀ ε v.1)
      have hcov : Finset.univ.filter (fun v : { v // v ∈ M_of σ } => c ∈ Sv v) ⊆
          (blockOf J₀ T c.2.1).biUnion ByY := by
        intro v hv
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2 with ⟨y, hy⟩
        rcases Finset.mem_inter.mp hy with ⟨hyL, hyB⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩⟩
      have hByY_le : ∀ y : Fin N, (ByY y).card ≤ q := by
        intro y
        have hle : (ByY y).card ≤ (insert y (codegNbrs J₀ T' y)).card := by
          refine Finset.card_le_card_of_injOn (fun v => f_of σ v.1) ?_ ?_
          · intro v hv
            have hyL : y ∈ σ.1.rawList J₀ ε v.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
            have hfvL : f_of σ v.1 ∈ σ.1.rawList J₀ ε v.1 := hfin v.1 v.2
            have hvNon := (Finset.mem_filter.mp (hMsub v.2)).2
            by_cases heq : f_of σ v.1 = y
            · dsimp only; rw [heq]; exact Finset.mem_coe.mpr (Finset.mem_insert_self y _)
            · have hWsub : ({y, f_of σ v.1} : Finset (Fin N)) ⊆ σ.1.rawList J₀ ε v.1 := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hyL
                · rw [Finset.mem_singleton.mp hz]; exact hfvL
              have hWcard : ({y, f_of σ v.1} : Finset (Fin N)).card = 2 :=
                Finset.card_pair (Ne.symm heq)
              have hcn := hvNon.2 {y, f_of σ v.1} hWsub (by omega) (by omega)
              have hset : commonNbrs J₀ {y, f_of σ v.1} =
                  J₀.neighborFinset y ∩ J₀.neighborFinset (f_of σ v.1) := by
                ext z
                simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter,
                  SimpleGraph.mem_neighborFinset]
                constructor
                · intro h; exact ⟨h y (Or.inl rfl), h (f_of σ v.1) (Or.inr rfl)⟩
                · rintro ⟨h1, h2⟩ z' (rfl | rfl)
                  · exact h1
                  · exact h2
              rw [hset] at hcn
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩, lt_of_le_of_lt hT'leT hcn⟩))
          · intro v₁ _ v₂ _ h; exact Subtype.ext (hfinj v₁.2 v₂.2 h)
        have h2 : (insert y (codegNbrs J₀ T' y)).card ≤ q :=
          (Finset.card_insert_le y _).trans (by have := hcodeg y; omega)
        exact hle.trans h2
      calc (Finset.univ.filter (fun v : { v // v ∈ M_of σ } => c ∈ Sv v)).card
          ≤ ((blockOf J₀ T c.2.1).biUnion ByY).card := Finset.card_le_card hcov
        _ ≤ ∑ y ∈ blockOf J₀ T c.2.1, (ByY y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ blockOf J₀ T c.2.1, q := Finset.sum_le_sum fun y _ => hByY_le y
        _ = (blockOf J₀ T c.2.1).card * q := by simp
        _ ≤ q * q := Nat.mul_le_mul_right q c.2.2.2.2
    have hrt := read_r_lower_tail P₂ (q * q) (by nlinarith) X hX0 hX1 Sv hdepv hread
    -- Mean μ = ∑ v, P(Covered L_v) ≥ β * |M_of σ| ≥ μ₀
    have hμ_ge : μ₀ ≤ ∑ v : { v // v ∈ M_of σ }, expect P₂ (X v) := by
      have hexp_ge : ∀ v : { v // v ∈ M_of σ }, β ≤ expect P₂ (X v) := fun v => by
        have hvNon := (Finset.mem_filter.mp (hMsub v.2)).2
        have hpv := prob_list_covered_ge J₀ hDpos hs2 ht1 hh1 hTpos hT_big hT'0 hp₂0 hp₂1
          hDJ₀ hcodeg hbad_frac hϑ_nn hϑ_small hshrink hvNon.1 (σ.2.1 v.1).le hvNon.2
        have hi : expect P₂ (X v) = prob P₂ (Covered (σ.1.rawList J₀ ε v.1)) :=
          expect_indicator_eq_prob P₂ _
        rw [hi]
        exact hβ_le.trans (hpv.trans (prob_eq_of_iff P₂ (fun _ => Iff.rfl)).le)
      calc μ₀
          = β * ((a : ℝ) / (16 * (Δ : ℝ))) := by dsimp only [μ₀]; ring
        _ ≤ β * ((M_of σ).card : ℝ) := mul_le_mul_of_nonneg_left hMcard hβ0
        _ = ∑ _v : { v // v ∈ M_of σ }, β := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : { v // v ∈ M_of σ }, expect P₂ (X v) := Finset.sum_le_sum fun v _ => hexp_ge v
    have hmono : prob P₂ (A₂ σ) ≤
        prob P₂ (fun ω => ∑ v : { v // v ∈ M_of σ }, X v ω ≤
          (∑ v : { v // v ∈ M_of σ }, expect P₂ (X v)) / 2) := by
      refine (prob_eq_of_iff P₂ (fun _ => Iff.rfl)).le.trans (prob_mono P₂ fun ω hω => ?_)
      have hsum_eq : ∑ v : { v // v ∈ M_of σ }, X v ω =
          (((M_of σ).filter (fun v => Covered (σ.1.rawList J₀ ε v) ω)).card : ℝ) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (M_of σ)
          (fun v => if Covered (σ.1.rawList J₀ ε v) ω then (1 : ℝ) else 0),
          Finset.sum_boole]
      rw [hsum_eq]
      have hω_r : (((M_of σ).filter
          (fun v => Covered (σ.1.rawList J₀ ε v) ω)).card : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast hω
      linarith
    refine hmono.trans (hrt.trans (Real.exp_le_exp.mpr ?_))
    have hq2_pos : (0 : ℝ) < 8 * ((q * q : ℕ) : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hq2_pos.le
  -- Verify LLL condition
  have hlll : ∀ σ : κ₂, prob P₂ (A₂ σ) ≤
      x₂ * ∏ τ ∈ Finset.univ.filter (fun τ : κ₂ => τ ≠ σ ∧ ¬Disjoint (S₂ σ) (S₂ τ)), (1 - x₂) := by
    intro σ
    let Nσ := Finset.univ.filter (fun τ : κ₂ => τ ≠ σ ∧ ¬Disjoint (S₂ σ) (S₂ τ))
    have hN_card : Nσ.card ≤ S_sz * R_var := by
      have hsub : Nσ ⊆ (S₂ σ).biUnion (fun c => Finset.univ.filter (fun τ : κ₂ => c ∈ S₂ τ)) := by
        intro τ hτ
        have hnd := (Finset.mem_filter.mp hτ).2.2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨c, hcσ, hcτ⟩
        exact Finset.mem_biUnion.mpr ⟨c, hcσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcτ⟩⟩
      calc Nσ.card
          ≤ ((S₂ σ).biUnion (fun c => Finset.univ.filter (fun τ : κ₂ => c ∈ S₂ τ))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c ∈ S₂ σ, (Finset.univ.filter (fun τ : κ₂ => c ∈ S₂ τ)).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ S₂ σ, R_var := Finset.sum_le_sum fun c _ => hper_var c
        _ = (S₂ σ).card * R_var := by simp
        _ ≤ S_sz * R_var := Nat.mul_le_mul_right R_var (hS₂_card σ)
    have hprod_ge : Real.exp (-2 * ((S_sz * R_var : ℕ) : ℝ) * x₂) ≤ ∏ _τ ∈ Nσ, (1 - x₂) := by
      have h1 : ∏ _τ ∈ Nσ, Real.exp (-2 * x₂) ≤ ∏ _τ ∈ Nσ, (1 - x₂) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun _ _ => exp_neg_two_mul_le_one_sub (hx₂0 σ).le hlll₂.1)
      have h2 : ∏ _τ ∈ Nσ, Real.exp (-2 * x₂) = Real.exp (-2 * (Nσ.card : ℝ) * x₂) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      have hNr : (Nσ.card : ℝ) ≤ ((S_sz * R_var : ℕ) : ℝ) := by exact_mod_cast hN_card
      have h3 : Real.exp (-2 * ((S_sz * R_var : ℕ) : ℝ) * x₂) ≤
          Real.exp (-2 * (Nσ.card : ℝ) * x₂) :=
        Real.exp_le_exp.mpr (by nlinarith [hx₂0 σ])
      linarith [h1, h2, h3]
    exact (hprob₂ σ).trans (hlll₂.2.2.trans (mul_le_mul_of_nonneg_left hprod_ge (hx₂0 σ).le))
  -- Apply cond_lll_exists_le with cost₂ c = Δ * |B_{c.2}|
  let cost₂ : ι₂ → ℝ := fun c => (Δ : ℝ) * ((blockOf J₀ T c.2.1).card : ℝ)
  have hBdep₂ : ∀ c ∈ (Finset.univ : Finset ι₂),
      DependsOn {c} (fun ω : ι₂ → Bool => ω c = true) :=
    fun c _ ω₁ ω₂ h => by dsimp only; rw [h c (Finset.mem_singleton_self c)]
  obtain ⟨ω₂, havoid₂, hcost₂⟩ := cond_lll_exists_le P₂ A₂ S₂ hdep₂
    (fun _ => x₂) hx₂0 hx₂1 hlll
    Finset.univ cost₂ (fun _ _ => by positivity)
    (fun c ω => ω c = true) (fun c => {c}) hBdep₂
  refine ⟨ω₂, ?_, ?_⟩
  · intro σ hσ
    have hnotA := havoid₂ ⟨σ, hσ⟩
    dsimp only [A₂] at hnotA
    push Not at hnotA
    exact ⟨M_of ⟨σ, hσ⟩, (hMf_spec ⟨σ, hσ⟩).1, hnotA⟩
  · refine hcost₂.trans ?_
    have hterm : ∀ c : ι₂,
        cost₂ c * prob P₂ (fun ω => ω c = true) *
          ∏ σ ∈ Finset.univ.filter (fun σ : κ₂ => ¬Disjoint ({c} : Finset ι₂) (S₂ σ)),
            (1 - x₂)⁻¹ ≤ 2 * p₂ * cost₂ c := by
      intro c
      have hpc : prob P₂ (fun ω => ω c = true) = p₂ :=
        prob_bernoulli_single (fun _ : ι₂ => p₂) (fun _ => hp₂0) (fun _ => hp₂1) c
      rw [hpc]
      have hvar : ∀ c' ∈ ({c} : Finset ι₂),
          ∑ σ ∈ Finset.univ.filter (fun σ : κ₂ => c' ∈ S₂ σ), x₂ ≤ 1 / 4 := by
        intro c' _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcr : ((Finset.univ.filter (fun σ : κ₂ => c' ∈ S₂ σ)).card : ℝ) ≤ (R_var : ℝ) := by
          exact_mod_cast hper_var c'
        exact (mul_le_mul_of_nonneg_right hcr (Real.exp_pos _).le).trans hlll₂.2.1
      have hfac := cond_lll_exp_factor S₂ (fun _ => x₂) (fun _ => (Real.exp_pos _).le) {c}
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hvar
      have hcard1 : (({c} : Finset ι₂).card : ℝ) = 1 := by simp
      rw [hcard1] at hfac
      have hexp2 : Real.exp (2 * (1 / 4 : ℝ) * 1) ≤ 2 := by
        have h1 : 2 * (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
        rw [h1]
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 := hfac.trans hexp2
      have hnn : 0 ≤ cost₂ c * p₂ := by positivity
      calc cost₂ c * p₂ *
            ∏ σ ∈ Finset.univ.filter (fun σ : κ₂ => ¬Disjoint ({c} : Finset ι₂) (S₂ σ)),
              (1 - x₂)⁻¹
          ≤ cost₂ c * p₂ * 2 := mul_le_mul_of_nonneg_left h2 hnn
        _ = 2 * p₂ * cost₂ c := by ring
    calc ∑ c : ι₂, cost₂ c * prob P₂ (fun ω => ω c = true) *
          ∏ σ ∈ Finset.univ.filter (fun σ : κ₂ => ¬Disjoint ({c} : Finset ι₂) (S₂ σ)),
            (1 - x₂)⁻¹
        ≤ ∑ c : ι₂, (2 * p₂ * cost₂ c) := Finset.sum_le_sum fun c _ => hterm c
      _ = 2 * (h : ℝ) * (Δ : ℝ) * p₂ * ∑ S : Var0 J₀ T t q, ((blockOf J₀ T S.1).card : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp only [cost₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ 2 * (h : ℝ) * (Δ : ℝ) * p₂ * ((2 * (J.edgeFinset.card : ℝ) / T) * (D : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left (sum_blockOf_card_le J J₀ hJ₀J hDJ₀ hTpos) (by positivity)

/- ### Section 7: Family 3 — Singleton-Dominated Edge-Marking LLL -/

open Classical in
/-- Singleton roles of a seed configuration `σ`. -/
private noncomputable def SingRoles {k N m_seed : ℕ} {F : SimpleGraph (Fin k)}
    [DecidableRel F.Adj] {J₁ : SimpleGraph (Fin N)}
    (J₀ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] (ε : ℝ)
    (σ : SeedConfig F J₁ m_seed) : Finset (Fin k) :=
  Finset.univ.filter (fun v : Fin k => (σ.rawList J₀ ε v).card = 1)

open Classical in
/-- Determined `J₁`-edges between matched singleton roles `M_sing` mapped via `g`. -/
private noncomputable def detEdges {k N : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₁ : SimpleGraph (Fin N)) [DecidableRel J₁.Adj]
    (M_sing : Finset (Fin k)) (g : Fin k → Fin N) : Finset (Sym2 (Fin N)) :=
  ((F.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ M_sing)).image (Sym2.map g)) ∩ J₁.edgeFinset

open Classical in
/-- Family-3 eligibility of a seed configuration `σ`: there exists a set `M_sing` of singleton
roles with an injective map `g` into their unique listed images determining at least `a / 2`
edges of `J₁`. -/
private def IsFam3Eligible {k N m_seed : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (a : ℕ) (ε : ℝ) (σ : SeedConfig F J₁ m_seed) : Prop :=
  ∃ (M_sing : Finset (Fin k)) (g : Fin k → Fin N),
    M_sing ⊆ SingRoles J₀ ε σ ∧
    Set.InjOn g M_sing ∧
    (∀ v ∈ M_sing, σ.rawList J₀ ε v = {g v}) ∧
    (a : ℝ) / 2 ≤ ((detEdges F J₁ M_sing g).card : ℝ)

open Classical in
/-- Family 3 (Singleton-dominated edge-marking LLL): produces an edge marking
`ω₃ : J₁.edgeFinset → Bool` such that for every Family-3 eligible `σ`, no subset `U ⊆ M_sing` of
at most `u` roles covers all marked edges of `detEdges`, while marking at most
`2 * p₃ * |E(J₁)|` edges in total. -/
private lemma exists_family3_coloring {k N a D Δ u m_seed : ℕ}
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (J₀ J₁ : SimpleGraph (Fin N)) [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hDpos : 0 < D) (hDF : ∀ v : Fin k, F.degree v ≤ D)
    (hΔF : ∀ v : Fin k, F.degree v ≤ Δ)
    (hDJ₀ : ∀ w : Fin N, J₀.degree w ≤ D) (hDJ₁ : ∀ w : Fin N, J₁.degree w ≤ D)
    (hFa : F.edgeSet.ncard = a)
    {ε p₃ : ℝ} (hε : ε < 1 / 4) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hu_le_k : 2 * u ≤ k) (huΔ : (u : ℝ) * (Δ : ℝ) ≤ (a : ℝ) / 4)
    (hlll₃ :
      let x₃ : ℝ := Real.exp (-p₃ * (a : ℝ) / 8)
      let R_e : ℕ := (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)
      x₃ ≤ 1 / 2 ∧
      (R_e : ℝ) * x₃ ≤ 1 / 4 ∧
      (((u + 1) * k.choose u : ℕ) : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4) ≤
        x₃ * Real.exp (-2 * ((a * R_e : ℕ) : ℝ) * x₃)) :
    ∃ ω₃ : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } → Bool,
      (∀ σ : SeedConfig F J₁ m_seed,
        IsFam3Eligible F J₀ J₁ a ε σ →
        ∃ (M_sing : Finset (Fin k)) (g : Fin k → Fin N),
          M_sing ⊆ SingRoles J₀ ε σ ∧ Set.InjOn g M_sing ∧
          (∀ v ∈ M_sing, σ.rawList J₀ ε v = {g v}) ∧
          ∀ U ⊆ M_sing, U.card ≤ u →
            ∃ e : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset },
              e.1 ∈ detEdges F J₁ M_sing g ∧ (∀ v ∈ U, g v ∉ e.1) ∧ ω₃ e = true) ∧
      ((Finset.univ.filter (fun e : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } =>
        ω₃ e = true)).card : ℝ) ≤ 2 * p₃ * (J₁.edgeFinset.card : ℝ) := by
  let ι₃ := { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset }
  let P₃ := bernoulliDist (fun _ : ι₃ => p₃) (fun _ => hp₃0) (fun _ => hp₃1)
  let κ₃ := { σ : SeedConfig F J₁ m_seed // IsFam3Eligible F J₀ J₁ a ε σ }
  let M_of : κ₃ → Finset (Fin k) := fun σ => σ.2.choose
  let g_of : κ₃ → Fin k → Fin N := fun σ => σ.2.choose_spec.choose
  have hMg_spec : ∀ σ : κ₃,
      M_of σ ⊆ SingRoles J₀ ε σ.1 ∧
      Set.InjOn (g_of σ) (M_of σ) ∧
      (∀ v ∈ M_of σ, σ.1.rawList J₀ ε v = {g_of σ v}) ∧
      (a : ℝ) / 2 ≤ ((detEdges F J₁ (M_of σ) (g_of σ)).card : ℝ) := fun σ =>
    σ.2.choose_spec.choose_spec
  let S₃ : κ₃ → Finset ι₃ := fun σ =>
    Finset.univ.filter (fun e : ι₃ => e.1 ∈ detEdges F J₁ (M_of σ) (g_of σ))
  let A₃ : κ₃ → (ι₃ → Bool) → Prop := fun σ ω =>
    ∃ U ∈ (M_of σ).powerset.filter (fun U => U.card ≤ u),
      ∀ e ∈ S₃ σ, (∀ v ∈ U, g_of σ v ∉ e.1) → ω e = false
  have hdep₃ : ∀ σ : κ₃, DependsOn (S₃ σ) (A₃ σ) := by
    intro σ ω₁ ω₂ h
    apply propext
    refine exists_congr fun U => and_congr_right fun _ =>
      forall_congr' fun e => imp_congr_right fun he =>
        imp_congr_right fun _ => by rw [h e he]
  let x₃ : ℝ := Real.exp (-p₃ * (a : ℝ) / 8)
  let R_e : ℕ := (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)
  have hx₃0 : ∀ _ : κ₃, 0 < x₃ := fun _ => Real.exp_pos _
  have hx₃1 : ∀ _ : κ₃, x₃ < 1 := fun _ => lt_of_le_of_lt hlll₃.1 (by norm_num)
  have hS₃_card : ∀ σ : κ₃, (S₃ σ).card ≤ a := by
    intro σ
    have hbij : (S₃ σ).card = (detEdges F J₁ (M_of σ) (g_of σ)).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, (Finset.mem_inter.mp he).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [hbij]
    calc (detEdges F J₁ (M_of σ) (g_of σ)).card
        ≤ ((F.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ M_of σ)).image (Sym2.map (g_of σ))).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ ≤ (F.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ M_of σ)).card := Finset.card_image_le
      _ ≤ F.edgeFinset.card := Finset.card_filter_le _ _
      _ = a := by rw [← hFa, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  -- Per-edge count of σ ∈ κ₃ with e ∈ S₃ σ is ≤ R_e
  have hper_e : ∀ e : ι₃, (Finset.univ.filter (fun σ : κ₃ => e ∈ S₃ σ)).card ≤ R_e := by
    intro e
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hinj : (Finset.univ.filter (fun σ : κ₃ => ⟨s(x, y), he₀⟩ ∈ S₃ σ)).card ≤
          (Finset.univ.filter (fun σ : SeedConfig F J₁ m_seed =>
            ∃ v : Fin k, x ∈ σ.rawList J₀ ε v)).card := by
        refine Finset.card_le_card_of_injOn (fun σ : κ₃ => σ.1) ?_ ?_
        · intro σ hσ
          have he_det : s(x, y) ∈ detEdges F J₁ (M_of σ) (g_of σ) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2).2
          rcases Finset.mem_image.mp (Finset.mem_inter.mp he_det).1 with ⟨e', he'f, hmap⟩
          rcases Finset.mem_filter.mp he'f with ⟨_, hM'⟩
          induction e' using Sym2.ind with
          | _ u₁ u₂ =>
            rw [Sym2.map_mk] at hmap
            have hu₁ : u₁ ∈ M_of σ := hM' u₁ (Sym2.mem_mk_left _ _)
            have hu₂ : u₂ ∈ M_of σ := hM' u₂ (Sym2.mem_mk_right _ _)
            rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨_, h2⟩
            · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, ?_⟩)
              rw [(hMg_spec σ).2.2.1 u₁ hu₁, h1]; exact Finset.mem_singleton_self x
            · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, ?_⟩)
              rw [(hMg_spec σ).2.2.1 u₂ hu₂, h2]; exact Finset.mem_singleton_self x
        · intro σ₁ _ σ₂ _ h; exact Subtype.ext h
      exact hinj.trans (card_seedConfig_listing_vertex_le F J₀ J₁ hDpos hDF hDJ₀ hDJ₁ hε x)
  -- Probability bound for A₃ σ
  have hprob₃ : ∀ σ : κ₃, prob P₃ (A₃ σ) ≤
      (((u + 1) * k.choose u : ℕ) : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4) := by
    intro σ
    rcases hMg_spec σ with ⟨_, hginj, _, hdet_ge⟩
    let SubU := (M_of σ).powerset.filter (fun U => U.card ≤ u)
    let EU : Finset (Fin k) → (ι₃ → Bool) → Prop := fun U ω =>
      ∀ e ∈ (S₃ σ).filter (fun e => ∀ v ∈ U, g_of σ v ∉ e.1), ω e = false
    have hprob_U : ∀ U ∈ SubU, prob P₃ (EU U) ≤ Real.exp (-p₃ * (a : ℝ) / 4) := by
      intro U hU
      have hUM : U ⊆ M_of σ := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hUu : U.card ≤ u := (Finset.mem_filter.mp hU).2
      let Rem := (S₃ σ).filter (fun e => ∀ v ∈ U, g_of σ v ∉ e.1)
      let Hit := (S₃ σ).filter (fun e => ∃ v ∈ U, g_of σ v ∈ e.1)
      have hHit_le : Hit.card ≤ U.card * Δ := by
        have hcov : Hit ⊆ U.biUnion (fun v =>
            (F.neighborFinset v).image (fun w => s(g_of σ v, g_of σ w)) |> fun E =>
              (S₃ σ).filter (fun e => e.1 ∈ E)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, v, hvU, hgv⟩
          have he_det : e.1 ∈ detEdges F J₁ (M_of σ) (g_of σ) := (Finset.mem_filter.mp heS).2
          rcases Finset.mem_image.mp (Finset.mem_inter.mp he_det).1 with ⟨e', he'f, hmap⟩
          rcases Finset.mem_filter.mp he'f with ⟨he'F, hM'⟩
          induction e' using Sym2.ind with
          | _ x₁ x₂ =>
            rw [Sym2.map_mk] at hmap
            have hadj : F.Adj x₁ x₂ := SimpleGraph.mem_edgeFinset.mp he'F
            have hx₁M : x₁ ∈ M_of σ := hM' x₁ (Sym2.mem_mk_left _ _)
            have hx₂M : x₂ ∈ M_of σ := hM' x₂ (Sym2.mem_mk_right _ _)
            rw [← hmap, Sym2.mem_iff] at hgv
            rcases hgv with h1 | h2
            · have hvx₁ : v = x₁ := hginj (hUM hvU) hx₁M h1
              subst hvx₁
              exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨heS,
                Finset.mem_image.mpr ⟨x₂, (SimpleGraph.mem_neighborFinset F v x₂).mpr hadj, hmap⟩⟩⟩
            · have hvx₂ : v = x₂ := hginj (hUM hvU) hx₂M h2
              subst hvx₂
              refine Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨heS,
                Finset.mem_image.mpr
                  ⟨x₁, (SimpleGraph.mem_neighborFinset F v x₁).mpr hadj.symm, ?_⟩⟩⟩
              rw [Sym2.eq_swap]; exact hmap
        calc Hit.card
            ≤ (U.biUnion (fun v => (S₃ σ).filter (fun e =>
                e.1 ∈ (F.neighborFinset v).image (fun w => s(g_of σ v, g_of σ w))))).card :=
              Finset.card_le_card hcov
          _ ≤ ∑ v ∈ U, ((S₃ σ).filter (fun e =>
                e.1 ∈ (F.neighborFinset v).image (fun w => s(g_of σ v, g_of σ w)))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ v ∈ U, ((F.neighborFinset v).image (fun w => s(g_of σ v, g_of σ w))).card := by
              refine Finset.sum_le_sum fun v _ => Finset.card_le_card_of_injOn (fun e : ι₃ => e.1)
                (fun e he => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ ∑ v ∈ U, (F.neighborFinset v).card :=
              Finset.sum_le_sum fun v _ => Finset.card_image_le
          _ ≤ ∑ _v ∈ U, Δ := Finset.sum_le_sum fun v _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔF v
          _ = U.card * Δ := by simp
      have hRem_ge : (a : ℝ) / 4 ≤ (Rem.card : ℝ) := by
        have hS3_eq : (S₃ σ).card = (detEdges F J₁ (M_of σ) (g_of σ)).card := by
          refine Finset.card_bij (fun e _ => e.1)
            (fun e he => (Finset.mem_filter.mp he).2) (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_inter.mp he).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
        have hpart : Rem.card + Hit.card = (S₃ σ).card := by
          have h := Finset.card_filter_add_card_filter_not (s := S₃ σ)
            (fun e => ∀ v ∈ U, g_of σ v ∉ e.1)
          convert h using 2
          congr 1; ext e; simp only [Hit, Finset.mem_filter]; push Not; rfl
        have hpart_r : (Rem.card : ℝ) + (Hit.card : ℝ) =
            ((detEdges F J₁ (M_of σ) (g_of σ)).card : ℝ) := by
          rw [← hS3_eq]; exact_mod_cast hpart
        have hHit_r : (Hit.card : ℝ) ≤ (u : ℝ) * (Δ : ℝ) := by
          have : Hit.card ≤ u * Δ := hHit_le.trans (Nat.mul_le_mul_right Δ hUu)
          exact_mod_cast this
        linarith
      have hba := prob_bernoulli_all_false (fun _ : ι₃ => p₃) (fun _ => hp₃0) (fun _ => hp₃1) Rem
      have hpeq : prob P₃ (EU U) = ∏ _e ∈ Rem, (1 - p₃) :=
        (prob_eq_of_iff P₃ (fun _ => Iff.rfl)).trans hba
      rw [hpeq]
      have h1 : ∏ _e ∈ Rem, (1 - p₃) ≤ ∏ _e ∈ Rem, Real.exp (-p₃) :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun _ _ => one_sub_le_exp_neg p₃)
      have h2 : ∏ _e ∈ Rem, Real.exp (-p₃) = Real.exp (-p₃ * (Rem.card : ℝ)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      refine h1.trans (h2.le.trans (Real.exp_le_exp.mpr ?_))
      have := mul_le_mul_of_nonneg_left hRem_ge hp₃0
      linarith
    have hSubU_card : SubU.card ≤ (u + 1) * k.choose u := by
      have hcov : SubU ⊆ (Finset.range (u + 1)).biUnion (fun j =>
          (Finset.univ : Finset (Fin k)).powersetCard j) := by
        intro U hU
        exact Finset.mem_biUnion.mpr ⟨U.card,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hU).2),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      calc SubU.card
          ≤ ((Finset.range (u + 1)).biUnion (fun j =>
              (Finset.univ : Finset (Fin k)).powersetCard j)).card := Finset.card_le_card hcov
        _ ≤ ∑ j ∈ Finset.range (u + 1), ((Finset.univ : Finset (Fin k)).powersetCard j).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range (u + 1), k.choose j := by simp [Finset.card_powersetCard]
        _ ≤ ∑ _j ∈ Finset.range (u + 1), k.choose u := by
            have hstep : ∀ m, m + 1 ≤ u → k.choose m ≤ k.choose (m + 1) := by
              intro m hm
              have h1 := Nat.choose_succ_right_eq k m
              have h2 : m + 1 ≤ k - m := by omega
              have h3 : k.choose m * (m + 1) ≤ k.choose m * (k - m) :=
                Nat.mul_le_mul_left _ h2
              rw [← h1] at h3
              exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)
            have hmono : ∀ j d, j + d ≤ u → k.choose j ≤ k.choose (j + d) := by
              intro j d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ih =>
                intro hd
                exact (ih (by omega)).trans (hstep (j + d) (by omega))
            refine Finset.sum_le_sum fun j hj => ?_
            have hju : j ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simpa [Nat.add_sub_of_le hju] using hmono j (u - j) (by omega)
        _ = (u + 1) * k.choose u := by simp
    have hu_union := prob_finset_exists_le P₃ SubU EU
    have hA_eq : prob P₃ (A₃ σ) ≤ ∑ U ∈ SubU, prob P₃ (EU U) :=
      (prob_eq_of_iff P₃ fun ω => exists_congr fun U => and_congr_right fun _ => by
        simp only [EU, Finset.mem_filter, and_imp]).le.trans hu_union
    refine hA_eq.trans ?_
    calc ∑ U ∈ SubU, prob P₃ (EU U)
        ≤ ∑ _U ∈ SubU, Real.exp (-p₃ * (a : ℝ) / 4) := Finset.sum_le_sum hprob_U
      _ = (SubU.card : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4) := by simp
      _ ≤ (((u + 1) * k.choose u : ℕ) : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSubU_card) (Real.exp_pos _).le
  -- Verify LLL condition
  have hlll : ∀ σ : κ₃, prob P₃ (A₃ σ) ≤
      x₃ * ∏ τ ∈ Finset.univ.filter (fun τ : κ₃ => τ ≠ σ ∧ ¬Disjoint (S₃ σ) (S₃ τ)), (1 - x₃) := by
    intro σ
    let Nσ := Finset.univ.filter (fun τ : κ₃ => τ ≠ σ ∧ ¬Disjoint (S₃ σ) (S₃ τ))
    have hN_card : Nσ.card ≤ a * R_e := by
      have hsub : Nσ ⊆ (S₃ σ).biUnion (fun e => Finset.univ.filter (fun τ : κ₃ => e ∈ S₃ τ)) := by
        intro τ hτ
        have hnd := (Finset.mem_filter.mp hτ).2.2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨e, heσ, heτ⟩
        exact Finset.mem_biUnion.mpr ⟨e, heσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heτ⟩⟩
      calc Nσ.card
          ≤ ((S₃ σ).biUnion (fun e => Finset.univ.filter (fun τ : κ₃ => e ∈ S₃ τ))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ S₃ σ, (Finset.univ.filter (fun τ : κ₃ => e ∈ S₃ τ)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S₃ σ, R_e := Finset.sum_le_sum fun e _ => hper_e e
        _ = (S₃ σ).card * R_e := by simp
        _ ≤ a * R_e := Nat.mul_le_mul_right R_e (hS₃_card σ)
    have hprod_ge : Real.exp (-2 * ((a * R_e : ℕ) : ℝ) * x₃) ≤ ∏ _τ ∈ Nσ, (1 - x₃) := by
      have h1 : ∏ _τ ∈ Nσ, Real.exp (-2 * x₃) ≤ ∏ _τ ∈ Nσ, (1 - x₃) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun _ _ => exp_neg_two_mul_le_one_sub (hx₃0 σ).le hlll₃.1)
      have h2 : ∏ _τ ∈ Nσ, Real.exp (-2 * x₃) = Real.exp (-2 * (Nσ.card : ℝ) * x₃) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      have hNr : (Nσ.card : ℝ) ≤ ((a * R_e : ℕ) : ℝ) := by exact_mod_cast hN_card
      have h3 : Real.exp (-2 * ((a * R_e : ℕ) : ℝ) * x₃) ≤ Real.exp (-2 * (Nσ.card : ℝ) * x₃) :=
        Real.exp_le_exp.mpr (by nlinarith [hx₃0 σ])
      linarith [h1, h2, h3]
    exact (hprob₃ σ).trans (hlll₃.2.2.trans (mul_le_mul_of_nonneg_left hprod_ge (hx₃0 σ).le))
  -- Apply cond_lll_exists_le for total marked edges
  have hBdep₃ : ∀ e ∈ (Finset.univ : Finset ι₃),
      DependsOn {e} (fun ω : ι₃ → Bool => ω e = true) :=
    fun e _ ω₁ ω₂ h => by dsimp only; rw [h e (Finset.mem_singleton_self e)]
  obtain ⟨ω₃, havoid₃, hcost₃⟩ := cond_lll_exists_le P₃ A₃ S₃ hdep₃
    (fun _ => x₃) hx₃0 hx₃1 hlll
    Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun e ω => ω e = true) (fun e => {e}) hBdep₃
  refine ⟨ω₃, ?_, ?_⟩
  · intro σ hσ
    rcases hMg_spec ⟨σ, hσ⟩ with ⟨hMs, hginj, hgl, _⟩
    refine ⟨M_of ⟨σ, hσ⟩, g_of ⟨σ, hσ⟩, hMs, hginj, hgl, ?_⟩
    intro U hUM hUu
    have hnotA := havoid₃ ⟨σ, hσ⟩
    dsimp only [A₃] at hnotA
    have hUmem : U ∈ (M_of ⟨σ, hσ⟩).powerset.filter (fun U => U.card ≤ u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUM, hUu⟩
    have hnotall : ¬(∀ e ∈ S₃ ⟨σ, hσ⟩, (∀ v ∈ U, g_of ⟨σ, hσ⟩ v ∉ e.1) → ω₃ e = false) :=
      fun h => hnotA ⟨U, hUmem, h⟩
    push Not at hnotall
    rcases hnotall with ⟨e, heS, hdisjU, hne⟩
    have htrue : ω₃ e = true := by cases h : ω₃ e <;> simp_all
    exact ⟨e, (Finset.mem_filter.mp heS).2, hdisjU, htrue⟩
  · have hsum_eq : (∑ e : ι₃, if ω₃ e = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun e : ι₃ => ω₃ e = true)).card : ℝ) := by simp
    rw [← hsum_eq]
    refine hcost₃.trans ?_
    have hterm : ∀ e : ι₃,
        (1 : ℝ) * prob P₃ (fun ω => ω e = true) *
          ∏ σ ∈ Finset.univ.filter (fun σ : κ₃ => ¬Disjoint ({e} : Finset ι₃) (S₃ σ)),
            (1 - x₃)⁻¹ ≤ 2 * p₃ := by
      intro e
      have hpe : prob P₃ (fun ω => ω e = true) = p₃ :=
        prob_bernoulli_single (fun _ : ι₃ => p₃) (fun _ => hp₃0) (fun _ => hp₃1) e
      rw [one_mul, hpe]
      have hvar : ∀ e' ∈ ({e} : Finset ι₃),
          ∑ σ ∈ Finset.univ.filter (fun σ : κ₃ => e' ∈ S₃ σ), x₃ ≤ 1 / 4 := by
        intro e' _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcr : ((Finset.univ.filter (fun σ : κ₃ => e' ∈ S₃ σ)).card : ℝ) ≤ (R_e : ℝ) := by
          exact_mod_cast hper_e e'
        exact (mul_le_mul_of_nonneg_right hcr (Real.exp_pos _).le).trans hlll₃.2.1
      have hfac := cond_lll_exp_factor S₃ (fun _ => x₃) (fun _ => (Real.exp_pos _).le) {e}
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hvar
      have hcard1 : (({e} : Finset ι₃).card : ℝ) = 1 := by simp
      rw [hcard1] at hfac
      have hexp2 : Real.exp (2 * (1 / 4 : ℝ) * 1) ≤ 2 := by
        have h1 : 2 * (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
        rw [h1]
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 := hfac.trans hexp2
      nlinarith
    calc ∑ e : ι₃, (1 : ℝ) * prob P₃ (fun ω => ω e = true) *
          ∏ σ ∈ Finset.univ.filter (fun σ : κ₃ => ¬Disjoint ({e} : Finset ι₃) (S₃ σ)),
            (1 - x₃)⁻¹
        ≤ ∑ _e : ι₃, (2 * p₃) := Finset.sum_le_sum fun e _ => hterm e
      _ = 2 * p₃ * (J₁.edgeFinset.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]

/- ### Section 8: Master Asymptotic Thresholds and Final Theorem 7.1 -/

private lemma eventually_log_log_log_lt_mul_log_log (c : ℝ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      Real.log (Real.log (Real.log (d : ℝ))) < c * Real.log (Real.log (d : ℝ)) := by
  have h1 : Tendsto (fun z : ℝ => Real.log z / z) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h2 : ∀ᶠ z : ℝ in atTop, Real.log z / z < c ∧ (0 : ℝ) < z :=
    (h1.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0)
  have h3 : ∀ᶠ z : ℝ in atTop, Real.log z < c * z :=
    h2.mono fun z ⟨h1, h0⟩ => (div_lt_iff₀ h0).mp h1
  exact (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually h3

/-- Parameter bundle for Theorem 7.1 at a given `(A, B, M, d)`. -/
private noncomputable def Δ_param (A : ℝ) (d : ℕ) : ℕ :=
  Nat.floor (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7)

private noncomputable def D_param (A M : ℝ) (d : ℕ) : ℕ :=
  Nat.ceil (16 * (M * (d : ℝ)) * (Δ_param A d : ℝ))

private noncomputable def ℓ₁_param (d : ℕ) : ℕ :=
  Nat.ceil ((Real.log (d : ℝ)) ^ 4)

private noncomputable def ℓ₂_param (d : ℕ) : ℕ :=
  Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4))

private noncomputable def ρ₂_param (d : ℕ) : ℝ :=
  (d : ℝ) ^ (-(1 : ℝ) / 8)

private noncomputable def θ_param (d : ℕ) : ℝ :=
  L0_const * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)

private noncomputable def T_param (A M : ℝ) (d : ℕ) : ℝ :=
  (D_param A M d : ℝ) / (Real.log (d : ℝ)) ^ b_const

private noncomputable def ε_param (d : ℕ) : ℝ :=
  (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 4)

private noncomputable def s_param (d : ℕ) : ℕ :=
  Nat.floor ((20 * ε_param d)⁻¹)

private noncomputable def T'_param (A M : ℝ) (d : ℕ) : ℝ :=
  T_param A M d * (d : ℝ) ^ (-(1 : ℝ) / 16)

private noncomputable def pK_param (A M : ℝ) (d : ℕ) : ℝ :=
  CK_const * Real.log (D_param A M d : ℝ) / (θ_param d * (d : ℝ))

private noncomputable def ps_param (A M : ℝ) (d : ℕ) : ℝ :=
  Cs_const * Real.log ((D_param A M d : ℝ) + 1) / ((ε_param d) ^ 2 * (d : ℝ))

private noncomputable def p₂_param (A M : ℝ) (d : ℕ) : ℝ :=
  c0_const * T_param A M d /
    ((h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ) * (D_param A M d : ℝ) ^ t_const)

private noncomputable def β_param (d : ℕ) : ℝ :=
  (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8)

private noncomputable def p₃_param (M : ℝ) (d : ℕ) : ℝ :=
  c0_const / (M * (d : ℝ))

/-- Bundle of `d`-only asymptotic inequalities valid for all `d ≥ d₀(A, B, M, K)`. -/
private structure NarrowThresh (A B M K : ℝ) (d : ℕ) : Prop where
  hd_ge : 16 ≤ d
  hL_ge : 100 ≤ Real.log (d : ℝ)
  hlogL_ge : 10 ≤ Real.log (Real.log (d : ℝ))
  hloglogL_ge : 1 ≤ Real.log (Real.log (Real.log (d : ℝ)))
  hΔ_ge_d : d ≤ Δ_param A d
  hA_le_d2 : A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 ≤ (d : ℝ) ^ (2 : ℝ)
  hlog6_le : (Real.log (d : ℝ)) ^ 6 ≤ (d : ℝ) ^ ((1 : ℝ) / 4)
  hlogC_pos : 0 < Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K
  hD_ge16 : 16 ≤ D_param A M d
  hD_le_d3 : (4 * D_param A M d : ℝ) ≤ (d : ℝ) ^ 3
  hD_le_17 : (D_param A M d : ℝ) ≤
    17 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7
  hℓ₁_ge2 : 2 ≤ ℓ₁_param d
  hℓ₁_le_d : 4 * ℓ₁_param d ≤ d
  hℓ₁_le_ℓ₂ : ℓ₁_param d ≤ ℓ₂_param d
  hℓ₁_up : (ℓ₁_param d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 4
  hℓ₂_ge1 : 1 ≤ ℓ₂_param d
  hℓ₂_up : (ℓ₂_param d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4)
  hℓ₂_sq : 4 * (ℓ₂_param d : ℝ) ^ 2 ≤ (D_param A M d : ℝ) ^ 2
  hε_pos : 0 < ε_param d
  hε_le : ε_param d ≤ 1 / 20
  hs_ge2 : 2 ≤ s_param d
  hs_lo : (1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) ≤ ((s_param d - 1 : ℕ) : ℝ)
  hT_pos : 0 < T_param A M d
  hT_big : 8 * (t_const : ℝ) ≤ T_param A M d
  hT_le_D : T_param A M d ≤ (D_param A M d : ℝ)
  hT'_q : 2 * (ℓ₂_param d : ℝ) ≤ T'_param A M d
  hT'_ρ : ρ₂_param d < (T'_param A M d - (ℓ₂_param d : ℝ)) / (D_param A M d : ℝ)
  hbad_frac : ((D_param A M d : ℝ) ^ 2) *
    (4 * T'_param A M d / T_param A M d) ^ t_const ≤ 1 / 2
  hϑ_small : Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
    ((s_param d - 1 : ℕ) : ℝ) ≤ 1 / 2
  hshrink : ((t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
    ((s_param d - 1 : ℕ) : ℝ))) ^ (h_const - 1) * (ℓ₁_param d : ℝ) ≤ (s_param d : ℝ)
  hpK_le1 : pK_param A M d ≤ 1
  hscale2_cost : 2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) ≤
    8 * B / (Real.log (d : ℝ)) ^ 3
  hfam1_cost : 2 * pK_param A M d * (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ)) ≤ 1 / 100
  hps_pos : 0 < ps_param A M d
  hps_le1 : ps_param A M d ≤ 1
  hmseed_coef : 3 + 4 * ps_param A M d * (d : ℝ) ≤ 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)
  hp₂_le1 : p₂_param A M d ≤ 1
  hβ_le : ((1 / 2 : ℝ) * min 1
    (p₂_param A M d * (ct_const * (T_param A M d) ^ t_const))) ^ h_const ≥ β_param d
  hp₃_le1 : p₃_param M d ≤ 1
  hθ_eps : 2 * θ_param d / ε_param d ≤ 1 / 4
  hθ_Δ_eps : θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤ 1 / 4
  hθ_u_fam2 : θ_param d / ε_param d ≤
    β_param d / (32 * A * (Real.log (d : ℝ)) ^ kappa7)
  hθ_6_le : θ_param d / 6 ≤ 1 / 4
  hj_ge_1 : 1 ≤ θ_param d * (d : ℝ) ^ 2 / 84
  hrep_ratio : 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 *
    (7 / θ_param d) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) ≤ (d : ℝ) ^ ((7 : ℝ) / 4)
  hrep_exp : Real.log (68 * A * M) + kappa7 * Real.log (Real.log (d : ℝ)) + 2 +
    Real.log (Real.log (Real.log (d : ℝ))) + K + 10 ≤
    (20 / 7 : ℝ) * Real.log (Real.log (d : ℝ))
  htup_pref : (((s_param d : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) * 2) /
    (d : ℝ) ≤ 1
  htup_exp : Real.log (34 * A * M) + 6 + Real.log (Real.log (Real.log (d : ℝ))) + K + 4 ≤
    7 * kappa7 * Real.log (Real.log (d : ℝ))
  h32Md_le : 32 * M * (d : ℝ) ≤ (d : ℝ) ^ 2 / 2
  hfam2_exp : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
    1000 * Real.log (d : ℝ) / (d : ℝ) ≤
    (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
      (d : ℝ) ^ (-(1 : ℝ) / 2)
  hfam2_big : 10 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) *
    ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7))
  hfam3_exp : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
    100 * Real.log (d : ℝ) / (d : ℝ) ≤ 1 / (6400 * M)
  hfam3_big : 10 ≤ (d : ℝ) / (6400 * M)
  hfam3_u_ratio : θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤
    (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2)
  hfam3_ent : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) *
    ((1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2) ≤ 1 / (6400 * M)

/-- Helper: `∀ᶠ d` basic growth bounds for `NarrowThresh`. -/
private lemma eventually_narrowThresh_part1 (A B M K : ℝ)
    (hA : 1 ≤ A) (_hB : 1 ≤ B) (hM : 1 ≤ M) (_hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop,
      16 ≤ d ∧
      100 ≤ Real.log (d : ℝ) ∧
      10 ≤ Real.log (Real.log (d : ℝ)) ∧
      1 ≤ Real.log (Real.log (Real.log (d : ℝ))) ∧
      d ≤ Δ_param A d ∧
      A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 ≤ (d : ℝ) ^ (2 : ℝ) ∧
      (Real.log (d : ℝ)) ^ 6 ≤ (d : ℝ) ^ ((1 : ℝ) / 4) ∧
      0 < Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K ∧
      16 ≤ D_param A M d ∧
      (4 * D_param A M d : ℝ) ≤ (d : ℝ) ^ 3 ∧
      (D_param A M d : ℝ) ≤ 17 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 ∧
      2 ≤ ℓ₁_param d ∧ 4 * ℓ₁_param d ≤ d ∧ ℓ₁_param d ≤ ℓ₂_param d ∧
      (ℓ₁_param d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 4 ∧
      1 ≤ ℓ₂_param d ∧ (ℓ₂_param d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4) ∧
      4 * (ℓ₂_param d : ℝ) ^ 2 ≤ (D_param A M d : ℝ) ^ 2 := by
  have h1 := Filter.eventually_ge_atTop (16 : ℕ)
  have h2 := eventually_const_lt_rpow_log 1 one_pos (max 100 (2 * K + 20))
  have h3 := eventually_const_lt_log_log 10
  have h4 := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually (eventually_gt_atTop 1)
  have h5 := eventually_log_rpow_lt_rpow kappa7 1 one_pos (69 * A * M)
  have h6 := eventually_log_rpow_lt_rpow 6 ((1 : ℝ) / 4) (by norm_num) 8
  have h7 := eventually_log_rpow_lt_rpow 4 1 one_pos 16
  have h8 := eventually_log_log_lt_rpow_log 1 one_pos 2
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with d hd16 hL hLL hLLL hkap h6 h7 h8
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL100 : 100 ≤ Real.log (d : ℝ) := by
    have : max 100 (2 * K + 20) < Real.log (d : ℝ) := by simpa [Real.rpow_one] using hL
    exact le_trans (le_max_left _ _) this.le
  have hLpos : 0 < Real.log (d : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  have hkap_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ kappa7 :=
    Real.one_le_rpow hL_ge1 (by rw [kappa7_eq]; norm_num)
  have hΔ_ge : (d : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 := by
    have h1 : 1 ≤ A * (Real.log (d : ℝ)) ^ kappa7 := one_le_mul_of_one_le_of_one_le hA hkap_ge1
    nlinarith
  have hΔ_nat : d ≤ Δ_param A d := Nat.le_floor hΔ_ge
  have hΔ_r : (Δ_param A d : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 :=
    Nat.floor_le (by positivity)
  have hΔ_ge_r : (d : ℝ) ≤ (Δ_param A d : ℝ) := by exact_mod_cast hΔ_nat
  have hD_lo : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤ (D_param A M d : ℝ) := Nat.le_ceil _
  have hD_hi : (D_param A M d : ℝ) < 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hD_17 : (D_param A M d : ℝ) ≤ 17 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 := by
    have h1 : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤
        16 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 := by
      have := mul_le_mul_of_nonneg_left hΔ_r (show 0 ≤ 16 * (M * (d : ℝ)) by positivity)
      linarith
    have h2 : (1 : ℝ) ≤ A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 := by
      have hAM : (1 : ℝ) ≤ A * M := one_le_mul_of_one_le_of_one_le hA hM
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAM hd2) hkap_ge1
    linarith
  have hkap_d : 69 * A * M * (Real.log (d : ℝ)) ^ kappa7 < (d : ℝ) := by
    simpa [Real.rpow_one] using hkap
  have hD_d3 : (4 * D_param A M d : ℝ) ≤ (d : ℝ) ^ 3 := by
    have h1 : (4 * D_param A M d : ℝ) ≤
        68 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 := by linarith
    have h2 : 68 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 ≤ (d : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hkap_d.le (show 0 ≤ (d : ℝ) ^ 2 by positivity)
      have hnn : 0 ≤ A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 := by positivity
      linarith [show (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 by ring,
        show (d : ℝ) ^ 2 * (69 * A * M * (Real.log (d : ℝ)) ^ kappa7) =
          69 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7 by ring]
    linarith
  have hD_ge16 : 16 ≤ D_param A M d := by
    have : (16 : ℝ) ≤ (D_param A M d : ℝ) := by
      have hMd : (1 : ℝ) ≤ M * (d : ℝ) := one_le_mul_of_one_le_of_one_le hM hd_ge1
      have hΔ1 : (1 : ℝ) ≤ (Δ_param A d : ℝ) := hd_ge1.trans hΔ_ge_r
      have hprod : (1 : ℝ) ≤ (M * (d : ℝ)) * (Δ_param A d : ℝ) :=
        one_le_mul_of_one_le_of_one_le hMd hΔ1
      linarith
    exact_mod_cast this
  have hL4_ge1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 4 := one_le_pow₀ hL_ge1
  have hℓ₁_ge2 : 2 ≤ ℓ₁_param d := by
    have h2 : (2 : ℝ) ≤ (Real.log (d : ℝ)) ^ 4 :=
      (by norm_num : (2 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hL100 4)
    have : (2 : ℝ) ≤ (ℓ₁_param d : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hℓ₁_up : (ℓ₁_param d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 4 := by
    have hlt : (ℓ₁_param d : ℝ) < (Real.log (d : ℝ)) ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hℓ₁_le_d : 4 * ℓ₁_param d ≤ d := by
    have h7' : 16 * (Real.log (d : ℝ)) ^ 4 < (d : ℝ) := by
      have h7a := h7
      rw [Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h7a
      exact h7a
    have : ((4 * ℓ₁_param d : ℕ) : ℝ) ≤ (d : ℝ) := by
      push_cast; linarith only [hℓ₁_up, h7', hL4_ge1]
    exact_mod_cast this
  have h6' : (Real.log (d : ℝ)) ^ 6 ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
    have hnn : 0 ≤ (Real.log (d : ℝ)) ^ 6 := by positivity
    have h6r : 8 * (Real.log (d : ℝ)) ^ 6 < (d : ℝ) ^ ((1 : ℝ) / 4) := by
      have h6a := h6
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h6a
      exact h6a
    linarith only [hnn, h6r]
  have hℓ₁_le_ℓ₂ : ℓ₁_param d ≤ ℓ₂_param d := by
    apply Nat.ceil_mono
    have : (Real.log (d : ℝ)) ^ 4 ≤ (Real.log (d : ℝ)) ^ 6 :=
      pow_le_pow_right₀ hL_ge1 (by norm_num)
    exact this.trans h6'
  have hd14_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hd_ge1 (by norm_num)
  have hℓ₂_ge1 : 1 ≤ ℓ₂_param d := by
    have : (1 : ℝ) ≤ (ℓ₂_param d : ℝ) := hd14_ge1.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hℓ₂_up : (ℓ₂_param d : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlt : (ℓ₂_param d : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hℓ₂_sq : 4 * (ℓ₂_param d : ℝ) ^ 2 ≤ (D_param A M d : ℝ) ^ 2 := by
    have hsq : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hd12 : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have h1 : 4 * (ℓ₂_param d : ℝ) ^ 2 ≤ 16 * (d : ℝ) := by
      have hsq2 : (ℓ₂_param d : ℝ) ^ 2 ≤ (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ₂_up 2
      have hmul : (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [mul_pow, hsq]; ring
      linarith
    have h2 : (16 * (d : ℝ)) ≤ (D_param A M d : ℝ) := by
      have hMΔ : (1 : ℝ) ≤ M * (Δ_param A d : ℝ) :=
        one_le_mul_of_one_le_of_one_le hM (hd_ge1.trans hΔ_ge_r)
      have := mul_le_mul_of_nonneg_left hMΔ (show 0 ≤ 16 * (d : ℝ) by positivity)
      linarith [show 16 * (d : ℝ) * (M * (Δ_param A d : ℝ)) =
        16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) by ring]
    have h3 : (D_param A M d : ℝ) ≤ (D_param A M d : ℝ) ^ 2 := by
      have hD1 : (1 : ℝ) ≤ (D_param A M d : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_param A M d)
      have := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ (D_param A M d : ℝ))
      linarith [show (D_param A M d : ℝ) * (D_param A M d : ℝ) = (D_param A M d : ℝ) ^ 2 by ring]
    linarith
  have hlogC : 0 < Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K := by
    have h8' : 2 * Real.log (Real.log (d : ℝ)) < Real.log (d : ℝ) := by
      simpa [Real.rpow_one] using h8
    have hll : Real.log (Real.log (Real.log (d : ℝ))) ≤ Real.log (Real.log (d : ℝ)) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hLK : 2 * K + 20 < Real.log (d : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (by simpa [Real.rpow_one] using hL)
    linarith only [h8', hll, hLK]
  have hA_d2 : A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 ≤ (d : ℝ) ^ (2 : ℝ) := by
    have h1 : A * (Real.log (d : ℝ)) ^ kappa7 ≤ (d : ℝ) := by
      have hAM1 : A ≤ 69 * A * M := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ A by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hAM1
        (show 0 ≤ (Real.log (d : ℝ)) ^ kappa7 by positivity)
      exact hmul.trans hkap_d.le
    have h2 : (d : ℝ) ^ (2 : ℝ) = (d : ℝ) * (d : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 hd_pos.le
    linarith
  exact ⟨hd16, hL100, hLL.le, hLLL.le, hΔ_nat, hA_d2, h6', hlogC, hD_ge16, hD_d3, hD_17,
    hℓ₁_ge2, hℓ₁_le_d, hℓ₁_le_ℓ₂, hℓ₁_up, hℓ₂_ge1, hℓ₂_up, hℓ₂_sq⟩

/-- Helper: `∀ᶠ d` covering and shrinking bounds (part 2a) for `NarrowThresh`. -/
private lemma eventually_narrowThresh_part2a (A B M K : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop,
      0 < ε_param d ∧ ε_param d ≤ 1 / 20 ∧ 2 ≤ s_param d ∧
      (1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) ≤ ((s_param d - 1 : ℕ) : ℝ) ∧
      0 < T_param A M d ∧ 8 * (t_const : ℝ) ≤ T_param A M d ∧
      T_param A M d ≤ (D_param A M d : ℝ) ∧
      2 * (ℓ₂_param d : ℝ) ≤ T'_param A M d ∧
      ρ₂_param d < (T'_param A M d - (ℓ₂_param d : ℝ)) / (D_param A M d : ℝ) ∧
      ((D_param A M d : ℝ) ^ 2) * (4 * T'_param A M d / T_param A M d) ^ t_const ≤ 1 / 2 ∧
      Real.log (2 * (D_param A M d : ℝ) / T_param A M d) / ((s_param d - 1 : ℕ) : ℝ) ≤ 1 / 2 ∧
      ((t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
        ((s_param d - 1 : ℕ) : ℝ))) ^ (h_const - 1) * (ℓ₁_param d : ℝ) ≤ (s_param d : ℝ) := by
  have hp1 := eventually_narrowThresh_part1 A B M K hA hB hM hK
  have hc1 := eventually_const_lt_rpow_log ((1 : ℝ) / 4) (by norm_num) 100
  have hc2 := eventually_log_rpow_lt_rpow b_const ((1 : ℝ) / 16) (by norm_num) 1024
  have hc4 := eventually_log_log_lt_rpow_log ((1 : ℝ) / 20) (by norm_num) (40 * (t_const : ℝ) * 2)
  have hc8 := Filter.eventually_ge_atTop (Nat.ceil ((2 * (4 : ℝ) ^ t_const) ^ ((1 : ℝ) / 2)) + 16)
  filter_upwards [hp1, hc1, hc2, hc4, hc8] with d h1 hL14 hb16 hLL20 h4t
  rcases h1 with ⟨hd16, hL100, hLL10, _, hΔ_ge, _, _, _, hD16, hD_d3, _, _, _, _, hℓ₁_up,
    _, hℓ₂_up, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hLpos : 0 < Real.log (d : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  have hDpos : (0 : ℝ) < (D_param A M d : ℝ) := by exact_mod_cast (by omega : 0 < D_param A M d)
  have hε_pos : 0 < ε_param d := Real.rpow_pos_of_pos hLpos _
  have hε_inv : (ε_param d)⁻¹ = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by
    unfold ε_param
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hLpos.le, inv_inv]
  have hε_le : ε_param d ≤ 1 / 20 := by
    rw [← inv_inv (ε_param d), hε_inv]
    have h1 : (20 : ℝ) ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by linarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hs_arg : (20 * ε_param d)⁻¹ = (1 / 20 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [mul_inv, hε_inv]; ring
  have hs_ge2 : 2 ≤ s_param d := by
    unfold s_param; rw [hs_arg]
    exact Nat.le_floor (by linarith)
  have hs_lo : (1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) ≤ ((s_param d - 1 : ℕ) : ℝ) := by
    have hfl : (20 * ε_param d)⁻¹ - 1 < (s_param d : ℝ) := Nat.sub_one_lt_floor _
    rw [hs_arg] at hfl
    have hsub : ((s_param d - 1 : ℕ) : ℝ) = (s_param d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s_param d), Nat.cast_one]
    rw [hsub]; linarith
  have hb_pos : 0 < b_const := by unfold b_const; rw [kappa7_eq]; norm_num
  have hLb_pos : 0 < (Real.log (d : ℝ)) ^ b_const := Real.rpow_pos_of_pos hLpos _
  have hLb_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ b_const := Real.one_le_rpow hL_ge1 hb_pos.le
  have hT_pos : 0 < T_param A M d := div_pos hDpos hLb_pos
  have hT_le_D : T_param A M d ≤ (D_param A M d : ℝ) := div_le_self hDpos.le hLb_ge1
  have hD_lo16 : 16 * (d : ℝ) ^ 2 ≤ (D_param A M d : ℝ) := by
    have h1 : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤ (D_param A M d : ℝ) := Nat.le_ceil _
    have h2 : (d : ℝ) ≤ (Δ_param A d : ℝ) := by exact_mod_cast hΔ_ge
    have h3 : (d : ℝ) ≤ M * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hM hd_pos.le; linarith
    have h4 := mul_le_mul h3 h2 hd_pos.le (by positivity)
    linarith [show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
  have hT_d16 : 1024 * (D_param A M d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 16) ≤ T_param A M d := by
    unfold T_param
    rw [le_div_iff₀ hLb_pos]
    have h1' : 1024 * (d : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (d : ℝ)) ^ b_const ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hb16.le
        (show 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 16) by positivity)
      have hprod : (d : ℝ) ^ (-(1 : ℝ) / 16) * (d : ℝ) ^ ((1 : ℝ) / 16) = 1 := by
        rw [← Real.rpow_add hd_pos]; norm_num
      linarith [show (d : ℝ) ^ (-(1 : ℝ) / 16) * (1024 * (Real.log (d : ℝ)) ^ b_const) =
        1024 * (d : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (d : ℝ)) ^ b_const by ring]
    have hmul2 := mul_le_mul_of_nonneg_left h1' hDpos.le
    linarith [show (D_param A M d : ℝ) * (1024 * (d : ℝ) ^ (-(1 : ℝ) / 16) *
      (Real.log (d : ℝ)) ^ b_const) =
      1024 * (D_param A M d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (d : ℝ)) ^ b_const by ring]
  have hT'_d8 : 1024 * (D_param A M d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) ≤ T'_param A M d := by
    unfold T'_param
    have hpow : (d : ℝ) ^ (-(1 : ℝ) / 8) =
        (d : ℝ) ^ (-(1 : ℝ) / 16) * (d : ℝ) ^ (-(1 : ℝ) / 16) := by
      rw [← Real.rpow_add hd_pos]; congr 1; norm_num
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_right hT_d16
      (show 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 16) by positivity)
    linarith [show 1024 * (D_param A M d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 16) *
      (d : ℝ) ^ (-(1 : ℝ) / 16) =
      1024 * (D_param A M d : ℝ) * ((d : ℝ) ^ (-(1 : ℝ) / 16) * (d : ℝ) ^ (-(1 : ℝ) / 16)) by ring]
  have hd_158 : (d : ℝ) ^ 2 * (d : ℝ) ^ (-(1 : ℝ) / 8) = (d : ℝ) ^ ((15 : ℝ) / 8) := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; congr 1; norm_num
  have hT_big : 8 * (t_const : ℝ) ≤ T_param A M d := by
    have h1 : 1024 * (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 16) ≤ T_param A M d := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD_lo16 (by norm_num : (0 : ℝ) ≤ 1024))
        (show 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 16) by positivity)
      linarith
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ (-(1 : ℝ) / 16) := by
      rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]
      exact Real.one_le_rpow hd_ge1 (by norm_num)
    have ht_eq : 8 * (t_const : ℝ) = 1024 := by unfold t_const; norm_num
    have h3 : 1024 ≤ 1024 * (16 * ((d : ℝ) ^ 2 * (d : ℝ) ^ (-(1 : ℝ) / 16))) := by linarith
    linarith [show 1024 * (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 16) =
      1024 * (16 * ((d : ℝ) ^ 2 * (d : ℝ) ^ (-(1 : ℝ) / 16))) by ring]
  have hT'_q : 2 * (ℓ₂_param d : ℝ) ≤ T'_param A M d := by
    have h1 : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ ((15 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
    have h2 : 1024 * (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 8) ≤ T'_param A M d := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD_lo16 (by norm_num : (0 : ℝ) ≤ 1024))
        (show 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 8) by positivity)
      linarith
    have h3 : 1024 * (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 8) =
        16384 * (d : ℝ) ^ ((15 : ℝ) / 8) := by rw [← hd_158]; ring
    linarith [show 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 4) by positivity]
  have hT'_ρ : ρ₂_param d < (T'_param A M d - (ℓ₂_param d : ℝ)) / (D_param A M d : ℝ) := by
    rw [lt_div_iff₀ hDpos]
    unfold ρ₂_param
    have hpos : 0 < (D_param A M d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) := by positivity
    linarith
  have hbad_frac : ((D_param A M d : ℝ) ^ 2) *
      (4 * T'_param A M d / T_param A M d) ^ t_const ≤ 1 / 2 := by
    have hrat : 4 * T'_param A M d / T_param A M d = 4 * (d : ℝ) ^ (-(1 : ℝ) / 16) := by
      unfold T'_param; field_simp [hT_pos.ne']
    rw [hrat, mul_pow]
    have hdp : ((d : ℝ) ^ (-(1 : ℝ) / 16)) ^ t_const = (d : ℝ) ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; unfold t_const; norm_num
    rw [hdp]
    have hD2 : (D_param A M d : ℝ) ^ 2 ≤ (d : ℝ) ^ 6 := by
      have hD_le : (D_param A M d : ℝ) ≤ (d : ℝ) ^ 3 := by linarith
      calc (D_param A M d : ℝ) ^ 2 ≤ ((d : ℝ) ^ 3) ^ 2 :=
            pow_le_pow_left₀ hDpos.le hD_le 2
        _ = (d : ℝ) ^ 6 := by ring
    have hprod : (d : ℝ) ^ 6 * (d : ℝ) ^ (-(8 : ℝ)) = ((d : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast (d : ℝ) 6, ← Real.rpow_add hd_pos,
        show ((6 : ℕ) : ℝ) + -(8 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hd_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4t_nn : (0 : ℝ) ≤ (4 : ℝ) ^ t_const := pow_nonneg (by norm_num) t_const
    have hd_big : 2 * (4 : ℝ) ^ t_const ≤ (d : ℝ) ^ 2 := by
      have hceil : (2 * (4 : ℝ) ^ t_const) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) := by
        have h1 : Nat.ceil ((2 * (4 : ℝ) ^ t_const) ^ ((1 : ℝ) / 2)) ≤ d := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hceil 2
      have h2 : ((2 * (4 : ℝ) ^ t_const) ^ ((1 : ℝ) / 2)) ^ 2 = 2 * (4 : ℝ) ^ t_const := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    have hinv_le : ((d : ℝ) ^ 2)⁻¹ * (4 : ℝ) ^ t_const ≤ 1 / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    calc (D_param A M d : ℝ) ^ 2 * ((4 : ℝ) ^ t_const * (d : ℝ) ^ (-(8 : ℝ)))
        ≤ (d : ℝ) ^ 6 * ((4 : ℝ) ^ t_const * (d : ℝ) ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_right hD2 (mul_nonneg h4t_nn (Real.rpow_nonneg hd_pos.le _))
      _ = ((d : ℝ) ^ 6 * (d : ℝ) ^ (-(8 : ℝ))) * (4 : ℝ) ^ t_const := by ring
      _ = ((d : ℝ) ^ 2)⁻¹ * (4 : ℝ) ^ t_const := by rw [hprod]
      _ ≤ 1 / 2 := hinv_le
  have hlog2DT : Real.log (2 * (D_param A M d : ℝ) / T_param A M d) ≤
      2 * Real.log (Real.log (d : ℝ)) := by
    have heq : 2 * (D_param A M d : ℝ) / T_param A M d = 2 * (Real.log (d : ℝ)) ^ b_const := by
      unfold T_param; field_simp [hDpos.ne', hLb_pos.ne']
    rw [heq, Real.log_mul (by norm_num) hLb_pos.ne', Real.log_rpow hLpos]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hb1 : b_const ≤ 1 := by unfold b_const; rw [kappa7_eq]; norm_num
    have := mul_le_mul_of_nonneg_right hb1 (by linarith : 0 ≤ Real.log (Real.log (d : ℝ)))
    linarith
  have hs1_pos : (0 : ℝ) < ((s_param d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < s_param d - 1)
  have htϑ_le : (t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
      ((s_param d - 1 : ℕ) : ℝ)) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 5) := by
    have h1 : Real.log (2 * (D_param A M d : ℝ) / T_param A M d) / ((s_param d - 1 : ℕ) : ℝ) ≤
        (2 * Real.log (Real.log (d : ℝ))) / ((1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4)) :=
      div_le_div₀ (by positivity) hlog2DT (by positivity) hs_lo
    have h2 : (t_const : ℝ) * ((2 * Real.log (Real.log (d : ℝ))) /
        ((1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4))) =
        (40 * (t_const : ℝ) * 2 * Real.log (Real.log (d : ℝ))) /
          (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by ring
    have h3 : (40 * (t_const : ℝ) * 2 * Real.log (Real.log (d : ℝ))) /
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 5) := by
      rw [div_le_iff₀ (by positivity), ← Real.rpow_add hLpos,
        show -(1 : ℝ) / 5 + 1 / 4 = 1 / 20 by norm_num]
      exact hLL20.le
    calc (t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
          ((s_param d - 1 : ℕ) : ℝ))
        ≤ (t_const : ℝ) * ((2 * Real.log (Real.log (d : ℝ))) /
          ((1 / 40 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := h2
      _ ≤ _ := h3
  have hϑ_nn : 0 ≤ Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
      ((s_param d - 1 : ℕ) : ℝ) := by
    refine div_nonneg (Real.log_nonneg ?_) hs1_pos.le
    rw [one_le_div hT_pos]; linarith
  have hϑ_small : Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
      ((s_param d - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have h1 : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 5) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by norm_num)
    have ht_ge2 : (2 : ℝ) ≤ (t_const : ℝ) := by unfold t_const; norm_num
    have h2 := mul_le_mul_of_nonneg_right ht_ge2 hϑ_nn
    linarith
  have hshrink : ((t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
      ((s_param d - 1 : ℕ) : ℝ))) ^ (h_const - 1) * (ℓ₁_param d : ℝ) ≤ (s_param d : ℝ) := by
    have hpow : ((t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
        ((s_param d - 1 : ℕ) : ℝ))) ^ (h_const - 1) ≤
        ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 5)) ^ (h_const - 1) :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hϑ_nn) htϑ_le _
    have hpow_eq : ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 5)) ^ (h_const - 1) =
        (Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1; unfold h_const; norm_num
    have hprod_le : (Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) * (2 * (Real.log (d : ℝ)) ^ 4) ≤ 2 := by
      have heq : (Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) * (Real.log (d : ℝ)) ^ 4 =
          (Real.log (d : ℝ)) ^ (-(11 : ℝ) / 5) := by
        rw [← Real.rpow_natCast (Real.log (d : ℝ)) 4, ← Real.rpow_add hLpos]; congr 1; norm_num
      have hle1 : (Real.log (d : ℝ)) ^ (-(11 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by norm_num)
      linarith [show (Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) * (2 * (Real.log (d : ℝ)) ^ 4) =
        2 * ((Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) * (Real.log (d : ℝ)) ^ 4) by ring]
    have hs2_r : (2 : ℝ) ≤ (s_param d : ℝ) := by exact_mod_cast hs_ge2
    calc ((t_const : ℝ) * (Real.log (2 * (D_param A M d : ℝ) / T_param A M d) /
            ((s_param d - 1 : ℕ) : ℝ))) ^ (h_const - 1) * (ℓ₁_param d : ℝ)
        ≤ (Real.log (d : ℝ)) ^ (-(31 : ℝ) / 5) * (2 * (Real.log (d : ℝ)) ^ 4) := by
          rw [← hpow_eq]
          exact mul_le_mul hpow hℓ₁_up (Nat.cast_nonneg _)
            (pow_nonneg (Real.rpow_nonneg hLpos.le _) _)
      _ ≤ 2 := hprod_le
      _ ≤ (s_param d : ℝ) := hs2_r
  exact ⟨hε_pos, hε_le, hs_ge2, hs_lo, hT_pos, hT_big, hT_le_D, hT'_q, hT'_ρ, hbad_frac,
    hϑ_small, hshrink⟩

/-- Helper: `∀ᶠ d` probability and budget bounds (part 2b) for `NarrowThresh`. -/
private lemma eventually_narrowThresh_part2b (A B M K : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop,
      pK_param A M d ≤ 1 ∧
      2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) ≤ 8 * B / (Real.log (d : ℝ)) ^ 3 ∧
      2 * pK_param A M d * (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ)) ≤ 1 / 100 ∧
      0 < ps_param A M d ∧ ps_param A M d ≤ 1 ∧
      3 + 4 * ps_param A M d * (d : ℝ) ≤ 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) ∧
      p₂_param A M d ≤ 1 ∧
      ((1 / 2 : ℝ) * min 1
        (p₂_param A M d * (ct_const * (T_param A M d) ^ t_const))) ^ h_const ≥ β_param d ∧
      p₃_param M d ≤ 1 := by
  have hp1 := eventually_narrowThresh_part1 A B M K hA hB hM hK
  have hc3 := eventually_log_rpow_lt_rpow 4 ((1 : ℝ) / 8) (by norm_num) 1
  have hc5 := eventually_const_lt_rpow_log ((1 : ℝ) / 2) (by norm_num) (100000 * B * M)
  have hc6 := eventually_log_rpow_lt_rpow ((3 : ℝ) / 2) 1 one_pos 1000
  have hc7 := eventually_const_lt_rpow_log ((1 : ℝ) / 16) (by norm_num)
    ((400 / ct_const) ^ h_const)
  filter_upwards [hp1, hc3, hc5, hc6, hc7] with d h1 hL48 hBM hL32 hct
  rcases h1 with ⟨hd16, hL100, hLL10, _, hΔ_ge, _, _, _, hD16, hD_d3, _, _, _, _, _, _, _, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hLpos : 0 < Real.log (d : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  have hDpos : (0 : ℝ) < (D_param A M d : ℝ) := by exact_mod_cast (by omega : 0 < D_param A M d)
  have hΔpos : (0 : ℝ) < (Δ_param A d : ℝ) := by exact_mod_cast (by omega : 0 < Δ_param A d)
  have hε_pos : 0 < ε_param d := Real.rpow_pos_of_pos hLpos _
  have hb_pos : 0 < b_const := by unfold b_const; rw [kappa7_eq]; norm_num
  have hLb_pos : 0 < (Real.log (d : ℝ)) ^ b_const := Real.rpow_pos_of_pos hLpos _
  have hLb_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ b_const := Real.one_le_rpow hL_ge1 hb_pos.le
  have hT_le_D : T_param A M d ≤ (D_param A M d : ℝ) := div_le_self hDpos.le hLb_ge1
  have hlogD_le : Real.log (D_param A M d : ℝ) ≤ 3 * Real.log (d : ℝ) := by
    have hD3 : (D_param A M d : ℝ) ≤ (d : ℝ) ^ 3 := by linarith
    calc Real.log (D_param A M d : ℝ) ≤ Real.log ((d : ℝ) ^ 3) := Real.log_le_log hDpos hD3
      _ = 3 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogD1_le : Real.log ((D_param A M d : ℝ) + 1) ≤ 3 * Real.log (d : ℝ) := by
    have hD1r : (1 : ℝ) ≤ (D_param A M d : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_param A M d)
    have hD1 : (D_param A M d : ℝ) + 1 ≤ (d : ℝ) ^ 3 := by linarith
    calc Real.log ((D_param A M d : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hD1
      _ = 3 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
  have hpK_mul_d : pK_param A M d * (d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 2 := by
    unfold pK_param θ_param CK_const L0_const
    have hne : Real.log (Real.log (d : ℝ)) ≠ 0 := by linarith
    have heq : 40 * Real.log (D_param A M d : ℝ) /
        (100 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) * (d : ℝ)) * (d : ℝ) =
        (40 * Real.log (D_param A M d : ℝ) * Real.log (d : ℝ)) /
          (100 * Real.log (Real.log (d : ℝ))) := by
      field_simp [hd_pos.ne', hLpos.ne', hne]
    rw [heq, div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hlogD_le hLpos.le
    have h2 : 120 * (Real.log (d : ℝ)) ^ 2 ≤ 2 * (Real.log (d : ℝ)) ^ 2 *
        (100 * Real.log (Real.log (d : ℝ))) := by
      have hL2_nn : 0 ≤ (Real.log (d : ℝ)) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hLL10 hL2_nn
      linarith only [hmul, hL2_nn,
        show 2 * (Real.log (d : ℝ)) ^ 2 * (100 * Real.log (Real.log (d : ℝ))) =
          200 * ((Real.log (d : ℝ)) ^ 2 * Real.log (Real.log (d : ℝ))) by ring]
    linarith [show Real.log (d : ℝ) * Real.log (d : ℝ) = (Real.log (d : ℝ)) ^ 2 by ring]
  have hL4_d18 : (Real.log (d : ℝ)) ^ 4 ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := hL48.le
    rw [one_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hpK_le1 : pK_param A M d ≤ 1 := by
    have hL2_lt_d : 2 * (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by
      have h4_le : 2 * (Real.log (d : ℝ)) ^ 2 ≤ (Real.log (d : ℝ)) ^ 4 := by
        have hsq : (2 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 :=
          (by norm_num : (2 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hL100 2)
        have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (Real.log (d : ℝ)) ^ 2 by positivity)
        linarith [show (Real.log (d : ℝ)) ^ 2 * (Real.log (d : ℝ)) ^ 2 =
          (Real.log (d : ℝ)) ^ 4 by ring]
      have hd18 : (d : ℝ) ^ ((1 : ℝ) / 8) ≤ (d : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num : (1 : ℝ) / 8 ≤ 1)
      exact (h4_le.trans hL4_d18).trans hd18
    have hdiv := div_le_div_of_nonneg_right (hpK_mul_d.trans hL2_lt_d) hd_pos.le
    simpa [mul_div_cancel_right₀ _ hd_pos.ne', div_self hd_pos.ne'] using hdiv
  have hscale2_cost : 2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) ≤
      8 * B / (Real.log (d : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hprod : (d : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (d : ℝ)) ^ 4 ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hL4_d18
        (show 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 8) by positivity)
      rw [← Real.rpow_add hd_pos, show (-(1 : ℝ) / 8) + (1 : ℝ) / 8 = 0 by ring,
        Real.rpow_zero] at hmul
      exact hmul
    have hgoal : 2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (d : ℝ)) ^ 3 =
        2 * B * ((d : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (d : ℝ)) ^ 4) := by ring
    rw [hgoal]
    have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * B by positivity)
    linarith
  have hfam1_cost :
      2 * pK_param A M d * (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ)) ≤ 1 / 100 := by
    have hrew : 2 * pK_param A M d * (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ)) =
        (pK_param A M d * (d : ℝ)) * (16 * B * M / (Real.log (d : ℝ)) ^ 3) := by ring
    rw [hrew]
    have h1 : (pK_param A M d * (d : ℝ)) * (16 * B * M / (Real.log (d : ℝ)) ^ 3) ≤
        (2 * (Real.log (d : ℝ)) ^ 2) * (16 * B * M / (Real.log (d : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_right hpK_mul_d (by positivity)
    have h2 : (2 * (Real.log (d : ℝ)) ^ 2) * (16 * B * M / (Real.log (d : ℝ)) ^ 3) =
        32 * B * M / Real.log (d : ℝ) := by field_simp [hLpos.ne']; ring
    have hL_big : 3200 * B * M ≤ Real.log (d : ℝ) := by
      have hsq : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (d : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
      have hBM_nn : 0 ≤ B * M := by positivity
      linarith
    have h3 : 32 * B * M / Real.log (d : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hLpos]; linarith
    linarith
  have hps_pos : 0 < ps_param A M d := by
    unfold ps_param Cs_const
    have hlogpos : 0 < Real.log ((D_param A M d : ℝ) + 1) := Real.log_pos (by linarith)
    positivity
  have hε2_inv : ((ε_param d) ^ 2)⁻¹ = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) := by
    unfold ε_param
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le,
      show -(1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = -((1 : ℝ) / 2) by norm_num,
      Real.rpow_neg hLpos.le, inv_inv]
  have hps_mul_d : ps_param A M d * (d : ℝ) ≤ 360 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := by
    unfold ps_param Cs_const
    have heq : 120 * Real.log ((D_param A M d : ℝ) + 1) / ((ε_param d) ^ 2 * (d : ℝ)) * (d : ℝ) =
        120 * Real.log ((D_param A M d : ℝ) + 1) * ((ε_param d) ^ 2)⁻¹ := by
      field_simp [hd_pos.ne', hε_pos.ne']
    rw [heq, hε2_inv]
    have hprod : Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) =
        (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := by
      rw [mul_comm, ← Real.rpow_add_one hLpos.ne']; congr 1; norm_num
    have h1 := mul_le_mul_of_nonneg_right hlogD1_le
      (show 0 ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) by positivity)
    linarith [show 3 * Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) =
      3 * (Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2)) by ring]
  have hps_le1 : ps_param A M d ≤ 1 := by
    have hL32' : 1000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) < (d : ℝ) := by
      simpa [Real.rpow_one] using hL32
    have hle : ps_param A M d * (d : ℝ) ≤ (d : ℝ) := by
      have hnn : 0 ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
      linarith only [hps_mul_d, hL32', hnn]
    have hdiv := div_le_div_of_nonneg_right hle hd_pos.le
    simpa [mul_div_cancel_right₀ _ hd_pos.ne', div_self hd_pos.ne'] using hdiv
  have hmseed_coef : 3 + 4 * ps_param A M d * (d : ℝ) ≤
      2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hge1 : 1 ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL_ge1 (by norm_num)
    linarith
  have hp₂_le1 : p₂_param A M d ≤ 1 := by
    unfold p₂_param c0_const
    have hDt_pos : (0 : ℝ) < (D_param A M d : ℝ) ^ t_const := pow_pos hDpos t_const
    have hden_pos : 0 < (h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ) *
        (D_param A M d : ℝ) ^ t_const := by
      have hh : (0 : ℝ) < (h_const : ℝ) := by unfold h_const; norm_num
      exact mul_pos (mul_pos (mul_pos hh (mul_pos (by linarith) hd_pos)) hΔpos) hDt_pos
    rw [div_le_one hden_pos]
    have h1 : (D_param A M d : ℝ) ≤ (D_param A M d : ℝ) ^ t_const := by
      have hD1 : (1 : ℝ) ≤ (D_param A M d : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_param A M d)
      simpa using pow_le_pow_right₀ hD1 (show 1 ≤ t_const by unfold t_const; norm_num)
    have h2 : (1 : ℝ) ≤ (h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h_const : ℝ) := by unfold h_const; norm_num
      have hMd1 : (1 : ℝ) ≤ M * (d : ℝ) := one_le_mul_of_one_le_of_one_le hM hd_ge1
      have hΔ1 : (1 : ℝ) ≤ (Δ_param A d : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ_param A d)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh1 hMd1) hΔ1
    have h3 : (D_param A M d : ℝ) ^ t_const ≤
        (h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ) * (D_param A M d : ℝ) ^ t_const := by
      have := mul_le_mul_of_nonneg_right h2 hDt_pos.le; linarith
    linarith
  have hβ_le : ((1 / 2 : ℝ) * min 1
      (p₂_param A M d * (ct_const * (T_param A M d) ^ t_const))) ^ h_const ≥ β_param d := by
    have hprod_eq : p₂_param A M d * (ct_const * (T_param A M d) ^ t_const) =
        ct_const * c0_const *
          ((D_param A M d : ℝ) / ((h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ))) *
          ((Real.log (d : ℝ)) ^ b_const)⁻¹ ^ (t_const + 1) := by
      unfold p₂_param T_param
      rw [div_pow, inv_pow, pow_succ]
      field_simp [hDpos.ne', hLb_pos.ne', hΔpos.ne', hd_pos.ne',
        (show (h_const : ℝ) ≠ 0 by unfold h_const; norm_num),
        (show M ≠ 0 by linarith)]
    have hD_ratio : (1 / 2 : ℝ) ≤
        (D_param A M d : ℝ) / ((h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ)) := by
      rw [le_div_iff₀ (by
        have hh : (0 : ℝ) < (h_const : ℝ) := by unfold h_const; norm_num
        exact mul_pos (mul_pos hh (mul_pos (by linarith) hd_pos)) hΔpos)]
      have hDceil : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤ (D_param A M d : ℝ) := Nat.le_ceil _
      have hh32 : (h_const : ℝ) = 32 := by unfold h_const; norm_num
      rw [hh32]; linarith
    have hLb_pow : ((Real.log (d : ℝ)) ^ b_const)⁻¹ ^ (t_const + 1) =
        (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) := by
      rw [← Real.rpow_neg hLpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1; ring
    have hbase_ge : (ct_const / 200) * (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) ≤
        p₂_param A M d * (ct_const * (T_param A M d) ^ t_const) := by
      rw [hprod_eq, hLb_pow]
      have hct0 : 0 < ct_const := ct_const_pos
      have hc0 : c0_const = 1 / 100 := rfl
      rw [hc0]
      have h1 : ct_const * (1 / 100 : ℝ) * (1 / 2 : ℝ) ≤
          ct_const * (1 / 100 : ℝ) *
            ((D_param A M d : ℝ) / ((h_const : ℝ) * (M * (d : ℝ)) * (Δ_param A d : ℝ))) :=
        mul_le_mul_of_nonneg_left hD_ratio (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg hLpos.le (-((t_const + 1 : ℕ) : ℝ) * b_const))
      linarith [show ct_const * (1 / 100 : ℝ) * (1 / 2 : ℝ) *
        (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) =
        (ct_const / 200) * (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) by ring]
    have hbase_le1 : (ct_const / 200) *
        (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) ≤ 1 := by
      have hct1 : ct_const ≤ 1 := by
        unfold ct_const t_const
        have hfact : (1 : ℝ) ≤ ((128 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 128
        have hpow8 : (1 : ℝ) ≤ (8 : ℝ) ^ 128 := one_le_pow₀ (by norm_num)
        have hden : (2 : ℝ) ≤ 2 * ((128 : ℕ).factorial : ℝ) * (8 : ℝ) ^ 128 := by
          have := one_le_mul_of_one_le_of_one_le hfact hpow8; linarith
        rw [div_le_one (by linarith)]; linarith
      have hrp1 : (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 ?_
        have : 0 ≤ ((t_const + 1 : ℕ) : ℝ) * b_const := mul_nonneg (Nat.cast_nonneg _) hb_pos.le
        linarith
      have hct0 : 0 ≤ ct_const := ct_const_pos.le
      have hmul := mul_le_mul (show ct_const / 200 ≤ 1 by linarith) hrp1
        (Real.rpow_nonneg hLpos.le _) (by norm_num)
      linarith
    have hmin_ge : (ct_const / 400) *
        (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) ≤
        (1 / 2 : ℝ) * min 1 (p₂_param A M d * (ct_const * (T_param A M d) ^ t_const)) := by
      have : (ct_const / 200) * (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const) ≤
          min 1 (p₂_param A M d * (ct_const * (T_param A M d) ^ t_const)) :=
        le_min hbase_le1 hbase_ge
      linarith
    have hpow_ge := pow_le_pow_left₀
      (mul_nonneg (div_nonneg ct_const_pos.le (by norm_num)) (Real.rpow_nonneg hLpos.le _))
      hmin_ge h_const
    rw [mul_pow, ← Real.rpow_natCast ((Real.log (d : ℝ)) ^ _) h_const,
      ← Real.rpow_mul hLpos.le] at hpow_ge
    refine le_trans ?_ hpow_ge
    unfold β_param
    have hct_inv : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 16) ≤ (ct_const / 400) ^ h_const := by
      have hct0 : 0 < ct_const := ct_const_pos
      rw [show (-(1 : ℝ) / 16) = -((1 : ℝ) / 16) by ring, Real.rpow_neg hLpos.le]
      have hbase_pos : 0 < (400 / ct_const) ^ h_const := pow_pos (div_pos (by norm_num) hct0) _
      have h1 : ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 16))⁻¹ ≤ ((400 / ct_const) ^ h_const)⁻¹ :=
        inv_anti₀ hbase_pos hct.le
      have h2 : ((400 / ct_const) ^ h_const)⁻¹ = (ct_const / 400) ^ h_const := by
        rw [← inv_pow, inv_div]
      linarith
    have hexp_ge : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 16) ≤
        (Real.log (d : ℝ)) ^ (-((t_const + 1 : ℕ) : ℝ) * b_const * (h_const : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
      unfold t_const b_const h_const; rw [kappa7_eq]; norm_num
    have hsplit : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) =
        (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 16) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 16) := by
      rw [← Real.rpow_add hLpos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul hct_inv hexp_ge (Real.rpow_nonneg hLpos.le _)
      (pow_nonneg (div_nonneg ct_const_pos.le (by norm_num)) _)
  have hp₃_le1 : p₃_param M d ≤ 1 := by
    unfold p₃_param c0_const
    rw [div_le_one (mul_pos (by linarith) hd_pos)]
    have hMd : (1 : ℝ) ≤ M * (d : ℝ) := one_le_mul_of_one_le_of_one_le hM hd_ge1
    linarith
  exact ⟨hpK_le1, hscale2_cost, hfam1_cost, hps_pos, hps_le1, hmseed_coef, hp₂_le1, hβ_le, hp₃_le1⟩

/-- Helper: `∀ᶠ d` ratio and `θ/ε` bounds (part 3a) for `NarrowThresh`. -/
private lemma eventually_narrowThresh_part3a (A B M K : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop,
      2 * θ_param d / ε_param d ≤ 1 / 4 ∧
      θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤ 1 / 4 ∧
      θ_param d / ε_param d ≤ β_param d / (32 * A * (Real.log (d : ℝ)) ^ kappa7) ∧
      θ_param d / 6 ≤ 1 / 4 ∧
      1 ≤ θ_param d * (d : ℝ) ^ 2 / 84 ∧
      34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 *
        (7 / θ_param d) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) ≤ (d : ℝ) ^ ((7 : ℝ) / 4) ∧
      Real.log (68 * A * M) + kappa7 * Real.log (Real.log (d : ℝ)) + 2 +
        Real.log (Real.log (Real.log (d : ℝ))) + K + 10 ≤
        (20 / 7 : ℝ) * Real.log (Real.log (d : ℝ)) ∧
      (((s_param d : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) * 2) / (d : ℝ) ≤ 1 ∧
      Real.log (34 * A * M) + 6 + Real.log (Real.log (Real.log (d : ℝ))) + K + 4 ≤
        7 * kappa7 * Real.log (Real.log (d : ℝ)) ∧
      θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤
        (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) := by
  have hp1 := eventually_narrowThresh_part1 A B M K hA hB hM hK
  have h1 := eventually_log_log_lt_rpow_log ((1 : ℝ) / 8) (by norm_num) (6400 * A * M)
  have h2 := eventually_log_rpow_lt_rpow (1 + kappa7) ((1 : ℝ) / 4) (by norm_num) (1000 * A * M)
  have h3 := eventually_log_log_log_lt_mul_log_log kappa7 (by rw [kappa7_eq]; norm_num)
  have h4 := eventually_const_lt_log_log ((Real.log (68 * A * M) + K + 20) / kappa7)
  have h5 := eventually_log_rpow_lt_rpow ((5 : ℝ) / 4) 1 one_pos 100
  have h10 := eventually_const_lt_rpow_log ((1 : ℝ) / 4) (by norm_num) (20000 * M)
  filter_upwards [hp1, h1, h2, h3, h4, h5, h10] with d hp1 hLL18 hrep_d hLLL hLL_big hL54 hL14_M
  rcases hp1 with ⟨hd16, hL100, hLL10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hLpos : 0 < Real.log (d : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  have hkap_pos : 0 < kappa7 := by rw [kappa7_eq]; norm_num
  have hθ_pos : 0 < θ_param d := by unfold θ_param L0_const; positivity
  have hε_pos : 0 < ε_param d := Real.rpow_pos_of_pos hLpos _
  have hθε_eq : θ_param d / ε_param d =
      100 * Real.log (Real.log (d : ℝ)) * (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) := by
    unfold θ_param ε_param L0_const
    have hεinv : (Real.log (d : ℝ) ^ (-(1 : ℝ) / 4))⁻¹ = Real.log (d : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hLpos.le, inv_inv]
    have hcomb : (Real.log (d : ℝ))⁻¹ * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) =
        (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; norm_num
    rw [div_eq_mul_inv, hεinv, div_eq_mul_inv, mul_assoc, hcomb]
  have hA_θε_le : θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤
      (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) := by
    have hrew : θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d =
        (θ_param d / ε_param d) * A * (Real.log (d : ℝ)) ^ kappa7 := by ring
    rw [hrew, hθε_eq]
    have h1' : 100 * Real.log (Real.log (d : ℝ)) * A ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := by
      have hAM : 100 * A ≤ 6400 * A * M := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ A by positivity); linarith
      have := mul_le_mul_of_nonneg_right hAM (show 0 ≤ Real.log (Real.log (d : ℝ)) by linarith)
      linarith
    have h2' : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) * (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) *
        (Real.log (d : ℝ)) ^ kappa7 ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by rw [kappa7_eq]; norm_num)
    have hmul := mul_le_mul_of_nonneg_right h1'
      (show 0 ≤ (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) * (Real.log (d : ℝ)) ^ kappa7 by positivity)
    linarith [show 100 * Real.log (Real.log (d : ℝ)) * (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) * A *
      (Real.log (d : ℝ)) ^ kappa7 =
      (100 * Real.log (Real.log (d : ℝ)) * A) *
      ((Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) * (Real.log (d : ℝ)) ^ kappa7) by ring,
      show (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) *
      ((Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) * (Real.log (d : ℝ)) ^ kappa7) =
      (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) * (Real.log (d : ℝ)) ^ (-(3 : ℝ) / 4) *
      (Real.log (d : ℝ)) ^ kappa7 by ring]
  have hL_m12_le : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 1 / 10 := by
    have h1' : (10 : ℝ) ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) := by
      have h10 : (10 : ℝ) = ((100 : ℝ)) ^ ((1 : ℝ) / 2) := by norm_num
      rw [h10]; exact Real.rpow_le_rpow (by norm_num) hL100 (by norm_num)
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hLpos.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 10) h1'
    linarith
  have hkap_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ kappa7 := Real.one_le_rpow hL_ge1 hkap_pos.le
  have hθ_eps : 2 * θ_param d / ε_param d ≤ 1 / 4 := by
    have h1' : θ_param d / ε_param d ≤ θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d := by
      rw [div_le_div_iff_of_pos_right hε_pos]
      have hAK : 1 ≤ A * (Real.log (d : ℝ)) ^ kappa7 := one_le_mul_of_one_le_of_one_le hA hkap_ge1
      have := mul_le_mul_of_nonneg_left hAK hθ_pos.le
      linarith [show θ_param d * (A * (Real.log (d : ℝ)) ^ kappa7) =
        θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 by ring]
    linarith [show 2 * θ_param d / ε_param d = 2 * (θ_param d / ε_param d) by ring]
  have hθ_Δ_eps : θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d ≤ 1 / 4 := by linarith
  have hθ_u_fam2 : θ_param d / ε_param d ≤
      β_param d / (32 * A * (Real.log (d : ℝ)) ^ kappa7) := by
    rw [le_div_iff₀ (by positivity)]
    have hrew : θ_param d / ε_param d * (32 * A * (Real.log (d : ℝ)) ^ kappa7) =
        32 * (θ_param d * A * (Real.log (d : ℝ)) ^ kappa7 / ε_param d) := by ring
    rw [hrew]; unfold β_param
    have h32 : 32 * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) := by
      have h1' : (32 : ℝ) ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 8) := by
        have h2' : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 8) :=
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1'
        (show 0 ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) by positivity)
      rw [← Real.rpow_add hLpos,
        show (3 : ℝ) / 8 + -(1 : ℝ) / 2 = -(1 : ℝ) / 8 by norm_num] at hmul
      linarith
    linarith
  have hθ_6_le : θ_param d / 6 ≤ 1 / 4 := by
    have hε1 : ε_param d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by norm_num)
    have hθle : θ_param d ≤ θ_param d / ε_param d := by
      rw [le_div_iff₀ hε_pos]
      have := mul_le_mul_of_nonneg_left hε1 hθ_pos.le; linarith
    linarith [show 2 * θ_param d / ε_param d = 2 * (θ_param d / ε_param d) by ring]
  have hj_ge_1 : 1 ≤ θ_param d * (d : ℝ) ^ 2 / 84 := by
    have hL_le_d : Real.log (d : ℝ) ≤ (d : ℝ) :=
      (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
    unfold θ_param L0_const
    have h1' : 100 * 10 / Real.log (d : ℝ) * (d : ℝ) ^ 2 / 84 ≤
        100 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) * (d : ℝ) ^ 2 / 84 := by
      gcongr
    have h2' : 1000 / Real.log (d : ℝ) * (d : ℝ) ^ 2 / 84 ≥ 1000 * (d : ℝ) / 84 := by
      rw [ge_iff_le]
      have hdiv : (d : ℝ) ≤ (d : ℝ) ^ 2 / Real.log (d : ℝ) := by
        rw [le_div_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hL_le_d hd_pos.le
        linarith [show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
      have heq : 1000 / Real.log (d : ℝ) * (d : ℝ) ^ 2 / 84 =
          (1000 / 84) * ((d : ℝ) ^ 2 / Real.log (d : ℝ)) := by ring
      rw [heq]; linarith
    have hd16r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
    linarith
  have hrep_ratio : 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 *
      (7 / θ_param d) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) ≤ (d : ℝ) ^ ((7 : ℝ) / 4) := by
    have h7θ : 7 / θ_param d ≤ Real.log (d : ℝ) := by
      rw [div_le_iff₀ hθ_pos]
      unfold θ_param L0_const
      have hrew : Real.log (d : ℝ) * (100 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) =
          100 * Real.log (Real.log (d : ℝ)) := by field_simp [hLpos.ne']
      rw [hrew]; linarith
    have h1' : 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 *
        (7 / θ_param d) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) ≤
        136 * A * M * (Real.log (d : ℝ)) ^ (1 + kappa7) *
          ((d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
      have hrp : (Real.log (d : ℝ)) ^ kappa7 * Real.log (d : ℝ) =
          (Real.log (d : ℝ)) ^ (1 + kappa7) := by
        rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left h7θ
        (show 0 ≤ 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (show 0 ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hlhs : 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 *
          Real.log (d : ℝ) * (4 * (d : ℝ) ^ ((1 : ℝ) / 2)) =
          136 * A * M * (Real.log (d : ℝ)) ^ (1 + kappa7) *
            ((d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← hrp]; ring
      linarith
    have h2' : 136 * A * M * (Real.log (d : ℝ)) ^ (1 + kappa7) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
      have hnn : 0 ≤ A * M * (Real.log (d : ℝ)) ^ (1 + kappa7) := by positivity
      linarith
    have h3' : (d : ℝ) ^ ((1 : ℝ) / 4) * ((d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2)) =
        (d : ℝ) ^ ((7 : ℝ) / 4) := by
      have hmul : (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [mul_comm, ← Real.rpow_add_one hd_pos.ne']; congr 1; norm_num
      rw [hmul, ← Real.rpow_add hd_pos]; congr 1; norm_num
    have h4' := mul_le_mul_of_nonneg_right h2'
      (show 0 ≤ (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) by positivity)
    linarith
  have hrep_exp : Real.log (68 * A * M) + kappa7 * Real.log (Real.log (d : ℝ)) + 2 +
      Real.log (Real.log (Real.log (d : ℝ))) + K + 10 ≤
      (20 / 7 : ℝ) * Real.log (Real.log (d : ℝ)) := by
    have hbig : Real.log (68 * A * M) + K + 20 ≤ kappa7 * Real.log (Real.log (d : ℝ)) := by
      have := (div_lt_iff₀ hkap_pos).mp hLL_big; linarith
    have hk : 3 * kappa7 ≤ 20 / 7 := by rw [kappa7_eq]; norm_num
    have := mul_le_mul_of_nonneg_right hk (show 0 ≤ Real.log (Real.log (d : ℝ)) by linarith)
    linarith
  have htup_pref : (((s_param d : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) * 2) /
      (d : ℝ) ≤ 1 := by
    have hs_up : (s_param d : ℝ) ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by
      unfold s_param ε_param
      have hfl : (Nat.floor ((20 * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 4))⁻¹) : ℝ) ≤
          (20 * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 4))⁻¹ := Nat.floor_le (by positivity)
      have heq : (20 * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 4))⁻¹ =
          (1 / 20 : ℝ) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [mul_inv, show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hLpos.le,
          inv_inv]; ring
      rw [heq] at hfl ⊢
      linarith [show 0 ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) by positivity]
    have h1' : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (d : ℝ) =
        (Real.log (d : ℝ)) ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_add_one hLpos.ne']; congr 1; norm_num
    have h2' : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ ((5 : ℝ) / 4) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
    have h5' : 100 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 4) < (d : ℝ) := by
      simpa [Real.rpow_one] using hL54
    have hmul := mul_le_mul_of_nonneg_right hs_up (show 0 ≤ 6 * Real.log (d : ℝ) by positivity)
    have h6L : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) * (6 * Real.log (d : ℝ)) =
        6 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 4) := by
      rw [← h1']; ring
    have hL54_nn : 0 ≤ (Real.log (d : ℝ)) ^ ((5 : ℝ) / 4) := by positivity
    rw [div_le_one hd_pos]
    linarith only [hmul, h6L, h2', h5', hL54_nn]
  have htup_exp : Real.log (34 * A * M) + 6 + Real.log (Real.log (Real.log (d : ℝ))) + K + 4 ≤
      7 * kappa7 * Real.log (Real.log (d : ℝ)) := by
    have hlog34 : Real.log (34 * A * M) ≤ Real.log (68 * A * M) :=
      Real.log_le_log (by positivity) (by
        have hAM : 0 ≤ A * M := by positivity
        linarith [show 34 * A * M = 34 * (A * M) by ring, show 68 * A * M = 68 * (A * M) by ring])
    have hbig : Real.log (68 * A * M) + K + 20 ≤ kappa7 * Real.log (Real.log (d : ℝ)) := by
      have := (div_lt_iff₀ hkap_pos).mp hLL_big; linarith
    have hnn : 0 ≤ kappa7 * Real.log (Real.log (d : ℝ)) := by positivity
    linarith
  exact ⟨hθ_eps, hθ_Δ_eps, hθ_u_fam2, hθ_6_le, hj_ge_1, hrep_ratio, hrep_exp, htup_pref,
    htup_exp, hA_θε_le⟩

/-- Helper: `∀ᶠ d` Family 2/3 LLL exponent bounds (part 3b) for `NarrowThresh`. -/
private lemma eventually_narrowThresh_part3b (A B M K : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop,
      32 * M * (d : ℝ) ≤ (d : ℝ) ^ 2 / 2 ∧
      2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
        1000 * Real.log (d : ℝ) / (d : ℝ) ≤
        (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) ∧
      10 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) *
        ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7)) ∧
      2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
        100 * Real.log (d : ℝ) / (d : ℝ) ≤ 1 / (6400 * M) ∧
      10 ≤ (d : ℝ) / (6400 * M) ∧
      (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) *
        ((1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2) ≤ 1 / (6400 * M) := by
  have hp1 := eventually_narrowThresh_part1 A B M K hA hB hM hK
  have h1 := eventually_log_log_lt_rpow_log ((1 : ℝ) / 8) (by norm_num) (6400 * A * M)
  have h6 := Filter.eventually_ge_atTop (Nat.ceil (64000 * M) + 64)
  have h7 := eventually_log_rpow_lt_rpow ((21 : ℝ) / 8 + kappa7) ((1 : ℝ) / 2) (by norm_num)
    (65536 * A * 21000 * M)
  have h8 := eventually_log_rpow_lt_rpow ((1 : ℝ) / 8 + kappa7) ((1 : ℝ) / 2) (by norm_num)
    (655360 * A)
  have h9 := eventually_log_rpow_lt_rpow ((5 : ℝ) / 2) 1 one_pos (21000 * 6400 * M)
  have h10 := eventually_const_lt_rpow_log ((1 : ℝ) / 4) (by norm_num) (20000 * M)
  filter_upwards [hp1, h1, h6, h7, h8, h9, h10] with d hp1 hLL18 hdM hfam2a hfam2b hfam3a hL14_M
  rcases hp1 with ⟨hd16, hL100, hLL10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hLpos : 0 < Real.log (d : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  have hdM_r : 64000 * M ≤ (d : ℝ) := by
    have h1' : Nat.ceil (64000 * M) ≤ d := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1')
  have h32Md_le : 32 * M * (d : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
    have h1' : 64 * M ≤ (d : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right h1' hd_pos.le
    linarith [show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
  have hL52 : (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) =
      (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add_one hLpos.ne']; congr 1; norm_num
  have hL_le52 : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have hfam2_exp : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
      1000 * Real.log (d : ℝ) / (d : ℝ) ≤
      (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (d : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hlhs : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
        1000 * Real.log (d : ℝ) / (d : ℝ) ≤
          21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) / (d : ℝ) := by
      have hnum : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) +
          1000 * Real.log (d : ℝ) ≤ 21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
        linarith [show 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) =
          20000 * ((Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) by ring]
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum hd_pos.le
    refine hlhs.trans ?_
    rw [div_le_iff₀ hd_pos]
    have hd12 : (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; norm_num
    have hrhs_eq : (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) =
        (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ ((1 : ℝ) / 2) := by rw [mul_assoc, mul_assoc, hd12, ← mul_assoc]
    rw [hrhs_eq]
    have hcomb : (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) *
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7) =
        (Real.log (d : ℝ)) ^ ((21 : ℝ) / 8 + kappa7) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hinv : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7) = 1 := by
      rw [← Real.rpow_add hLpos]; norm_num
    have h7' : 65536 * A * 21000 * (Real.log (d : ℝ)) ^ ((21 : ℝ) / 8 + kappa7) ≤
        (d : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1' := mul_le_mul_of_nonneg_left hM (show 0 ≤ 65536 * A * 21000 by positivity)
      have h2' := mul_le_mul_of_nonneg_right h1'
        (show 0 ≤ (Real.log (d : ℝ)) ^ ((21 : ℝ) / 8 + kappa7) by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left h7'
      (show 0 ≤ (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) by positivity)
    have hlhs_eq : (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (65536 * A * 21000 * (Real.log (d : ℝ)) ^ ((21 : ℝ) / 8 + kappa7)) =
        21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
      rw [← hcomb]
      have hA0 : A ≠ 0 := by linarith
      calc (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
            (65536 * A * 21000 * ((Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) *
              (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7)))
          = 21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) *
              ((1 / (65536 * A)) * (65536 * A)) *
              ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
                (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7)) := by ring
        _ = 21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
            rw [hinv]; field_simp [hA0]
    linarith
  have hfam2_big : 10 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) *
      ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7)) := by
    have hinv : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7) = 1 := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hfam2b.le
      (show 0 ≤ (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) by positivity)
    have hA0 : A ≠ 0 := by linarith
    have hlhs_eq : 655360 * A * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7) *
        ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7)) = 10 := by
      calc 655360 * A * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7) *
            ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7))
          = (655360 * A * (1 / (65536 * A))) *
              ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
                (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8 + kappa7)) := by ring
        _ = 10 := by rw [hinv]; field_simp [hA0]; ring
    linarith
  have hfam3_exp : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
      100 * Real.log (d : ℝ) / (d : ℝ) ≤ 1 / (6400 * M) := by
    have h9' : 21000 * 6400 * M * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) < (d : ℝ) := by
      simpa [Real.rpow_one] using hfam3a
    rw [← add_div, div_le_div_iff₀ hd_pos (by positivity)]
    have hnum : 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) +
        100 * Real.log (d : ℝ) ≤ 21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) := by
      linarith [show 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) =
        20000 * ((Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) by ring]
    have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 6400 * M by positivity)
    refine hmul.trans ?_
    rw [show 21000 * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) * (6400 * M) =
      21000 * 6400 * M * (Real.log (d : ℝ)) ^ ((5 : ℝ) / 2) by ring]
    linarith only [h9']
  have hfam3_big : 10 ≤ (d : ℝ) / (6400 * M) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hfam3_ent : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) *
      ((1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2) ≤ 1 / (6400 * M) := by
    have h1' : (1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2 ≤
        (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h2' : (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have hAM1 : (1 : ℝ) ≤ 6400 * A * M := by
        have := one_le_mul_of_one_le_of_one_le hA hM; linarith
      have h3' : Real.log (Real.log (d : ℝ)) ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 8) := by
        have := mul_le_mul_of_nonneg_right hAM1 (show 0 ≤ Real.log (Real.log (d : ℝ)) by linarith)
        linarith
      linarith
    have h2' : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) =
        ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_add hLpos, show -(1 : ℝ) / 2 + 1 / 4 = -((1 : ℝ) / 4) by norm_num,
        Real.rpow_neg hLpos.le]
    have h3' : ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ ≤ 1 / (6400 * M) := by
      rw [one_div (6400 * M)]
      exact inv_anti₀ (show (0 : ℝ) < 6400 * M by positivity)
        (show 6400 * M ≤ (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) by linarith only [hL14_M, hM])
    calc (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) *
          ((1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2)
        ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.log (d : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = ((Real.log (d : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ := h2'
      _ ≤ 1 / (6400 * M) := h3'
  exact ⟨h32Md_le, hfam2_exp, hfam2_big, hfam3_exp, hfam3_big, hfam3_ent⟩

/-- Existence of the threshold `d₀(A, B, M, K) ≥ 16` above which `NarrowThresh` holds. -/
private lemma exists_narrowThresh (A B M K : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d, d₀ ≤ d → NarrowThresh A B M K d := by
  have hall := (eventually_narrowThresh_part1 A B M K hA hB hM hK).and
    ((eventually_narrowThresh_part2a A B M K hA hB hM hK).and
      ((eventually_narrowThresh_part2b A B M K hA hB hM hK).and
        ((eventually_narrowThresh_part3a A B M K hA hB hM hK).and
          (eventually_narrowThresh_part3b A B M K hA hB hM hK))))
  rcases Filter.eventually_atTop.mp hall with ⟨d₀, hd₀⟩
  refine ⟨max d₀ 16, le_max_right _ _, fun d hd => ?_⟩
  rcases hd₀ d ((le_max_left _ _).trans hd) with ⟨p1, p2a, p2b, p3a, p3b⟩
  rcases p1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
  rcases p2a with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  rcases p2b with ⟨b13, b14, b15, b16, b17, b18, b19, b20, b21⟩
  rcases p3a with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c15⟩
  rcases p3b with ⟨c10, c11, c12, c13, c14, c16⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩

/-- Arithmetic bridge for `exists_good_type_and_prune` (`havg`). -/
private lemma narrow_good_type_havg {A B M K : ℝ} {d k a J_edges e C_card : ℕ}
    (hA : 1 ≤ A) (hM : 1 ≤ M) (ht : NarrowThresh A B M K d)
    (hk_ge : d + 1 ≤ k) (ha_lo : d * k ≤ 2 * a)
    (hJ_le : (J_edges : ℝ) ≤ M * (d : ℝ) * (e : ℝ)) (he_pos : 1 ≤ e)
    (hC_ge : Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
      Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (C_card : ℝ)) :
    let D := D_param A M d
    let ℓ₂ := ℓ₂_param d
    let s := s_param d
    let θ := θ_param d
    let T := T_param A M d
    let j := Nat.floor (θ * (a : ℝ) / 6)
    (2 * (J_edges : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) * (a : ℝ)) *
      ((((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) +
        (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
        Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
          ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) ≤
      ((e : ℝ) / 16) * (C_card : ℝ) := by
  intro D ℓ₂ s θ T j
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hd_ge16r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht.hd_ge
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [ht.hL_ge]
  have hLL_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith [ht.hlogL_ge]
  have ha_ge_d2 : (d : ℝ) ^ 2 / 2 ≤ (a : ℝ) := by
    have h1 : d * d ≤ 2 * a := (Nat.mul_le_mul_left d (by omega : d ≤ k)).trans ha_lo
    have h2 : (d : ℝ) ^ 2 ≤ 2 * (a : ℝ) := by exact_mod_cast (by simpa [sq] using h1)
    linarith
  have ha_ge128 : (128 : ℝ) ≤ (a : ℝ) := by
    have : (256 : ℝ) ≤ (d : ℝ) ^ 2 :=
      (by norm_num : (256 : ℝ) ≤ 16 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hd_ge16r 2)
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by linarith
  have hk_le_2ad : (k : ℝ) ≤ 2 * (a : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_lo
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by have := ht.hD_ge16; omega : 0 < D)
  have hθ_pos : 0 < θ := by dsimp only [θ]; unfold θ_param L0_const; positivity
  have h32Mda_le : 32 * M * (d : ℝ) * (a : ℝ) ≤ Real.exp (2 * (a : ℝ)) := by
    have h1 : 32 * M * (d : ℝ) ≤ (a : ℝ) := ht.h32Md_le.trans ha_ge_d2
    have h2 : (a : ℝ) ≤ Real.exp (a : ℝ) := by
      have := Real.add_one_le_exp (a : ℝ); linarith
    have h3 : (a : ℝ) * (a : ℝ) ≤ Real.exp (a : ℝ) * Real.exp (a : ℝ) :=
      mul_le_mul h2 h2 ha_pos.le (Real.exp_pos _).le
    rw [← Real.exp_add, show (a : ℝ) + (a : ℝ) = 2 * (a : ℝ) by ring] at h3
    have h4 := mul_le_mul_of_nonneg_right h1 ha_pos.le
    linarith
  have hJ_fac : 2 * (J_edges : ℝ) * (a : ℝ) ≤ ((e : ℝ) / 16) * (32 * M * (d : ℝ) * (a : ℝ)) := by
    have h1 : 2 * (J_edges : ℝ) ≤ ((e : ℝ) / 16) * (32 * M * (d : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ha_pos.le
    linarith [show ((e : ℝ) / 16) * (32 * M * (d : ℝ)) * (a : ℝ) =
      ((e : ℝ) / 16) * (32 * M * (d : ℝ) * (a : ℝ)) by ring]
  have hDka_le : ((D * k : ℕ) : ℝ) / (a : ℝ) ≤
      34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 := by
    have h1 : ((D * k : ℕ) : ℝ) / (a : ℝ) ≤ 2 * (D : ℝ) / (d : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ ha_pos hd_pos]
      have hdk : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_lo
      have := mul_le_mul_of_nonneg_left hdk hD_pos.le
      linarith [show (D : ℝ) * ((d : ℝ) * (k : ℝ)) = (D : ℝ) * (k : ℝ) * (d : ℝ) by ring,
        show (D : ℝ) * (2 * (a : ℝ)) = 2 * (D : ℝ) * (a : ℝ) by ring]
    have h2 : 2 * (D : ℝ) / (d : ℝ) ≤ 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 := by
      rw [div_le_iff₀ hd_pos]
      have h17 := ht.hD_le_17
      linarith [show 34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 * (d : ℝ) =
        2 * (17 * A * M * (d : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ kappa7) by ring]
    exact h1.trans h2
  have h4D_pow : (((4 * D : ℕ) : ℝ) ^ (k - 1)) ≤ Real.exp ((k : ℝ) * (3 * Real.log (d : ℝ))) := by
    have h1 : ((4 * D : ℕ) : ℝ) ≤ Real.exp (3 * Real.log (d : ℝ)) := by
      have heq : Real.exp (3 * Real.log (d : ℝ)) = (d : ℝ) ^ 3 := by
        rw [show (3 : ℝ) * Real.log (d : ℝ) = ((3 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos]
      rw [heq]; exact_mod_cast ht.hD_le_d3
    calc (((4 * D : ℕ) : ℝ) ^ (k - 1))
        ≤ (Real.exp (3 * Real.log (d : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (3 * Real.log (d : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((k : ℝ) * (3 * Real.log (d : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          exact mul_le_mul_of_nonneg_right hle (by positivity)
  have he_nn : (0 : ℝ) ≤ (e : ℝ) / 16 := by positivity
  -- Suffices to show each of the two terms multiplied by (32 M d a * (4 D)^(k-1)) ≤ (1/2) * C_card
  have hgoal_factor :
      (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) *
        ((((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) +
          (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
          Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
            ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) ≤
        (C_card : ℝ) := by
    -- Term A bound: ≤ (1/2) * exp(a * (L - log(log L) - K))
    have hTermA :
        (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) *
          (((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
          Real.log (Real.log (Real.log (d : ℝ))) - K)) := by
      have hj_lo : θ * (a : ℝ) / 7 ≤ (j : ℝ) := by
        have hfl : θ * (a : ℝ) / 6 - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
        have h1 : 1 ≤ θ * (a : ℝ) / 42 := by
          have := ht.hj_ge_1
          have hmul := mul_le_mul_of_nonneg_left ha_ge_d2 hθ_pos.le
          linarith
        linarith
      have hj_hi : (j : ℝ) ≤ θ * (a : ℝ) / 6 := Nat.floor_le (by positivity)
      have hj_ge1 : 1 ≤ j := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) := by
          have := ht.hj_ge_1
          have hmul := mul_le_mul_of_nonneg_left ha_ge_d2 hθ_pos.le
          linarith
        exact_mod_cast h1
      have h2j_r : 2 * (j : ℝ) ≤ (a : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right ht.hθ_6_le ha_pos.le
        linarith [show θ * (a : ℝ) / 6 = θ / 6 * (a : ℝ) by ring]
      have h2j_le : 2 * j ≤ a / 2 := by
        have : 4 * (j : ℝ) ≤ (a : ℝ) := by linarith
        have hnat : 4 * j ≤ a := by exact_mod_cast this
        omega
      have ha2j_ge : (a : ℝ) / 2 ≤ ((a - 2 * j : ℕ) : ℝ) := by
        have hsub : ((a - 2 * j : ℕ) : ℝ) = (a : ℝ) - 2 * (j : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        rw [hsub]; linarith
      have ha2j_ge1 : 1 ≤ a - 2 * j := by
        have : (1 : ℝ) ≤ ((a - 2 * j : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      have hch1 : ((D * k * (ℓ₂ * ℓ₂)).choose j : ℝ) ≤
          Real.exp ((j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ))) := by
        have hc := choose_le_exp_pow (D * k * (ℓ₂ * ℓ₂)) j hj_ge1
        have hrat : ((D * k * (ℓ₂ * ℓ₂) : ℕ) : ℝ) / (j : ℝ) ≤ (d : ℝ) ^ ((7 : ℝ) / 4) := by
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hℓ₂2 : ((ℓ₂ * ℓ₂ : ℕ) : ℝ) ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
            push_cast
            have h1 := mul_le_mul ht.hℓ₂_up ht.hℓ₂_up (Nat.cast_nonneg _) (by positivity)
            have hsq : (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4) =
                (d : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hd_pos]; congr 1; norm_num
            linarith [show (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) =
              4 * ((d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4)) by ring]
          have haj : (a : ℝ) / (j : ℝ) ≤ 7 / θ := by
            rw [div_le_div_iff₀ hj_pos hθ_pos]; linarith
          have hrew : ((D * k * (ℓ₂ * ℓ₂) : ℕ) : ℝ) / (j : ℝ) =
              (((D * k : ℕ) : ℝ) / (a : ℝ)) * ((a : ℝ) / (j : ℝ)) * ((ℓ₂ * ℓ₂ : ℕ) : ℝ) := by
            push_cast; field_simp [ha_pos.ne', hj_pos.ne']
          rw [hrew]
          have h1 := mul_le_mul hDka_le haj (by positivity) (by positivity)
          have h2 := mul_le_mul h1 hℓ₂2 (by positivity) (by positivity)
          exact h2.trans ht.hrep_ratio
        have hbase : Real.exp 1 * ((D * k * (ℓ₂ * ℓ₂) : ℕ) : ℝ) / (j : ℝ) ≤
            Real.exp (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) := by
          rw [Real.exp_add, mul_div_assoc]
          have heq : Real.exp ((7 / 4 : ℝ) * Real.log (d : ℝ)) = (d : ℝ) ^ ((7 : ℝ) / 4) := by
            rw [Real.rpow_def_of_pos hd_pos, mul_comm]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hrat (Real.exp_pos 1).le
        calc ((D * k * (ℓ₂ * ℓ₂)).choose j : ℝ)
            ≤ (Real.exp 1 * ((D * k * (ℓ₂ * ℓ₂) : ℕ) : ℝ) / (j : ℝ)) ^ j := hc
          _ ≤ (Real.exp (1 + (7 / 4 : ℝ) * Real.log (d : ℝ))) ^ j :=
              pow_le_pow_left₀ (by positivity) hbase j
          _ = Real.exp ((j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ))) := by
              rw [← Real.exp_nat_mul]
      have hch2 : ((D * k).choose (a - 2 * j) : ℝ) ≤
          Real.exp (((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
            kappa7 * Real.log (Real.log (d : ℝ)))) := by
        have hc := choose_le_exp_pow (D * k) (a - 2 * j) ha2j_ge1
        have hrat : ((D * k : ℕ) : ℝ) / ((a - 2 * j : ℕ) : ℝ) ≤
            68 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 := by
          have ha2j_pos : (0 : ℝ) < ((a - 2 * j : ℕ) : ℝ) := by linarith
          have h1 : ((D * k : ℕ) : ℝ) / ((a - 2 * j : ℕ) : ℝ) ≤
              2 * (((D * k : ℕ) : ℝ) / (a : ℝ)) := by
            rw [div_le_iff₀ ha2j_pos]
            have h2 := mul_le_mul_of_nonneg_left ha2j_ge
              (show 0 ≤ 2 * (((D * k : ℕ) : ℝ) / (a : ℝ)) by positivity)
            have h3 : 2 * (((D * k : ℕ) : ℝ) / (a : ℝ)) * ((a : ℝ) / 2) = ((D * k : ℕ) : ℝ) := by
              field_simp [ha_pos.ne']
            linarith
          linarith
        have hexp_eq : Real.exp (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
            kappa7 * Real.log (Real.log (d : ℝ))) =
            Real.exp 1 * (68 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
            Real.exp_log hd_pos, Real.rpow_def_of_pos hL_pos, mul_comm kappa7]; ring
        have hbase : Real.exp 1 * ((D * k : ℕ) : ℝ) / ((a - 2 * j : ℕ) : ℝ) ≤
            Real.exp (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
              kappa7 * Real.log (Real.log (d : ℝ))) := by
          rw [hexp_eq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hrat (Real.exp_pos 1).le
        calc ((D * k).choose (a - 2 * j) : ℝ)
            ≤ (Real.exp 1 * ((D * k : ℕ) : ℝ) / ((a - 2 * j : ℕ) : ℝ)) ^ (a - 2 * j) := hc
          _ ≤ (Real.exp (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ)))) ^ (a - 2 * j) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp (((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ)))) := by rw [← Real.exp_nat_mul]
      have h4D_a : (((4 * D : ℕ) : ℝ) ^ (k - 1)) ≤ Real.exp (a : ℝ) := by
        refine h4D_pow.trans (Real.exp_le_exp.mpr ?_)
        have h1 : (k : ℝ) * (3 * Real.log (d : ℝ)) ≤
            (a : ℝ) * (6 * Real.log (d : ℝ) / (d : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hk_le_2ad (show 0 ≤ 3 * Real.log (d : ℝ) by positivity)
          linarith [show 2 * (a : ℝ) / (d : ℝ) * (3 * Real.log (d : ℝ)) =
            (a : ℝ) * (6 * Real.log (d : ℝ) / (d : ℝ)) by ring]
        have h2 : 6 * Real.log (d : ℝ) / (d : ℝ) ≤ 1 := by
          have hpref := ht.htup_pref
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
          have hnum : 6 * Real.log (d : ℝ) ≤
              ((s : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) * 2 := by
            have : 0 ≤ (s : ℝ) * (6 * Real.log (d : ℝ)) := by positivity
            linarith
          exact (div_le_div_of_nonneg_right hnum hd_pos.le).trans hpref
        have := mul_le_mul_of_nonneg_left h2 ha_pos.le
        linarith
      have hhalf_exp : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (a : ℝ) := by
        have := Real.add_one_le_exp (a : ℝ); linarith
      have hsub_eq : ((a - 2 * j : ℕ) : ℝ) = (a : ℝ) - 2 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hlog68_nn : 0 ≤ Real.log (68 * A * M) :=
        Real.log_nonneg (by have := one_le_mul_of_one_le_of_one_le hA hM; linarith)
      have hkap_nn : 0 ≤ kappa7 * Real.log (Real.log (d : ℝ)) := by
        rw [kappa7_eq]; positivity
      have hj_gain : (20 / 7 : ℝ) * (a : ℝ) * Real.log (Real.log (d : ℝ)) ≤
          (j : ℝ) * ((1 / 4 : ℝ) * Real.log (d : ℝ) - 1) := by
        have h1 : (1 / 5 : ℝ) * Real.log (d : ℝ) ≤ (1 / 4 : ℝ) * Real.log (d : ℝ) - 1 := by
          linarith [ht.hL_ge]
        have h2 : (θ * (a : ℝ) / 7) * ((1 / 5 : ℝ) * Real.log (d : ℝ)) =
            (20 / 7 : ℝ) * (a : ℝ) * Real.log (Real.log (d : ℝ)) := by
          dsimp only [θ]; unfold θ_param L0_const; field_simp [hL_pos.ne']; ring
        have h3 := mul_le_mul hj_lo h1 (by positivity) (by positivity)
        linarith
      have hexp_sum :
          2 * (a : ℝ) + (a : ℝ) +
          (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
          ((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
            kappa7 * Real.log (Real.log (d : ℝ))) + (a : ℝ) ≤
          (a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K) := by
        rw [hsub_eq]
        have h1 : (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
            ((a : ℝ) - 2 * (j : ℝ)) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
              kappa7 * Real.log (Real.log (d : ℝ))) ≤
            (a : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
              kappa7 * Real.log (Real.log (d : ℝ))) -
              (j : ℝ) * ((1 / 4 : ℝ) * Real.log (d : ℝ) - 1) := by
          have hnn : 0 ≤ (j : ℝ) * (2 * Real.log (68 * A * M) +
              2 * (kappa7 * Real.log (Real.log (d : ℝ))) + 2) :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith)
          linarith [show (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
            ((a : ℝ) - 2 * (j : ℝ)) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
              kappa7 * Real.log (Real.log (d : ℝ))) =
            (a : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
              kappa7 * Real.log (Real.log (d : ℝ))) -
              (j : ℝ) * ((1 / 4 : ℝ) * Real.log (d : ℝ) - 1) -
              (j : ℝ) * (2 * Real.log (68 * A * M) +
                2 * (kappa7 * Real.log (Real.log (d : ℝ))) + 2) by ring]
        have h2 := mul_le_mul_of_nonneg_left ht.hrep_exp ha_pos.le
        linarith
      calc (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) *
            (((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ)
          ≤ (Real.exp (2 * (a : ℝ)) * Real.exp (a : ℝ)) *
            (Real.exp ((j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ))) *
              Real.exp (((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ))))) := by
            rw [Nat.cast_mul ((D * k * (ℓ₂ * ℓ₂)).choose j)]
            exact mul_le_mul (mul_le_mul h32Mda_le h4D_a (by positivity) (Real.exp_pos _).le)
              (mul_le_mul hch1 hch2 (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = Real.exp (2 * (a : ℝ) + (a : ℝ) +
              (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
              ((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ)))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (a : ℝ) *
            Real.exp (2 * (a : ℝ) + (a : ℝ) +
              (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
              ((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ)))) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hhalf_exp
              (Real.exp_pos (2 * (a : ℝ) + (a : ℝ) +
                (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
                ((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                  kappa7 * Real.log (Real.log (d : ℝ))))).le
        _ = (1 / 2 : ℝ) * Real.exp (2 * (a : ℝ) + (a : ℝ) +
              (j : ℝ) * (1 + (7 / 4 : ℝ) * Real.log (d : ℝ)) +
              ((a - 2 * j : ℕ) : ℝ) * (1 + Real.log (68 * A * M) + Real.log (d : ℝ) +
                kappa7 * Real.log (Real.log (d : ℝ))) + (a : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
              Real.log (Real.log (Real.log (d : ℝ))) - K)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) (by norm_num)
    -- Term B bound: ≤ (1/2) * exp(a * (L - log(log L) - K))
    have hTermB :
        (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) *
          ((((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
          Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
            ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) ≤
        (1 / 2 : ℝ) * Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
          Real.log (Real.log (Real.log (d : ℝ))) - K)) := by
      have hD1_d3 : ((D + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 3 := by
        push_cast; have : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ht.hD_ge16
        linarith [ht.hD_le_d3]
      have hD2_d6 : ((D * D + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 6 := by
        push_cast
        have h1 : (D : ℝ) * (D : ℝ) ≤ ((d : ℝ) ^ 3 / 4) * ((d : ℝ) ^ 3 / 4) := by
          have : (D : ℝ) ≤ (d : ℝ) ^ 3 / 4 := by linarith [ht.hD_le_d3]
          exact mul_le_mul this this hD_pos.le (by positivity)
        have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 6 / 2 := by
          have : (16 : ℝ) ^ 6 ≤ (d : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hd_ge16r 6
          linarith [show (16 : ℝ) ^ 6 = 16777216 by norm_num]
        linarith [show ((d : ℝ) ^ 3 / 4) * ((d : ℝ) ^ 3 / 4) = (d : ℝ) ^ 6 / 16 by ring]
      have hd3_exp : (d : ℝ) ^ 3 = Real.exp (3 * Real.log (d : ℝ)) := by
        rw [show (3 : ℝ) * Real.log (d : ℝ) = ((3 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos]
      have hd6_exp : (d : ℝ) ^ 6 = Real.exp (6 * Real.log (d : ℝ)) := by
        rw [show (6 : ℝ) * Real.log (d : ℝ) = ((6 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos]
      have hpref_k : (((4 * D : ℕ) : ℝ) ^ (k - 1)) *
          ((((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k)) ≤
          Real.exp (a : ℝ) := by
        have h1 : (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k ≤
            Real.exp ((k : ℝ) * ((s : ℝ) * (6 * Real.log (d : ℝ)))) := by
          calc (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k
              ≤ ((Real.exp (6 * Real.log (d : ℝ))) ^ s) ^ k :=
                pow_le_pow_left₀ (by positivity)
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd6_exp ▸ hD2_d6) s) k
            _ = Real.exp ((k : ℝ) * ((s : ℝ) * (6 * Real.log (d : ℝ)))) := by
                rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have h2 : (((D + 1 : ℕ) : ℝ) ^ k) ≤ Real.exp ((k : ℝ) * (3 * Real.log (d : ℝ))) := by
          calc (((D + 1 : ℕ) : ℝ) ^ k)
              ≤ (Real.exp (3 * Real.log (d : ℝ))) ^ k :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hd3_exp ▸ hD1_d3) k
            _ = Real.exp ((k : ℝ) * (3 * Real.log (d : ℝ))) := by rw [← Real.exp_nat_mul]
        have hprod := mul_le_mul h4D_pow (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
        rw [← Real.exp_add, ← Real.exp_add] at hprod
        refine hprod.trans (Real.exp_le_exp.mpr ?_)
        have hsum_k : (k : ℝ) * (3 * Real.log (d : ℝ)) +
            ((k : ℝ) * ((s : ℝ) * (6 * Real.log (d : ℝ))) + (k : ℝ) * (3 * Real.log (d : ℝ))) =
            (k : ℝ) * ((s : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) := by ring
        rw [hsum_k]
        have h3 := mul_le_mul_of_nonneg_right hk_le_2ad
          (show 0 ≤ (s : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ) by positivity)
        have h4 : (2 * (a : ℝ) / (d : ℝ)) *
            ((s : ℝ) * (6 * Real.log (d : ℝ)) + 6 * Real.log (d : ℝ)) =
            (a : ℝ) * ((((s : ℝ) * (6 * Real.log (d : ℝ)) +
              6 * Real.log (d : ℝ)) * 2) / (d : ℝ)) := by
          ring
        rw [h4] at h3
        have h5 := mul_le_mul_of_nonneg_left ht.htup_pref ha_pos.le
        linarith
      have hlog_dka : Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) ≤
          Real.log (34 * A * M) + Real.log (d : ℝ) + kappa7 * Real.log (Real.log (d : ℝ)) := by
        have hpos : 0 < ((D * k : ℕ) : ℝ) / (a : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          push_cast; positivity
        calc Real.log (((D * k : ℕ) : ℝ) / (a : ℝ))
            ≤ Real.log (34 * A * M * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7) :=
              Real.log_le_log hpos hDka_le
          _ = Real.log (34 * A * M) + Real.log (d : ℝ) + kappa7 * Real.log (Real.log (d : ℝ)) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) hd_pos.ne', Real.log_rpow hL_pos]
      have hlog_DT : Real.log ((D : ℝ) / T) = 256 * kappa7 * Real.log (Real.log (d : ℝ)) := by
        have heq : (D : ℝ) / T = (Real.log (d : ℝ)) ^ b_const := by
          dsimp only [T, D]; unfold T_param
          have hD_ne : (D_param A M d : ℝ) ≠ 0 := hD_pos.ne'
          have hLb_pos : 0 < (Real.log (d : ℝ)) ^ b_const := Real.rpow_pos_of_pos hL_pos _
          field_simp [hD_ne, hLb_pos.ne']
        rw [heq, Real.log_rpow hL_pos]; unfold b_const; ring
      have hhalf_exp : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (a : ℝ) := by
        have := Real.add_one_le_exp (a : ℝ); linarith
      have hexp_sum :
          2 * (a : ℝ) + (a : ℝ) +
          ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
            ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) + (a : ℝ) ≤
          (a : ℝ) * (Real.log (d : ℝ) - Real.log (Real.log (Real.log (d : ℝ))) - K) := by
        rw [hlog_DT]
        have h1 := mul_le_mul_of_nonneg_left hlog_dka ha_pos.le
        have h2 := mul_le_mul_of_nonneg_left ht.htup_exp ha_pos.le
        linarith
      have hrew : (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) *
          ((((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
          Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
            ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) =
          (32 * M * (d : ℝ) * (a : ℝ)) *
            ((((4 * D : ℕ) : ℝ) ^ (k - 1)) *
              ((((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k))) *
            Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
              ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) := by ring
      rw [hrew]
      calc (32 * M * (d : ℝ) * (a : ℝ)) *
            ((((4 * D : ℕ) : ℝ) ^ (k - 1)) *
              ((((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k))) *
            Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
              ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))
          ≤ Real.exp (2 * (a : ℝ)) * Real.exp (a : ℝ) *
            Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
              ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h32Mda_le hpref_k (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (2 * (a : ℝ) + (a : ℝ) +
              ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
                ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ (1 / 2 : ℝ) * Real.exp (a : ℝ) *
            Real.exp (2 * (a : ℝ) + (a : ℝ) +
              ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
                ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hhalf_exp
              (Real.exp_pos (2 * (a : ℝ) + (a : ℝ) +
                ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
                  ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)))).le
        _ = (1 / 2 : ℝ) * Real.exp (2 * (a : ℝ) + (a : ℝ) +
              ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
                ((a : ℝ) / 32) * Real.log ((D : ℝ) / T)) + (a : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
              Real.log (Real.log (Real.log (d : ℝ))) - K)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) (by norm_num)
    rw [mul_add]
    linarith
  have hrew2 : (2 * (J_edges : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) * (a : ℝ)) =
      (2 * (J_edges : ℝ) * (a : ℝ)) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) := by ring
  rw [hrew2]
  have hmul1 : (2 * (J_edges : ℝ) * (a : ℝ)) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) ≤
      ((e : ℝ) / 16) * (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) := by
    have := mul_le_mul_of_nonneg_right hJ_fac
      (by positivity : (0 : ℝ) ≤ (((4 * D : ℕ) : ℝ) ^ (k - 1)))
    linarith [show ((e : ℝ) / 16) * (32 * M * (d : ℝ) * (a : ℝ)) * (((4 * D : ℕ) : ℝ) ^ (k - 1)) =
      ((e : ℝ) / 16) * (32 * M * (d : ℝ) * (a : ℝ) * (((4 * D : ℕ) : ℝ) ^ (k - 1))) by ring]
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show (0 : ℝ) ≤
      ((((D * k * (ℓ₂ * ℓ₂)).choose j * (D * k).choose (a - 2 * j) : ℕ) : ℝ) +
        (((D * D + 1 : ℕ) : ℝ) ^ s) ^ k * (((D + 1 : ℕ) : ℝ) ^ k) *
        Real.exp ((a : ℝ) * Real.log (((D * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
          ((a : ℝ) / 32) * Real.log ((D : ℝ) / T))) by positivity)
  have hmul3 := mul_le_mul_of_nonneg_left hgoal_factor he_nn
  linarith

/-- Arithmetic bridge for Family 1 LLL (`exists_family1_coloring`). -/
private lemma narrow_fam1_hlll {A B M K : ℝ} {d k a : ℕ}
    (hM : 1 ≤ M) (ht : NarrowThresh A B M K d) (hk_ge : d + 1 ≤ k)
    (ha_lo : d * k ≤ 2 * a) (ha_hi : 2 * a ≤ Δ_param A d * k) :
    let D := D_param A M d
    let ℓ₂ := ℓ₂_param d
    let θ := θ_param d
    let pK := pK_param A M d
    let x := Real.exp (-pK * θ * (a : ℝ) / 4)
    x ≤ 1 / 2 ∧
    ((a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) : ℕ) : ℝ) * x ≤ 1 / 4 ∧
    2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) * x ≤ pK * θ * (a : ℝ) / 4 := by
  intro D ℓ₂ θ pK x
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hD_ge16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ht.hD_ge16
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; unfold θ_param L0_const
    have hL : 0 < Real.log (d : ℝ) := by linarith [ht.hL_ge]
    have hLL : 0 < Real.log (Real.log (d : ℝ)) := by linarith [ht.hlogL_ge]
    positivity
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := by
    have h1 : Real.exp 1 ≤ (D : ℝ) := (Real.exp_one_lt_d9.le).trans (by linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hcoef : pK * θ * (a : ℝ) / 4 ≥ 5 * (k : ℝ) * Real.log (D : ℝ) := by
    have heq : pK * θ * (a : ℝ) / 4 = 10 * ((a : ℝ) / (d : ℝ)) * Real.log (D : ℝ) := by
      dsimp only [pK, θ, D]; unfold pK_param CK_const
      have hθ_ne : θ_param d ≠ 0 := hθ_pos.ne'
      field_simp [hθ_ne, hd_pos.ne']; ring
    rw [heq]
    have hak : (k : ℝ) / 2 ≤ (a : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hd_pos]
      have : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_lo
      linarith
    have := mul_le_mul_of_nonneg_right hak (show 0 ≤ Real.log (D : ℝ) by linarith)
    linarith
  have hx_le : x ≤ ((D : ℝ) ^ (5 * k))⁻¹ := by
    have h1 : x ≤ Real.exp (-(5 * (k : ℝ) * Real.log (D : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(5 * (k : ℝ) * Real.log (D : ℝ))) = ((D : ℝ) ^ (5 * k))⁻¹ := by
      rw [Real.exp_neg, show 5 * (k : ℝ) * Real.log (D : ℝ) =
        ((5 * k : ℕ) : ℝ) * Real.log (D : ℝ) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log hD_pos]
    linarith
  have hΔ_le_D : (Δ_param A d : ℝ) ≤ (D : ℝ) := by
    have hDceil : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have h1 : (1 : ℝ) ≤ 16 * (M * (d : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 1 ≤ d)
      have := one_le_mul_of_one_le_of_one_le hM hd1; linarith
    have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Δ_param A d))
    linarith
  have hk_ge17 : 17 ≤ k := by have := ht.hd_ge; omega
  have ha_le_Dk : (a : ℝ) ≤ (D : ℝ) * (k : ℝ) := by
    have h1 : 2 * (a : ℝ) ≤ (Δ_param A d : ℝ) * (k : ℝ) := by exact_mod_cast ha_hi
    have := mul_le_mul_of_nonneg_right hΔ_le_D (Nat.cast_nonneg k)
    linarith
  have hk_le_pow : (k : ℝ) ^ 2 ≤ (D : ℝ) ^ k := by
    have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2 : k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h1
    have h3 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    have h4 : 4 ^ k ≤ D ^ k := Nat.pow_le_pow_left (by have := ht.hD_ge16; omega) k
    have h5 : k * k ≤ D ^ k := h2.trans (h3 ▸ h4)
    have h5r : ((k * k : ℕ) : ℝ) ≤ ((D ^ k : ℕ) : ℝ) := by exact_mod_cast h5
    simpa [sq] using h5r
  have hbig_le : 2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) ≤ (D : ℝ) ^ (4 * k) := by
    push_cast
    have h1 : 4 * ((ℓ₂ : ℝ) * (ℓ₂ : ℝ)) ≤ (D : ℝ) ^ 2 := by simpa [sq] using ht.hℓ₂_sq
    have h2 : (D : ℝ) ^ (k - 2) * (D : ℝ) ^ 2 = (D : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
    have h3 : (a : ℝ) * (a : ℝ) ≤ (D : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      have := mul_le_mul ha_le_Dk ha_le_Dk (Nat.cast_nonneg _) (by positivity)
      linarith [show ((D : ℝ) * (k : ℝ)) * ((D : ℝ) * (k : ℝ)) = (D : ℝ) ^ 2 * (k : ℝ) ^ 2 by ring]
    have h4 : (D : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * (D : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hk_le_pow (by positivity)
    have h5 : 2 * ((a : ℝ) * ((a : ℝ) * ((ℓ₂ : ℝ) * (ℓ₂ : ℝ)) * (2 * (D : ℝ) ^ (k - 2)))) =
        ((a : ℝ) * (a : ℝ)) * (4 * ((ℓ₂ : ℝ) * (ℓ₂ : ℝ))) * (D : ℝ) ^ (k - 2) := by ring
    rw [h5]
    calc ((a : ℝ) * (a : ℝ)) * (4 * ((ℓ₂ : ℝ) * (ℓ₂ : ℝ))) * (D : ℝ) ^ (k - 2)
        ≤ ((D : ℝ) ^ 2 * (D : ℝ) ^ k) * (D : ℝ) ^ 2 * (D : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (h3.trans h4) h1 (by positivity) (by positivity)) (by positivity)
      _ = (D : ℝ) ^ 2 * (D : ℝ) ^ k * ((D : ℝ) ^ (k - 2) * (D : ℝ) ^ 2) := by ring
      _ = (D : ℝ) ^ (2 * k + 2) := by rw [h2]; ring
      _ ≤ (D : ℝ) ^ (4 * k) := pow_le_pow_right₀ (by linarith) (by omega)
  have hD_inv : ((D : ℝ) ^ k)⁻¹ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (D : ℝ) ^ k := by
      have : (D : ℝ) ≤ (D : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (D : ℝ)) (by omega : 1 ≤ k)
      linarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hprod_le : 2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) * x ≤ 1 / 4 := by
    have h1 := mul_le_mul hbig_le hx_le (Real.exp_pos _).le (by positivity)
    have h2 : (D : ℝ) ^ (4 * k) * ((D : ℝ) ^ (5 * k))⁻¹ = ((D : ℝ) ^ k)⁻¹ := by
      have hsplit : (D : ℝ) ^ (5 * k) = (D : ℝ) ^ (4 * k) * (D : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]; field_simp [hD_pos.ne']
    rw [h2] at h1
    exact h1.trans hD_inv
  have ha_ge1 : 1 ≤ a := by
    have hdk : 16 * 17 ≤ d * k := Nat.mul_le_mul ht.hd_ge hk_ge17
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ (D : ℝ) ^ (5 * k) := by
      have : (D : ℝ) ≤ (D : ℝ) ^ (5 * k) := by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (D : ℝ)) (by omega : 1 ≤ 5 * k)
      linarith
    have h2 : ((D : ℝ) ^ (5 * k))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    exact hx_le.trans h2
  · have hle : ((a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) : ℕ) : ℝ) ≤
        2 * ((a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) : ℕ) : ℝ) := by
      have hnat : a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)) ≤
          2 * (a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2)))) := by
        have h1 : 1 * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) ≤
            a * (a * (ℓ₂ * ℓ₂) * (2 * D ^ (k - 2))) := Nat.mul_le_mul_right _ ha_ge1
        omega
      exact_mod_cast hnat
    exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans hprod_le
  · have h5k : (1 / 4 : ℝ) ≤ pK * θ * (a : ℝ) / 4 := by
      have hk17 : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge17
      have := mul_le_mul hk17 hlogD_ge1 (by norm_num) (by positivity)
      linarith
    exact hprod_le.trans h5k

/-- Arithmetic bridge for seed LLL (`exists_good_seedConfig`). -/
private lemma narrow_seed_hlll {A B M K : ℝ} {d : ℕ}
    (hM : 1 ≤ M) (ht : NarrowThresh A B M K d) :
    let Δ := Δ_param A d
    let D := D_param A M d
    let ε := ε_param d
    let p_s := ps_param A M d
    let x := Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 24))
    x ≤ 1 / 2 ∧
    ((Δ * Δ + 1 : ℕ) : ℝ) * x ≤ 1 / 4 ∧
    (2 * ((D * D + 1 : ℕ) : ℝ)) * Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) ≤
      x * Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x) := by
  intro Δ D ε p_s x
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hD_ge16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ht.hD_ge16
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hε_pos : 0 < ε := ht.hε_pos
  have hexp_eq : ε ^ 2 * p_s * (d : ℝ) / 24 = 5 * Real.log ((D : ℝ) + 1) := by
    dsimp only [p_s, ε, D]; unfold ps_param Cs_const
    have hε_ne : ε_param d ≠ 0 := hε_pos.ne'
    field_simp [hε_ne, hd_pos.ne']; ring
  have hx_eq : x = (((D : ℝ) + 1) ^ 5)⁻¹ := by
    dsimp only [x]; rw [hexp_eq, Real.exp_neg,
      show 5 * Real.log ((D : ℝ) + 1) = ((5 : ℕ) : ℝ) * Real.log ((D : ℝ) + 1) by norm_num,
      Real.exp_nat_mul, Real.exp_log hD1_pos]
  have hx2_eq : Real.exp (-(ε ^ 2 * p_s * (d : ℝ) / 12)) = x * x := by
    rw [← Real.exp_add]; congr 1; ring
  have hΔ_le_D : (Δ : ℝ) ≤ (D : ℝ) := by
    have hDceil : 16 * (M * (d : ℝ)) * (Δ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have h1 : (1 : ℝ) ≤ 16 * (M * (d : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 1 ≤ d)
      have := one_le_mul_of_one_le_of_one_le hM hd1; linarith
    have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Δ)
    linarith
  have hD2_le : ((D * D + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith only [hD_ge16]
  have hΔ2_le : ((Δ * Δ + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith only [hΔ_le_D, hD_ge16, show (0 : ℝ) ≤ (Δ : ℝ) from Nat.cast_nonneg _]
  have hD1_3 : (16 : ℝ) ≤ ((D : ℝ) + 1) ^ 3 :=
    (by norm_num : (16 : ℝ) ≤ 17 ^ 3).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
  have hD1_2x : ((D : ℝ) + 1) ^ 2 * x ≤ 1 / 16 := by
    rw [hx_eq]
    have h1 : ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 1) ^ 5)⁻¹ = (((D : ℝ) + 1) ^ 3)⁻¹ := by
      field_simp [hD1_pos.ne']
    rw [h1, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hx_eq, inv_le_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ ((D : ℝ) + 1) ^ 5 :=
      (by norm_num : (2 : ℝ) ≤ 17 ^ 5).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
    linarith
  · exact (mul_le_mul_of_nonneg_right hΔ2_le (Real.exp_pos _).le).trans (by linarith)
  · rw [hx2_eq]
    have hx_nn : 0 ≤ x := by rw [hx_eq]; positivity
    have h2D2x : 2 * ((D * D + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hD2_le hx_nn
      linarith
    have hΔx : 2 * ((Δ * Δ : ℕ) : ℝ) * x ≤ 1 / 4 := by
      have h1 : ((Δ * Δ : ℕ) : ℝ) ≤ ((Δ * Δ + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := mul_le_mul_of_nonneg_right (h1.trans hΔ2_le) hx_nn
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x) := by
      have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
      exact h2.trans h1
    have hmul : (2 * ((D * D + 1 : ℕ) : ℝ) * x) * x ≤ (1 / 2 : ℝ) * x :=
      mul_le_mul_of_nonneg_right h2D2x hx_nn
    have hmul2 : (1 / 2 : ℝ) * x ≤ x * Real.exp (-2 * ((Δ * Δ : ℕ) : ℝ) * x) := by
      have := mul_le_mul_of_nonneg_right hexp_ge hx_nn
      linarith
    linarith

/-- Arithmetic bridge for Family 2 LLL (`exists_family2_coloring`). -/
private lemma narrow_fam2_hlll {A B M K : ℝ} {d k a : ℕ}
    (hA : 1 ≤ A) (ht : NarrowThresh A B M K d) (hk_ge : d + 1 ≤ k)
    (ha_lo : d * k ≤ 2 * a) :
    let Δ := Δ_param A d
    let D := D_param A M d
    let ℓ₁ := ℓ₁_param d
    let q := ℓ₂_param d
    let β := β_param d
    let p_s := ps_param A M d
    let m_seed := 3 * (k / (d + 1)) + 2 * Nat.floor (2 * p_s * (k : ℝ))
    let μ₀ : ℝ := β * (a : ℝ) / (16 * (Δ : ℝ))
    let x₂ : ℝ := Real.exp (-μ₀ / (16 * ((q * q : ℕ) : ℝ)))
    let R_var : ℕ := q * ((D + 1) * (m_seed * k * (8 * D * D) ^ m_seed))
    let S_sz : ℕ := k * (h_const * ℓ₁ * D ^ t_const)
    x₂ ≤ 1 / 2 ∧
    (R_var : ℝ) * x₂ ≤ 1 / 4 ∧
    Real.exp (-μ₀ / (8 * ((q * q : ℕ) : ℝ))) ≤
      x₂ * Real.exp (-2 * ((S_sz * R_var : ℕ) : ℝ) * x₂) := by
  intro Δ D ℓ₁ q β p_s m_seed μ₀ x₂ R_var S_sz
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hd_ge16r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht.hd_ge
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [ht.hL_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have := ht.hd_ge; have := ht.hΔ_ge_d; exact_mod_cast (by omega : 0 < Δ)
  have hΔ_up : (Δ : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 :=
    Nat.floor_le (by positivity)
  have hq_sq : ((q * q : ℕ) : ℝ) ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
    push_cast
    have h1 := mul_le_mul ht.hℓ₂_up ht.hℓ₂_up (Nat.cast_nonneg _) (by positivity)
    have hsq : (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hd_pos]; congr 1; norm_num
    linarith [show (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) =
      4 * ((d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4)) by ring]
  have hq_pos : (0 : ℝ) < ((q * q : ℕ) : ℝ) := by
    have := ht.hℓ₂_ge1; exact_mod_cast (by positivity : 0 < q * q)
  set E_rate : ℝ := (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
      (d : ℝ) ^ (-(1 : ℝ) / 2)
  have hE_rate_pos : 0 < E_rate := by positivity
  have hμ_rate : E_rate * (k : ℝ) ≤ μ₀ / (32 * ((q * q : ℕ) : ℝ)) := by
    have ha_ge : (d : ℝ) * (k : ℝ) / 2 ≤ (a : ℝ) := by
      have : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_lo
      linarith
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hL_pos _
    have hμ_lo : β * ((d : ℝ) * (k : ℝ) / 2) /
        (16 * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7)) ≤ μ₀ := by
      dsimp only [μ₀]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_ge hβ_pos.le)
        (by positivity) (mul_le_mul_of_nonneg_left hΔ_up (by norm_num))
    have hμ_simp : β * ((d : ℝ) * (k : ℝ) / 2) /
        (16 * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7)) =
        (1 / (32 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) * (k : ℝ) := by
      dsimp only [β]; unfold β_param
      have hdiv : (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8) / (Real.log (d : ℝ)) ^ kappa7 =
          (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) := by
        rw [← Real.rpow_sub hL_pos]
      rw [← hdiv]
      field_simp [hd_pos.ne', (show A ≠ 0 by linarith), (Real.rpow_pos_of_pos hL_pos kappa7).ne']
      ring
    rw [hμ_simp] at hμ_lo
    have h1 : ((1 / (32 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) * (k : ℝ)) /
        (32 * (4 * (d : ℝ) ^ ((1 : ℝ) / 2))) ≤ μ₀ / (32 * ((q * q : ℕ) : ℝ)) :=
      div_le_div₀ (by positivity) hμ_lo (by positivity) (by linarith)
    have h2 : ((1 / (32 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) * (k : ℝ)) /
        (32 * (4 * (d : ℝ) ^ ((1 : ℝ) / 2))) =
        (1 / (4096 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hd_pos.le]
      field_simp [(show A ≠ 0 by linarith), (Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2)).ne']
      ring
    rw [h2] at h1
    have h3 : E_rate * (k : ℝ) ≤ (1 / (4096 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) := by
      dsimp only [E_rate]
      have hcoef : (1 / (65536 * A)) ≤ (1 / (4096 * A)) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
            (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) by
          positivity)
      linarith [show (1 / (65536 * A)) * ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
        (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ)) =
        (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) by ring,
        show (1 / (4096 * A)) * ((Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ)) =
        (1 / (4096 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) by ring]
    exact h3.trans h1
  have hEk_ge10 : 10 ≤ E_rate * (k : ℝ) := by
    have hk_ge_d : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : d ≤ k)
    have hprod : (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; norm_num
    have h1 : E_rate * (d : ℝ) ≤ E_rate * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_ge_d hE_rate_pos.le
    have h2 : E_rate * (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) *
        ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7)) := by
      dsimp only [E_rate]
      calc (1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7) *
            (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ)
          = ((d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ)) *
              ((1 / (65536 * A)) * (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 8 - kappa7)) := by ring
        _ = _ := by rw [hprod]
    linarith [ht.hfam2_big]
  have hmseed_le : (m_seed : ℝ) ≤
      2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * ((k : ℝ) / (d : ℝ)) := by
    dsimp only [m_seed]; push_cast
    have hdiv : ((k / (d + 1) : ℕ) : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h1 : (k / (d + 1)) * d ≤ (k / (d + 1)) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (k / (d + 1)) * (d + 1) ≤ k := Nat.div_mul_le_self k (d + 1)
      exact_mod_cast (h1.trans h2)
    have hfl : ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤ 2 * p_s * (k : ℝ) :=
      Nat.floor_le (by have := ht.hps_pos; positivity)
    have h1 : 3 * ((k / (d + 1) : ℕ) : ℝ) + 2 * ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤
        (3 + 4 * p_s * (d : ℝ)) * ((k : ℝ) / (d : ℝ)) := by
      have hrew : (3 + 4 * p_s * (d : ℝ)) * ((k : ℝ) / (d : ℝ)) =
          3 * ((k : ℝ) / (d : ℝ)) + 4 * p_s * (k : ℝ) := by field_simp [hd_pos.ne']
      rw [hrew]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right ht.hmseed_coef (by positivity))
  have hSR_le : ((S_sz * R_var : ℕ) : ℝ) ≤ Real.exp (E_rate * (k : ℝ)) := by
    have hD_le : (D : ℝ) ≤ (d : ℝ) ^ 3 := by linarith [ht.hD_le_d3]
    have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 3 := by
      push_cast; have : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ht.hD_ge16
      linarith [ht.hD_le_d3]
    have h8D2_le : ((8 * D * D : ℕ) : ℝ) ≤ (d : ℝ) ^ 10 := by
      push_cast
      have h1 : (D : ℝ) * (D : ℝ) ≤ (d : ℝ) ^ 6 := by
        have := mul_le_mul hD_le hD_le (Nat.cast_nonneg _) (by positivity)
        linarith [show (d : ℝ) ^ 3 * (d : ℝ) ^ 3 = (d : ℝ) ^ 6 by ring]
      have h2 : (8 : ℝ) ≤ (d : ℝ) ^ 4 :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hd_ge16r 4)
      calc 8 * (D : ℝ) * (D : ℝ) = 8 * ((D : ℝ) * (D : ℝ)) := by ring
        _ ≤ (d : ℝ) ^ 4 * (d : ℝ) ^ 6 := mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = (d : ℝ) ^ 10 := by ring
    have hpow_m : (((8 * D * D : ℕ) : ℝ) ^ m_seed) ≤
        Real.exp ((m_seed : ℝ) * (10 * Real.log (d : ℝ))) := by
      have hd10 : (d : ℝ) ^ 10 = Real.exp (10 * Real.log (d : ℝ)) := by
        rw [show (10 : ℝ) * Real.log (d : ℝ) = ((10 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos]
      calc (((8 * D * D : ℕ) : ℝ) ^ m_seed)
          ≤ (Real.exp (10 * Real.log (d : ℝ))) ^ m_seed :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hd10 ▸ h8D2_le) m_seed
        _ = Real.exp ((m_seed : ℝ) * (10 * Real.log (d : ℝ))) := by rw [← Real.exp_nat_mul]
    have hpoly_le : ((k * (h_const * ℓ₁ * D ^ t_const) * (q * ((D + 1) * (m_seed * k))) : ℕ) : ℝ) ≤
        Real.exp (1000 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ))) := by
      have h1_d : (q : ℝ) ≤ (d : ℝ) := by
        have h1 := ht.hℓ₂_up
        have h2 : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) / 2 := by
          have hpow4 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (d : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
          have h3 : (2 : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) := by
            have h4 : (2 * (d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (d : ℝ) ^ 4 := by
              rw [mul_pow, hpow4]
              have hd3 : (16 : ℝ) ≤ (d : ℝ) ^ 3 :=
                (by norm_num : (16 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hd_ge16r 3)
              have := mul_le_mul_of_nonneg_right hd3 hd_pos.le
              linarith [show (2 : ℝ) ^ 4 = 16 by norm_num,
                show (d : ℝ) ^ 3 * (d : ℝ) = (d : ℝ) ^ 4 by ring]
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt hd_pos.le (by norm_num : 4 ≠ 0)
            linarith
          linarith
        linarith
      have h2_d : (h_const : ℝ) * (ℓ₁ : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hℓ₁_d : (ℓ₁ : ℝ) ≤ (d : ℝ) := by
          have : 4 * ℓ₁ ≤ d := ht.hℓ₁_le_d; exact_mod_cast (by omega : ℓ₁ ≤ d)
        have hh_d : (h_const : ℝ) ≤ (d : ℝ) := by
          have hh32 : (h_const : ℝ) = 32 := by unfold h_const; norm_num
          have hL : 100 ≤ Real.log (d : ℝ) := ht.hL_ge
          have hld : Real.log (d : ℝ) ≤ (d : ℝ) :=
            (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
          linarith
        have := mul_le_mul hh_d hℓ₁_d (Nat.cast_nonneg _) hd_pos.le
        linarith [show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
      have h3_d : (D : ℝ) ^ t_const ≤ (d : ℝ) ^ (3 * t_const) := by
        calc (D : ℝ) ^ t_const ≤ ((d : ℝ) ^ 3) ^ t_const :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le _
          _ = (d : ℝ) ^ (3 * t_const) := by rw [← pow_mul]
      have hm_le_k : (m_seed : ℝ) ≤ 7 * (k : ℝ) := by
        dsimp only [m_seed]; push_cast
        have hdiv : ((k / (d + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.div_le_self k (d + 1)
        have hfl : ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤ 2 * p_s * (k : ℝ) :=
          Nat.floor_le (by have := ht.hps_pos; positivity)
        have := mul_le_mul_of_nonneg_right ht.hps_le1 hk_pos.le
        linarith
      have hkd_ge1 : (1 : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
        rw [one_le_div hd_pos]; exact_mod_cast (by omega : d ≤ k)
      have h7k3 : 7 * (k : ℝ) ^ 3 ≤ Real.exp (6 * ((k : ℝ) / (d : ℝ)) * Real.log (d : ℝ)) := by
        have hk3_eq : 7 * (k : ℝ) ^ 3 = (7 * (d : ℝ) ^ 3) * ((k : ℝ) / (d : ℝ)) ^ 3 := by
          field_simp [hd_pos.ne']
        rw [hk3_eq]
        have h7d3 : 7 * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ (d : ℝ) by linarith)
            (pow_nonneg hd_pos.le 3)
          linarith [show (d : ℝ) * (d : ℝ) ^ 3 = (d : ℝ) ^ 4 by ring]
        have hd4 : (d : ℝ) ^ 4 = Real.exp (4 * Real.log (d : ℝ)) := by
          rw [show (4 : ℝ) * Real.log (d : ℝ) = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hd_pos]
        have hkd_exp : ((k : ℝ) / (d : ℝ)) ^ 3 ≤ Real.exp (3 * ((k : ℝ) / (d : ℝ))) := by
          have h1 : (k : ℝ) / (d : ℝ) ≤ Real.exp ((k : ℝ) / (d : ℝ)) := by
            have := Real.add_one_le_exp ((k : ℝ) / (d : ℝ)); linarith
          calc ((k : ℝ) / (d : ℝ)) ^ 3 ≤ (Real.exp ((k : ℝ) / (d : ℝ))) ^ 3 :=
                pow_le_pow_left₀ (by positivity) h1 3
            _ = Real.exp (3 * ((k : ℝ) / (d : ℝ))) := by
                rw [← Real.exp_nat_mul]; norm_num
        have hprod := mul_le_mul (h7d3.trans hd4.le) hkd_exp (by positivity) (Real.exp_pos _).le
        rw [← Real.exp_add] at hprod
        refine hprod.trans (Real.exp_le_exp.mpr ?_)
        have h4L : 4 * Real.log (d : ℝ) ≤ 4 * ((k : ℝ) / (d : ℝ)) * Real.log (d : ℝ) := by
          have := mul_le_mul_of_nonneg_right hkd_ge1 (show 0 ≤ 4 * Real.log (d : ℝ) by positivity)
          linarith
        have h3kd : 3 * ((k : ℝ) / (d : ℝ)) ≤ 2 * ((k : ℝ) / (d : ℝ)) * Real.log (d : ℝ) := by
          have := mul_le_mul_of_nonneg_left ht.hL_ge (show 0 ≤ (k : ℝ) / (d : ℝ) by positivity)
          linarith
        linarith
      have hrest : (h_const * ℓ₁ : ℝ) * (D : ℝ) ^ t_const * (q : ℝ) * ((D + 1 : ℕ) : ℝ) ≤
          Real.exp ((3 * t_const + 6 : ℝ) * Real.log (d : ℝ)) := by
        have hprod : (h_const * ℓ₁ : ℝ) * (D : ℝ) ^ t_const * (q : ℝ) * ((D + 1 : ℕ) : ℝ) ≤
            (d : ℝ) ^ (3 * t_const + 6) := by
          have ha1 := mul_le_mul h2_d h3_d (pow_nonneg (Nat.cast_nonneg D) t_const)
            (pow_nonneg hd_pos.le 2)
          have ha2 := mul_le_mul ha1 h1_d (Nat.cast_nonneg q)
            (mul_nonneg (pow_nonneg hd_pos.le 2) (pow_nonneg hd_pos.le (3 * t_const)))
          have ha3 := mul_le_mul ha2 hD1_le (Nat.cast_nonneg (D + 1))
            (mul_nonneg (mul_nonneg (pow_nonneg hd_pos.le 2) (pow_nonneg hd_pos.le (3 * t_const)))
              hd_pos.le)
          have hexp : (d : ℝ) ^ 2 * (d : ℝ) ^ (3 * t_const) * (d : ℝ) * (d : ℝ) ^ 3 =
              (d : ℝ) ^ (3 * t_const + 6) := by
            rw [← pow_add, ← pow_succ, ← pow_add]; congr 1
          linarith
        have hdexp : (d : ℝ) ^ (3 * t_const + 6) =
            Real.exp (((3 * t_const + 6 : ℕ) : ℝ) * Real.log (d : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hd_pos]
        have hcast : ((3 * t_const + 6 : ℕ) : ℝ) = (3 * t_const + 6 : ℝ) := by push_cast; ring
        rw [hcast] at hdexp
        exact hprod.trans hdexp.le
      have hrew : ((k * (h_const * ℓ₁ * D ^ t_const) * (q * ((D + 1) * (m_seed * k))) : ℕ) : ℝ) =
          ((m_seed : ℝ) * (k : ℝ) ^ 2) *
            ((h_const * ℓ₁ : ℝ) * (D : ℝ) ^ t_const * (q : ℝ) * ((D + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      rw [hrew]
      have hmk2 : (m_seed : ℝ) * (k : ℝ) ^ 2 ≤ 7 * (k : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hm_le_k (pow_nonneg hk_pos.le 2)
        linarith [show 7 * (k : ℝ) * (k : ℝ) ^ 2 = 7 * (k : ℝ) ^ 3 by ring]
      have hrest_nn : 0 ≤ (h_const * ℓ₁ : ℝ) * (D : ℝ) ^ t_const * (q : ℝ) * ((D + 1 : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg h_const) (Nat.cast_nonneg ℓ₁))
          (pow_nonneg (Nat.cast_nonneg D) t_const)) (Nat.cast_nonneg q)) (Nat.cast_nonneg (D + 1))
      have hprod := mul_le_mul (hmk2.trans h7k3) hrest hrest_nn (Real.exp_pos _).le
      rw [← Real.exp_add] at hprod
      refine hprod.trans (Real.exp_le_exp.mpr ?_)
      have ht128 : (3 * t_const + 6 : ℝ) = 390 := by unfold t_const; norm_num
      rw [ht128]
      have h390 : 390 * Real.log (d : ℝ) ≤ 390 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hkd_ge1 (show 0 ≤ 390 * Real.log (d : ℝ) by positivity)
        linarith
      linarith
    have hSR_eq : ((S_sz * R_var : ℕ) : ℝ) =
        ((k * (h_const * ℓ₁ * D ^ t_const) * (q * ((D + 1) * (m_seed * k))) : ℕ) : ℝ) *
          (((8 * D * D : ℕ) : ℝ) ^ m_seed) := by
      dsimp only [S_sz, R_var]; push_cast; ring
    rw [hSR_eq]
    have hprod := mul_le_mul hpoly_le hpow_m (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hm1 : (m_seed : ℝ) * (10 * Real.log (d : ℝ)) ≤
        (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) *
          (10 * Real.log (d : ℝ)) / (d : ℝ)) * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hmseed_le (show 0 ≤ 10 * Real.log (d : ℝ) by positivity)
      linarith [show 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * ((k : ℝ) / (d : ℝ)) *
        (10 * Real.log (d : ℝ)) =
        (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) *
          (10 * Real.log (d : ℝ)) / (d : ℝ)) * (k : ℝ) by ring]
    have h2 : 1000 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ)) =
        (1000 * Real.log (d : ℝ) / (d : ℝ)) * (k : ℝ) := by ring
    have h3 := mul_le_mul_of_nonneg_right ht.hfam2_exp hk_pos.le
    dsimp only [E_rate]
    linarith
  have hx₂_le : x₂ ≤ Real.exp (-2 * (E_rate * (k : ℝ))) := by
    dsimp only [x₂]
    exact Real.exp_le_exp.mpr (by
      have : -μ₀ / (16 * ((q * q : ℕ) : ℝ)) = -2 * (μ₀ / (32 * ((q * q : ℕ) : ℝ))) := by ring
      rw [this]; linarith)
  have hSRx : 2 * ((S_sz * R_var : ℕ) : ℝ) * x₂ ≤ 1 / 4 := by
    have h1 := mul_le_mul hSR_le hx₂_le (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, show E_rate * (k : ℝ) + -2 * (E_rate * (k : ℝ)) =
      -(E_rate * (k : ℝ)) by ring] at h1
    have h2 : Real.exp (-(E_rate * (k : ℝ))) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
    have h3 : 2 * Real.exp (-10) ≤ 1 / 4 := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 10) h10
      linarith
    nlinarith
  have hS_ge1 : 1 ≤ S_sz := by
    dsimp only [S_sz]
    have h1 : 1 ≤ k := by omega
    have h2 : 1 ≤ h_const := by unfold h_const; norm_num
    have h3 : 1 ≤ ℓ₁ := by have := ht.hℓ₁_ge2; omega
    have h4 : 1 ≤ D ^ t_const := Nat.one_le_pow _ _ (by have := ht.hD_ge16; omega)
    exact Nat.mul_pos h1 (Nat.mul_pos (Nat.mul_pos h2 h3) h4)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.exp (-2 * (E_rate * (k : ℝ))) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-10) ≤ 1 / 2 := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 10) h10).trans (by norm_num)
    exact hx₂_le.trans (h1.trans h2)
  · have hR_le : (R_var : ℝ) ≤ ((S_sz * R_var : ℕ) : ℝ) := by
      have : R_var ≤ S_sz * R_var := Nat.le_mul_of_pos_left R_var hS_ge1
      exact_mod_cast this
    have hx₂_nn : 0 ≤ x₂ := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right hR_le hx₂_nn
    linarith only [h1, hSRx, mul_nonneg (Nat.cast_nonneg (S_sz * R_var) : (0 : ℝ) ≤ _) hx₂_nn]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -μ₀ / (8 * ((q * q : ℕ) : ℝ)) =
        -μ₀ / (16 * ((q * q : ℕ) : ℝ)) + (-μ₀ / (16 * ((q * q : ℕ) : ℝ))) := by ring
    rw [h1]
    have h2 : (1 / 4 : ℝ) ≤ μ₀ / (16 * ((q * q : ℕ) : ℝ)) := by
      have : 2 * (μ₀ / (32 * ((q * q : ℕ) : ℝ))) = μ₀ / (16 * ((q * q : ℕ) : ℝ)) := by ring
      linarith
    linarith only [hSRx, h2,
      show -μ₀ / (16 * ((q * q : ℕ) : ℝ)) = -(μ₀ / (16 * ((q * q : ℕ) : ℝ))) by ring]

/-- Arithmetic bridge for Family 3 LLL (`exists_family3_coloring`). -/
private lemma narrow_fam3_hlll {A B M K : ℝ} {d k a : ℕ}
    (hA : 1 ≤ A) (hM : 1 ≤ M) (ht : NarrowThresh A B M K d) (hk_ge : d + 1 ≤ k)
    (ha_lo : d * k ≤ 2 * a) (ha_hi : 2 * a ≤ Δ_param A d * k) :
    let D := D_param A M d
    let θ := θ_param d
    let ε := ε_param d
    let p_s := ps_param A M d
    let p₃ := p₃_param M d
    let u := Nat.floor (θ * (a : ℝ) / (ε * (d : ℝ)))
    let m_seed := 3 * (k / (d + 1)) + 2 * Nat.floor (2 * p_s * (k : ℝ))
    let x₃ : ℝ := Real.exp (-p₃ * (a : ℝ) / 8)
    let R_e : ℕ := (D + 1) * (m_seed * k * (8 * D * D) ^ m_seed)
    x₃ ≤ 1 / 2 ∧
    (R_e : ℝ) * x₃ ≤ 1 / 4 ∧
    (((u + 1) * k.choose u : ℕ) : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4) ≤
      x₃ * Real.exp (-2 * ((a * R_e : ℕ) : ℝ) * x₃) := by
  intro D θ ε p_s p₃ u m_seed x₃ R_e
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hd_ge16r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht.hd_ge
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [ht.hL_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha_ge : (d : ℝ) * (k : ℝ) / 2 ≤ (a : ℝ) := by
    have : (d : ℝ) * (k : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha_lo
    linarith
  have hp3a_ge : (k : ℝ) / (6400 * M) ≤ p₃ * (a : ℝ) / 32 := by
    dsimp only [p₃]; unfold p₃_param c0_const
    have h1 : (1 / 100 : ℝ) / (M * (d : ℝ)) * ((d : ℝ) * (k : ℝ) / 2) / 32 =
        (k : ℝ) / (6400 * M) := by
      field_simp [hd_pos.ne', (show M ≠ 0 by linarith)]; ring
    rw [← h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge (by positivity)) (by norm_num)
  have hbig10 : 10 ≤ (k : ℝ) / (6400 * M) := by
    have hk_ge_d : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : d ≤ k)
    exact ht.hfam3_big.trans (div_le_div_of_nonneg_right hk_ge_d (by positivity))
  have hmseed_le : (m_seed : ℝ) ≤
      2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * ((k : ℝ) / (d : ℝ)) := by
    dsimp only [m_seed]; push_cast
    have hdiv : ((k / (d + 1) : ℕ) : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h1 : (k / (d + 1)) * d ≤ (k / (d + 1)) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (k / (d + 1)) * (d + 1) ≤ k := Nat.div_mul_le_self k (d + 1)
      exact_mod_cast (h1.trans h2)
    have hfl : ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤ 2 * p_s * (k : ℝ) :=
      Nat.floor_le (by have := ht.hps_pos; positivity)
    have h1 : 3 * ((k / (d + 1) : ℕ) : ℝ) + 2 * ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤
        (3 + 4 * p_s * (d : ℝ)) * ((k : ℝ) / (d : ℝ)) := by
      have hrew : (3 + 4 * p_s * (d : ℝ)) * ((k : ℝ) / (d : ℝ)) =
          3 * ((k : ℝ) / (d : ℝ)) + 4 * p_s * (k : ℝ) := by field_simp [hd_pos.ne']
      rw [hrew]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right ht.hmseed_coef (by positivity))
  have haR_le : ((a * R_e : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / (6400 * M)) := by
    have hD_le : (D : ℝ) ≤ (d : ℝ) ^ 3 := by linarith [ht.hD_le_d3]
    have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 3 := by
      push_cast; have : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ht.hD_ge16
      linarith [ht.hD_le_d3]
    have h8D2_le : ((8 * D * D : ℕ) : ℝ) ≤ (d : ℝ) ^ 10 := by
      push_cast
      have h1 : (D : ℝ) * (D : ℝ) ≤ (d : ℝ) ^ 6 := by
        have := mul_le_mul hD_le hD_le (Nat.cast_nonneg _) (by positivity)
        linarith [show (d : ℝ) ^ 3 * (d : ℝ) ^ 3 = (d : ℝ) ^ 6 by ring]
      have h2 : (8 : ℝ) ≤ (d : ℝ) ^ 4 :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hd_ge16r 4)
      calc 8 * (D : ℝ) * (D : ℝ) = 8 * ((D : ℝ) * (D : ℝ)) := by ring
        _ ≤ (d : ℝ) ^ 4 * (d : ℝ) ^ 6 := mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = (d : ℝ) ^ 10 := by ring
    have hpow_m : (((8 * D * D : ℕ) : ℝ) ^ m_seed) ≤
        Real.exp ((m_seed : ℝ) * (10 * Real.log (d : ℝ))) := by
      have hd10 : (d : ℝ) ^ 10 = Real.exp (10 * Real.log (d : ℝ)) := by
        rw [show (10 : ℝ) * Real.log (d : ℝ) = ((10 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hd_pos]
      calc (((8 * D * D : ℕ) : ℝ) ^ m_seed)
          ≤ (Real.exp (10 * Real.log (d : ℝ))) ^ m_seed :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hd10 ▸ h8D2_le) m_seed
        _ = Real.exp ((m_seed : ℝ) * (10 * Real.log (d : ℝ))) := by rw [← Real.exp_nat_mul]
    have hΔ_le_D : (Δ_param A d : ℝ) ≤ (D : ℝ) := by
      have hDceil : 16 * (M * (d : ℝ)) * (Δ_param A d : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
      have h1 : (1 : ℝ) ≤ 16 * (M * (d : ℝ)) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
        have := one_le_mul_of_one_le_of_one_le hM hd1; linarith
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Δ_param A d))
      linarith
    have ha_le : (a : ℝ) ≤ (d : ℝ) ^ 3 * (k : ℝ) := by
      have h1 : 2 * (a : ℝ) ≤ (Δ_param A d : ℝ) * (k : ℝ) := by exact_mod_cast ha_hi
      have := mul_le_mul_of_nonneg_right (hΔ_le_D.trans hD_le) hk_pos.le
      linarith
    have hm_le_k : (m_seed : ℝ) ≤ 7 * (k : ℝ) := by
      dsimp only [m_seed]; push_cast
      have hdiv : ((k / (d + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k (d + 1)
      have hfl : ((Nat.floor (2 * p_s * (k : ℝ)) : ℕ) : ℝ) ≤ 2 * p_s * (k : ℝ) :=
        Nat.floor_le (by have := ht.hps_pos; positivity)
      have := mul_le_mul_of_nonneg_right ht.hps_le1 hk_pos.le
      linarith
    have hpoly : (a : ℝ) * ((D + 1 : ℕ) : ℝ) * (m_seed : ℝ) * (k : ℝ) ≤
        Real.exp (100 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ))) := by
      have hkd_ge1 : (1 : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
        rw [one_le_div hd_pos]; exact_mod_cast (by omega : d ≤ k)
      have h1 : (a : ℝ) * ((D + 1 : ℕ) : ℝ) * (m_seed : ℝ) * (k : ℝ) ≤
          7 * (d : ℝ) ^ 6 * (k : ℝ) ^ 3 := by
        have ha1 := mul_le_mul ha_le hD1_le (Nat.cast_nonneg _) (by positivity)
        have ha2 := mul_le_mul ha1 hm_le_k (Nat.cast_nonneg _) (by positivity)
        have ha3 := mul_le_mul_of_nonneg_right ha2 hk_pos.le
        linarith [show (d : ℝ) ^ 3 * (k : ℝ) * (d : ℝ) ^ 3 * (7 * (k : ℝ)) * (k : ℝ) =
          7 * (d : ℝ) ^ 6 * (k : ℝ) ^ 3 by ring]
      have h2 : 7 * (d : ℝ) ^ 6 * (k : ℝ) ^ 3 = (7 * (d : ℝ) ^ 9) * ((k : ℝ) / (d : ℝ)) ^ 3 := by
        field_simp [hd_pos.ne']
      have h7d9 : 7 * (d : ℝ) ^ 9 ≤ Real.exp (10 * Real.log (d : ℝ)) := by
        have h1' : 7 * (d : ℝ) ^ 9 ≤ (d : ℝ) ^ 10 := by
          have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ (d : ℝ) by linarith)
            (pow_nonneg hd_pos.le 9)
          linarith [show (d : ℝ) * (d : ℝ) ^ 9 = (d : ℝ) ^ 10 by ring]
        have hd10 : (d : ℝ) ^ 10 = Real.exp (10 * Real.log (d : ℝ)) := by
          rw [show (10 : ℝ) * Real.log (d : ℝ) = ((10 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hd_pos]
        exact h1'.trans hd10.le
      have hkd_exp : ((k : ℝ) / (d : ℝ)) ^ 3 ≤ Real.exp (3 * ((k : ℝ) / (d : ℝ))) := by
        have h1' : (k : ℝ) / (d : ℝ) ≤ Real.exp ((k : ℝ) / (d : ℝ)) := by
          have := Real.add_one_le_exp ((k : ℝ) / (d : ℝ)); linarith
        calc ((k : ℝ) / (d : ℝ)) ^ 3 ≤ (Real.exp ((k : ℝ) / (d : ℝ))) ^ 3 :=
              pow_le_pow_left₀ (by positivity) h1' 3
          _ = Real.exp (3 * ((k : ℝ) / (d : ℝ))) := by rw [← Real.exp_nat_mul]; norm_num
      have hprod := mul_le_mul h7d9 hkd_exp (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at hprod
      refine (h1.trans (h2 ▸ hprod)).trans (Real.exp_le_exp.mpr ?_)
      have h10L : 10 * Real.log (d : ℝ) ≤ 10 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hkd_ge1 (show 0 ≤ 10 * Real.log (d : ℝ) by positivity)
        linarith
      have h3kd : 3 * ((k : ℝ) / (d : ℝ)) ≤ 3 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.log (d : ℝ) by linarith [ht.hL_ge])
          (show 0 ≤ 3 * ((k : ℝ) / (d : ℝ)) by positivity)
        linarith
      linarith
    have hrew : ((a * R_e : ℕ) : ℝ) =
        ((a : ℝ) * ((D + 1 : ℕ) : ℝ) * (m_seed : ℝ) * (k : ℝ)) *
          (((8 * D * D : ℕ) : ℝ) ^ m_seed) := by
      dsimp only [R_e]; push_cast; ring
    rw [hrew]
    have hprod := mul_le_mul hpoly hpow_m (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hm1 : (m_seed : ℝ) * (10 * Real.log (d : ℝ)) ≤
        (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) *
          (10 * Real.log (d : ℝ)) / (d : ℝ)) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hmseed_le
        (show 0 ≤ 10 * Real.log (d : ℝ) by positivity)
      linarith [show 2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * ((k : ℝ) / (d : ℝ)) *
        (10 * Real.log (d : ℝ)) =
        (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) *
          (10 * Real.log (d : ℝ)) / (d : ℝ)) * (k : ℝ) by ring]
    have h2 : 100 * Real.log (d : ℝ) * ((k : ℝ) / (d : ℝ)) =
        (100 * Real.log (d : ℝ) / (d : ℝ)) * (k : ℝ) := by ring
    have h3 := mul_le_mul_of_nonneg_right ht.hfam3_exp hk_pos.le
    linarith [show (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ) +
      100 * Real.log (d : ℝ) / (d : ℝ)) * (k : ℝ) =
      (2000 * (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) * (10 * Real.log (d : ℝ)) / (d : ℝ)) * (k : ℝ) +
      (100 * Real.log (d : ℝ) / (d : ℝ)) * (k : ℝ) by ring,
      show 1 / (6400 * M) * (k : ℝ) = (k : ℝ) / (6400 * M) by ring]
  have huch_le : (((u + 1) * k.choose u : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / (6400 * M)) := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp only [zero_add, Nat.choose_zero_right, mul_one, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hΔ_up : (Δ_param A d : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 :=
        Nat.floor_le (by positivity)
      have ha_up : (a : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 * (k : ℝ) := by
        have h1 : 2 * (a : ℝ) ≤ (Δ_param A d : ℝ) * (k : ℝ) := by exact_mod_cast ha_hi
        have := mul_le_mul_of_nonneg_right hΔ_up hk_pos.le
        linarith
      have hθ_pos : 0 < θ := by
        dsimp only [θ]; unfold θ_param L0_const
        have : 0 < Real.log (Real.log (d : ℝ)) := by linarith [ht.hlogL_ge]
        positivity
      have hu_le_kL : (u : ℝ) ≤ (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2) * (k : ℝ) := by
        have hfl : (u : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) :=
          Nat.floor_le (by have := ht.hε_pos; positivity)
        have h1 : θ * (a : ℝ) / (ε * (d : ℝ)) ≤
            (θ * A * (Real.log (d : ℝ)) ^ kappa7 / ε) * (k : ℝ) := by
          have heq : (θ * A * (Real.log (d : ℝ)) ^ kappa7 / ε) * (k : ℝ) =
              θ * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 * (k : ℝ)) / (ε * (d : ℝ)) := by
            field_simp [ht.hε_pos.ne', hd_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_up hθ_pos.le)
            (by have := ht.hε_pos; positivity)
        exact hfl.trans (h1.trans (mul_le_mul_of_nonneg_right ht.hfam3_u_ratio hk_pos.le))
      have hch := choose_le_exp_pow k u hu1
      have hu1_exp : ((u : ℝ) + 1) ≤ Real.exp (u : ℝ) := Real.add_one_le_exp (u : ℝ)
      have hch_exp : (k.choose u : ℝ) ≤
          Real.exp ((u : ℝ) * (1 + Real.log ((k : ℝ) / (u : ℝ)))) := by
        have hbase : Real.exp 1 * (k : ℝ) / (u : ℝ) =
            Real.exp (1 + Real.log ((k : ℝ) / (u : ℝ))) := by
          rw [Real.exp_add, Real.exp_log (div_pos hk_pos hu_pos), mul_div_assoc]
        rw [hbase, ← Real.exp_nat_mul] at hch
        exact hch
      have hprod : (((u + 1) * k.choose u : ℕ) : ℝ) ≤
          Real.exp ((u : ℝ) * (2 + Real.log ((k : ℝ) / (u : ℝ)))) := by
        push_cast
        have h1 := mul_le_mul hu1_exp hch_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
        rw [← Real.exp_add] at h1
        have heq : (u : ℝ) + (u : ℝ) * (1 + Real.log ((k : ℝ) / (u : ℝ))) =
            (u : ℝ) * (2 + Real.log ((k : ℝ) / (u : ℝ))) := by ring
        rwa [heq] at h1
      refine hprod.trans (Real.exp_le_exp.mpr ?_)
      let α : ℝ := (Real.log (d : ℝ)) ^ (-(1 : ℝ) / 2)
      have hα_pos : 0 < α := Real.rpow_pos_of_pos hL_pos _
      let y : ℝ := (u : ℝ) / (α * (k : ℝ))
      have hy_pos : 0 < y := div_pos hu_pos (mul_pos hα_pos hk_pos)
      have hlog_split : Real.log ((k : ℝ) / (u : ℝ)) =
          (1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + Real.log (1 / y) := by
        have heq : (k : ℝ) / (u : ℝ) = (Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) * (1 / y) := by
          dsimp only [y, α]
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hL_pos.le]
          field_simp [hu_pos.ne', hk_pos.ne', (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)).ne']
        rw [heq, Real.log_mul (Real.rpow_pos_of_pos hL_pos _).ne' (by positivity),
          Real.log_rpow hL_pos]
      have hu_eq : (u : ℝ) = α * (k : ℝ) * y := by
        dsimp only [y]; field_simp [hα_pos.ne', hk_pos.ne']
      have hy_1log : y * (1 + Real.log (1 / y)) ≤ 1 := by
        have h1 : Real.log (1 / y) ≤ 1 / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 hy_pos.le
        have h3 : y * (1 / y - 1) = 1 - y := by field_simp [hy_pos.ne']
        linarith
      have htight : (u : ℝ) * (2 + Real.log ((k : ℝ) / (u : ℝ))) ≤
          α * ((1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + 2) * (k : ℝ) := by
        rw [hlog_split]
        have h1 : (u : ℝ) * (1 + Real.log (1 / y)) =
            α * (k : ℝ) * (y * (1 + Real.log (1 / y))) := by
          rw [hu_eq]; ring
        have h2 : α * (k : ℝ) * (y * (1 + Real.log (1 / y))) ≤ α * (k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hy_1log (by positivity)
        have h3 : (u : ℝ) * (1 + (1 / 2 : ℝ) * Real.log (Real.log (d : ℝ))) ≤
            α * (k : ℝ) * (1 + (1 / 2 : ℝ) * Real.log (Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hu_le_kL (by have := ht.hlogL_ge; linarith)
        linarith
      dsimp only [α] at htight
      have h4 := mul_le_mul_of_nonneg_right ht.hfam3_ent hk_pos.le
      have h5 : (1 / (6400 * M)) * (k : ℝ) = (k : ℝ) / (6400 * M) := by ring
      linarith
  have hx₃_le : x₃ ≤ Real.exp (-4 * ((k : ℝ) / (6400 * M))) := by
    dsimp only [x₃]
    exact Real.exp_le_exp.mpr (by linarith)
  have haRx : 2 * ((a * R_e : ℕ) : ℝ) * x₃ ≤ 1 / 4 := by
    have h1 := mul_le_mul haR_le hx₃_le (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, show (k : ℝ) / (6400 * M) + -4 * ((k : ℝ) / (6400 * M)) =
      -3 * ((k : ℝ) / (6400 * M)) by ring] at h1
    have h2 : Real.exp (-3 * ((k : ℝ) / (6400 * M))) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : 2 * Real.exp (-10) ≤ 1 / 4 := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 10) h10
      linarith
    linarith [h1.trans h2]
  have ha_ge1 : 1 ≤ a := by
    have hk17 : 17 ≤ k := by have := ht.hd_ge; omega
    have hdk : 16 * 17 ≤ d * k := Nat.mul_le_mul ht.hd_ge hk17
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.exp (-4 * ((k : ℝ) / (6400 * M))) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith only [hbig10])
    have h2 : Real.exp (-10) ≤ 1 / 2 := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 10) h10).trans (by norm_num)
    exact hx₃_le.trans (h1.trans h2)
  · have hR_le : (R_e : ℝ) ≤ ((a * R_e : ℕ) : ℝ) := by
      have : R_e ≤ a * R_e := Nat.le_mul_of_pos_left R_e ha_ge1
      exact_mod_cast this
    have hx₃_nn : 0 ≤ x₃ := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right hR_le hx₃_nn
    linarith only [h1, haRx, mul_nonneg (Nat.cast_nonneg (a * R_e)) hx₃_nn]
  · calc (((u + 1) * k.choose u : ℕ) : ℝ) * Real.exp (-p₃ * (a : ℝ) / 4)
        ≤ Real.exp ((k : ℝ) / (6400 * M)) * Real.exp (-p₃ * (a : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right huch_le (Real.exp_pos _).le
      _ = Real.exp ((k : ℝ) / (6400 * M) + (-p₃ * (a : ℝ) / 4)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-p₃ * (a : ℝ) / 8 + (-2 * ((a * R_e : ℕ) : ℝ) * x₃)) :=
          Real.exp_le_exp.mpr (by linarith only [hp3a_ge, haRx, hbig10])
      _ = x₃ * Real.exp (-2 * ((a * R_e : ℕ) : ℝ) * x₃) := Real.exp_add _ _





/-- Helper for `narrow_degree_blue_contradiction`: Family 1 blue-edge bound `|E₁| ≤ e / 100`. -/
private lemma narrow_degree_blue_E1_le {A B M K : ℝ} {d n N : ℕ}
    (hB : 1 ≤ B) (_hM : 1 ≤ M) (ht : NarrowThresh A B M K d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J : SimpleGraph (Fin N)) [DecidableRel J.Adj]
    (ℬ : List (ExtractedBlock N))
    (hℬprop : ∀ β ∈ ℬ,
      let ℓ := if β.isScale2 then ℓ₂_param d else ℓ₁_param d
      let ρ := if β.isScale2 then ρ₂_param d else (1 / 4 : ℝ)
      β.A.card = ℓ ∧ β.B.card = ℓ ∧ Disjoint β.A β.B ∧ β.E ⊆ J.edgeFinset ∧
      (∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b)) ∧
      ρ * (ℓ : ℝ) ^ 2 ≤ (β.E.card : ℝ) ∧ β.E.card ≤ ℓ * ℓ)
    (hℬdisj : ∀ i₁ i₂ : Fin ℬ.length, i₁ ≠ i₂ → Disjoint ℬ[i₁].E ℬ[i₂].E)
    (hloc : ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ 2 * (ℓ₂_param d : ℝ) →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ))
    (hJ_le : (J.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (G.edgeFinset.card : ℝ))
    (he_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ))
    (ω₁ : Fin ℬ.length → Bool)
    (hω₁_cost :
      (∑ i : Fin ℬ.length, if ω₁ i = true then
          2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂_param d : ℝ) else (ℓ₁_param d : ℝ))
        else 0) ≤
      2 * pK_param A M d *
        ∑ i : Fin ℬ.length,
          2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂_param d : ℝ) else (ℓ₁_param d : ℝ)))
    (ψH : G.Copy H) :
    ((G.edgeFinset.filter (fun eg =>
        ∃ i : Fin ℬ.length, ω₁ i = true ∧ Sym2.map ψH eg ∈ ℬ[i].E)).card : ℝ) ≤
      (1 / 100 : ℝ) * (G.edgeFinset.card : ℝ) := by
  classical
  let D := D_param A M d
  let ℓ₁ := ℓ₁_param d
  let ℓ₂ := ℓ₂_param d
  let pK := pK_param A M d
  let e : ℕ := G.edgeFinset.card
  let E_1 := G.edgeFinset.filter (fun eg =>
    ∃ i : Fin ℬ.length, ω₁ i = true ∧ Sym2.map ψH eg ∈ ℬ[i].E)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith only [ht.hL_ge]
  let cost : Fin ℬ.length → ℝ := fun i =>
    2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂ : ℝ) else (ℓ₁ : ℝ))
  have hsub : E_1 ⊆ (Finset.univ.filter (fun i : Fin ℬ.length => ω₁ i = true)).biUnion
      (fun i => G.edgeFinset.filter (fun eg => Sym2.map ψH eg ∈ ℬ[i].E)) := by
    intro eg heg
    rcases Finset.mem_filter.mp heg with ⟨hegG, i, hi, heB⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_filter.mpr ⟨hegG, heB⟩⟩
  have hcard_E1 : (E_1.card : ℝ) ≤ ∑ i : Fin ℬ.length, if ω₁ i = true then cost i else 0 := by
    have h1 : E_1.card ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℬ.length => ω₁ i = true),
          (G.edgeFinset.filter (fun eg => Sym2.map ψH eg ∈ ℬ[i].E)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1r : (E_1.card : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℬ.length => ω₁ i = true),
          ((G.edgeFinset.filter (fun eg => Sym2.map ψH eg ∈ ℬ[i].E)).card : ℝ) := by
      exact_mod_cast h1
    refine h1r.trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have hbi := hℬprop ℬ[i] (List.getElem_mem _)
    dsimp only at hbi
    have hlim : 2 * ((if ℬ[i].isScale2 then ℓ₂ else ℓ₁ : ℕ) : ℝ) ≤ 2 * (ℓ₂ : ℝ) := by
      split_ifs
      · exact le_rfl
      · have hle : (ℓ₁ : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast ht.hℓ₁_le_ℓ₂
        linarith only [hle]
    have hblk := card_copy_edges_in_block_le (show 0 ≤ B * Real.log (d : ℝ) by positivity)
      hloc ψH ℬ[i] hbi.1 hbi.2.1 hbi.2.2.2.2.1 hlim
    dsimp only [cost]
    cases hs2 : ℬ[i].isScale2
    · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hblk ⊢; linarith only [hblk]
    · simp only [hs2, ↓reduceIte] at hblk ⊢; linarith only [hblk]
  have hcost_i : ∀ i : Fin ℬ.length,
      cost i ≤ (8 * B / (Real.log (d : ℝ)) ^ 3) * (ℬ[i].E.card : ℝ) := by
    intro i
    have hbi := hℬprop ℬ[i] (List.getElem_mem _)
    dsimp only at hbi
    have hElo := hbi.2.2.2.2.2.1
    dsimp only [cost]
    cases hs2 : ℬ[i].isScale2
    · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hElo ⊢
      have hℓ₁_lo : (Real.log (d : ℝ)) ^ 4 ≤ (ℓ₁ : ℝ) := Nat.le_ceil _
      have hmul1 : (2 * B * Real.log (d : ℝ) * (ℓ₁ : ℝ)) * (Real.log (d : ℝ)) ^ 3 ≤
          (8 * B) * ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hℓ₁_lo (show 0 ≤ 2 * B * (ℓ₁ : ℝ) by positivity)
        have heq1 : (2 * B * Real.log (d : ℝ) * (ℓ₁ : ℝ)) * (Real.log (d : ℝ)) ^ 3 =
            2 * B * (ℓ₁ : ℝ) * (Real.log (d : ℝ)) ^ 4 := by ring
        have heq2 : (8 * B) * ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) = 2 * B * (ℓ₁ : ℝ) * (ℓ₁ : ℝ) := by ring
        linarith only [h1, heq1, heq2]
      have hmul2 : (8 * B) * ((1 / 4 : ℝ) * (ℓ₁ : ℝ) ^ 2) ≤ (8 * B) * (ℬ[i].E.card : ℝ) :=
        mul_le_mul_of_nonneg_left hElo (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact hmul1.trans hmul2
    · simp only [hs2, ↓reduceIte] at hElo ⊢
      have hℓ₂_lo : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (ℓ₂ : ℝ) := Nat.le_ceil _
      have h1 : 2 * B * Real.log (d : ℝ) * (ℓ₂ : ℝ) ≤
          (2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8)) * (ℬ[i].E.card : ℝ) := by
        have hpow : (d : ℝ) ^ (-(1 : ℝ) / 8) * (ρ₂_param d * (ℓ₂ : ℝ) ^ 2) =
            ((d : ℝ) ^ (-(1 : ℝ) / 4) * (ℓ₂ : ℝ)) * (ℓ₂ : ℝ) := by
          unfold ρ₂_param
          rw [← mul_assoc, ← Real.rpow_add hd_pos,
            show -(1 : ℝ) / 8 + -(1 : ℝ) / 8 = -(1 : ℝ) / 4 by norm_num]; ring
        have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ (-(1 : ℝ) / 4) * (ℓ₂ : ℝ) := by
          have hinv : (d : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
            rw [← Real.rpow_add hd_pos, show -(1 : ℝ) / 4 + 1 / 4 = 0 by ring, Real.rpow_zero]
          have hmul := mul_le_mul_of_nonneg_left hℓ₂_lo
            (Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 4))
          linarith only [hinv, hmul]
        have hstep1 : (ℓ₂ : ℝ) ≤ (d : ℝ) ^ (-(1 : ℝ) / 8) * (ℬ[i].E.card : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right hge1 (Nat.cast_nonneg ℓ₂ : (0 : ℝ) ≤ (ℓ₂ : ℝ))
          have hb := mul_le_mul_of_nonneg_left hElo (Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8))
          linarith only [ha, hb, hpow]
        have hstep2 := mul_le_mul_of_nonneg_left hstep1
          (show 0 ≤ 2 * B * Real.log (d : ℝ) by positivity)
        have heq : 2 * B * Real.log (d : ℝ) * ((d : ℝ) ^ (-(1 : ℝ) / 8) * (ℬ[i].E.card : ℝ)) =
            (2 * B * Real.log (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 8)) * (ℬ[i].E.card : ℝ) := by ring
        linarith only [hstep2, heq]
      exact h1.trans (mul_le_mul_of_nonneg_right ht.hscale2_cost (Nat.cast_nonneg _))
  have hsum_B : ∑ i : Fin ℬ.length, (ℬ[i].E.card : ℝ) ≤ (J.edgeFinset.card : ℝ) := by
    have hnat : ∑ i : Fin ℬ.length, ℬ[i].E.card ≤ J.edgeFinset.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hℬdisj i j hij)]
      refine Finset.card_le_card fun eg heg => ?_
      rcases Finset.mem_biUnion.mp heg with ⟨i, _, heB⟩
      have hmem := (hℬprop ℬ[i] (List.getElem_mem _)).2.2.2.1 heB
      exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp hmem)
    exact_mod_cast hnat
  have hsum_cost : ∑ i : Fin ℬ.length, cost i ≤
      (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ) * (e : ℝ)) := by
    calc ∑ i : Fin ℬ.length, cost i
        ≤ ∑ i : Fin ℬ.length, (8 * B / (Real.log (d : ℝ)) ^ 3) * (ℬ[i].E.card : ℝ) :=
          Finset.sum_le_sum fun i _ => hcost_i i
      _ = (8 * B / (Real.log (d : ℝ)) ^ 3) * ∑ i : Fin ℬ.length, (ℬ[i].E.card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ) * (e : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_B.trans hJ_le) (by positivity)
  have hpK_nn : 0 ≤ pK := by
    dsimp only [pK]; unfold pK_param θ_param CK_const L0_const
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by have := ht.hD_ge16; omega : 1 ≤ D)
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
    have hLL : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [ht.hlogL_ge]
    positivity
  calc (E_1.card : ℝ)
      ≤ ∑ i : Fin ℬ.length, if ω₁ i = true then cost i else 0 := hcard_E1
    _ ≤ 2 * pK * ∑ i : Fin ℬ.length, cost i := hω₁_cost
    _ ≤ 2 * pK * ((8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ) * (e : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_cost (by linarith only [hpK_nn])
    _ = (2 * pK * (8 * B / (Real.log (d : ℝ)) ^ 3) * (M * (d : ℝ))) * (e : ℝ) := by ring
    _ ≤ (1 / 100 : ℝ) * (e : ℝ) := mul_le_mul_of_nonneg_right ht.hfam1_cost he_pos.le

/-- Blue-copy contradiction for Theorem 7.1: any copy `ψ : G.Copy (H \ R)` forces the edge count
`e = |E(G)|` to be strictly smaller than itself. -/
private lemma narrow_degree_blue_contradiction {A B M K : ℝ} {d n N : ℕ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (ht : NarrowThresh A B M K d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H J J₀ J₁ : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hJ_def : J =
      deleteVertices H (Finset.univ.filter (fun w : Fin N => D_param A M d < H.degree w)))
    (_hJ₀J : J₀ ≤ J)
    (S_bad : Finset (Sym2 (Fin N)))
    (hJ₁_def : J₁ = deleteEdgeFinset J S_bad)
    (ℬ : List (ExtractedBlock N))
    (hℬprop : ∀ β ∈ ℬ,
      let ℓ := if β.isScale2 then ℓ₂_param d else ℓ₁_param d
      let ρ := if β.isScale2 then ρ₂_param d else (1 / 4 : ℝ)
      β.A.card = ℓ ∧ β.B.card = ℓ ∧ Disjoint β.A β.B ∧ β.E ⊆ J.edgeFinset ∧
      (∀ e ∈ β.E, ∃ a ∈ β.A, ∃ b ∈ β.B, e = s(a, b)) ∧
      ρ * (ℓ : ℝ) ^ 2 ≤ (β.E.card : ℝ) ∧ β.E.card ≤ ℓ * ℓ)
    (hℬdisj : ∀ i₁ i₂ : Fin ℬ.length, i₁ ≠ i₂ → Disjoint ℬ[i₁].E ℬ[i₂].E)
    (hdeg_lo : ∀ v : Fin n, d ≤ G.degree v)
    (hΔG : ∀ v : Fin n, G.degree v ≤ Δ_param A d) (hn : 0 < n)
    (hloc : ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ 2 * (ℓ₂_param d : ℝ) →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ))
    (hH_le : (H.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (G.edgeFinset.card : ℝ))
    (hSbad_card : (S_bad.card : ℝ) ≤ (G.edgeFinset.card : ℝ) / 16)
    (ω₁ : Fin ℬ.length → Bool)
    (hω₁_cost :
      (∑ i : Fin ℬ.length, if ω₁ i = true then
          2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂_param d : ℝ) else (ℓ₁_param d : ℝ))
        else 0) ≤
      2 * pK_param A M d *
        ∑ i : Fin ℬ.length,
          2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂_param d : ℝ) else (ℓ₁_param d : ℝ)))
    (ω₂ : Fin h_const × Var0 J₀ (T_param A M d) t_const (ℓ₂_param d) → Bool)
    (hω₂_cost :
      (∑ c : Fin h_const × Var0 J₀ (T_param A M d) t_const (ℓ₂_param d),
        if ω₂ c = true then
          (Δ_param A d : ℝ) * ((blockOf J₀ (T_param A M d) c.2.1).card : ℝ)
        else 0) ≤
      2 * (h_const : ℝ) * (Δ_param A d : ℝ) * p₂_param A M d *
        ((2 * (J.edgeFinset.card : ℝ) / T_param A M d) * (D_param A M d : ℝ) ^ t_const))
    (ω₃ : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } → Bool)
    (hω₃_cost :
      ((Finset.univ.filter (fun e : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } =>
        ω₃ e = true)).card : ℝ) ≤ 2 * p₃_param M d * (J₁.edgeFinset.card : ℝ))
    (R : SimpleGraph (Fin N))
    (hR_iff : ∀ x y : Fin N, R.Adj x y ↔
      J₁.Adj x y ∧
      (∀ i : Fin ℬ.length, ω₁ i = true → s(x, y) ∉ ℬ[i].E) ∧
      x ∉ ((Finset.univ.filter (fun c => ω₂ c = true)).biUnion
        (fun c => blockOf J₀ (T_param A M d) c.2.1)) ∧
      y ∉ ((Finset.univ.filter (fun c => ω₂ c = true)).biUnion
        (fun c => blockOf J₀ (T_param A M d) c.2.1)) ∧
      (∀ h : s(x, y) ∈ J₁.edgeFinset, ω₃ ⟨s(x, y), h⟩ = false))
    (ψ : G.Copy (H \ R)) : False := by
  classical
  let Δ := Δ_param A d
  let D := D_param A M d
  let ℓ₂ := ℓ₂_param d
  let T := T_param A M d
  let p₂ := p₂_param A M d
  let p₃ := p₃_param M d
  let e : ℕ := G.edgeFinset.card
  let V_hi : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => D < H.degree w)
  let V₂ : Finset (Fin N) :=
    (Finset.univ.filter (fun c => ω₂ c = true)).biUnion (fun c => blockOf J₀ T c.2.1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by have := ht.hD_ge16; omega : 0 < D)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have : 16 ≤ Δ := ht.hd_ge.trans ht.hΔ_ge_d
    exact_mod_cast (by omega : 0 < Δ)
  have he_pos : (0 : ℝ) < (e : ℝ) := by
    have hsum : d ≤ 2 * e := by
      have h1 : d ≤ G.degree ⟨0, hn⟩ := hdeg_lo ⟨0, hn⟩
      have h2 : G.degree ⟨0, hn⟩ ≤ ∑ v : Fin n, G.degree v :=
        Finset.single_le_sum (f := fun v : Fin n => G.degree v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      rw [G.sum_degrees_eq_twice_card_edges] at h2
      exact h1.trans h2
    exact_mod_cast (by have := ht.hd_ge; omega : 0 < e)
  have hJH : J ≤ H := hJ_def ▸ deleteVertices_le H V_hi
  have hJ₁J : J₁ ≤ J := hJ₁_def ▸ deleteEdgeFinset_le J S_bad
  have hJ_le : (J.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (e : ℝ) :=
    (by exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hJH) :
      (J.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card : ℝ)).trans hH_le
  have hJ₁_le : (J₁.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (e : ℝ) :=
    (by exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hJ₁J) :
      (J₁.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ)).trans hJ_le
  let ψH : G.Copy H := ⟨(SimpleGraph.Hom.ofLE sdiff_le).comp ψ.toHom, ψ.injective⟩
  let E_hi := G.edgeFinset.filter (fun eg => ∃ w ∈ V_hi, w ∈ Sym2.map ψH eg)
  let E_bad := G.edgeFinset.filter (fun eg => Sym2.map ψH eg ∈ S_bad)
  let E_1 := G.edgeFinset.filter (fun eg =>
    ∃ i : Fin ℬ.length, ω₁ i = true ∧ Sym2.map ψH eg ∈ ℬ[i].E)
  let E_2 := G.edgeFinset.filter (fun eg => ∃ w ∈ V₂, w ∈ Sym2.map ψH eg)
  let E_3 := G.edgeFinset.filter (fun eg =>
    ∃ he : Sym2.map ψH eg ∈ J₁.edgeFinset, ω₃ ⟨Sym2.map ψH eg, he⟩ = true)
  -- Cover every edge of G
  have hcov : G.edgeFinset ⊆ E_hi ∪ E_bad ∪ E_1 ∪ E_2 ∪ E_3 := by
    intro eg heg
    rw [SimpleGraph.mem_edgeFinset] at heg
    induction eg using Sym2.ind with
    | _ u v =>
      have hadj_HR : (H \ R).Adj (ψ u) (ψ v) := ψ.toHom.map_rel heg
      have hadj_H : H.Adj (ψ u) (ψ v) := hadj_HR.1
      have hnotR : ¬R.Adj (ψ u) (ψ v) := hadj_HR.2
      have hmap : Sym2.map ψH s(u, v) = s(ψ u, ψ v) := rfl
      by_cases hhi : ψ u ∈ V_hi ∨ ψ v ∈ V_hi
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heg, ?_⟩
        rcases hhi with hu | hv
        · exact ⟨ψ u, hu, hmap ▸ Sym2.mem_mk_left _ _⟩
        · exact ⟨ψ v, hv, hmap ▸ Sym2.mem_mk_right _ _⟩
      · push Not at hhi
        have hadj_J : J.Adj (ψ u) (ψ v) := by
          rw [hJ_def]; exact ⟨hadj_H, hhi.1, hhi.2⟩
        by_cases hbad : s(ψ u, ψ v) ∈ S_bad
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heg, hmap ▸ hbad⟩
        · have hadj_J₁ : J₁.Adj (ψ u) (ψ v) := by
            rw [hJ₁_def]; exact ⟨hadj_J, hbad⟩
          by_cases h1 : ∃ i : Fin ℬ.length, ω₁ i = true ∧ s(ψ u, ψ v) ∈ ℬ[i].E
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heg, hmap ▸ h1⟩
          · push Not at h1
            by_cases h2 : ψ u ∈ V₂ ∨ ψ v ∈ V₂
            · apply Finset.mem_union_left; apply Finset.mem_union_right
              refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heg, ?_⟩
              rcases h2 with hu | hv
              · exact ⟨ψ u, hu, hmap ▸ Sym2.mem_mk_left _ _⟩
              · exact ⟨ψ v, hv, hmap ▸ Sym2.mem_mk_right _ _⟩
            · push Not at h2
              apply Finset.mem_union_right
              have hmemJ₁ : s(ψ u, ψ v) ∈ J₁.edgeFinset :=
                SimpleGraph.mem_edgeFinset.mpr hadj_J₁
              have htrue : ω₃ ⟨s(ψ u, ψ v), hmemJ₁⟩ = true := by
                cases hval : ω₃ ⟨s(ψ u, ψ v), hmemJ₁⟩
                · exfalso; apply hnotR
                  rw [hR_iff]
                  exact ⟨hadj_J₁, h1, h2.1, h2.2, fun h' => by
                    have : (⟨s(ψ u, ψ v), h'⟩ : { e // e ∈ J₁.edgeFinset }) =
                        ⟨s(ψ u, ψ v), hmemJ₁⟩ := rfl
                    rw [this, hval]⟩
                · rfl
              exact Finset.mem_filter.mpr
                ⟨SimpleGraph.mem_edgeFinset.mpr heg, hmap.symm ▸ hmemJ₁,
                  by simpa [hmap] using htrue⟩
  -- Bound 1: |E_hi| ≤ (1/8) * e
  have hEhi : (E_hi.card : ℝ) ≤ (1 / 8 : ℝ) * (e : ℝ) := by
    have h1 : (E_hi.card : ℝ) ≤ (Δ : ℝ) * (V_hi.card : ℝ) := by
      exact_mod_cast card_copy_edges_incident_le hΔG ψH V_hi
    have hVhi : (V_hi.card : ℝ) * (D : ℝ) ≤ 2 * M * (d : ℝ) * (e : ℝ) := by
      have hsum : V_hi.card * D ≤ 2 * H.edgeFinset.card := by
        calc V_hi.card * D = ∑ _w ∈ V_hi, D := by simp
          _ ≤ ∑ w ∈ V_hi, H.degree w :=
              Finset.sum_le_sum fun w hw => Nat.le_of_lt (Finset.mem_filter.mp hw).2
          _ ≤ ∑ w : Fin N, H.degree w :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      have hsumr : (V_hi.card : ℝ) * (D : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast hsum
      linarith
    have hD_lo : 16 * (M * (d : ℝ)) * (Δ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have hmul : (V_hi.card : ℝ) * (16 * (M * (d : ℝ)) * (Δ : ℝ)) ≤ 2 * M * (d : ℝ) * (e : ℝ) :=
      (mul_le_mul_of_nonneg_left hD_lo (Nat.cast_nonneg _)).trans hVhi
    have hMd_pos : 0 < M * (d : ℝ) := mul_pos (by linarith) hd_pos
    have h2 : 8 * ((Δ : ℝ) * (V_hi.card : ℝ)) * (M * (d : ℝ)) ≤ (e : ℝ) * (M * (d : ℝ)) := by
      linarith
    have h3 : 8 * ((Δ : ℝ) * (V_hi.card : ℝ)) ≤ (e : ℝ) := le_of_mul_le_mul_right h2 hMd_pos
    linarith
  -- Bound 2: |E_bad| ≤ (1/16) * e
  have hEbad : (E_bad.card : ℝ) ≤ (1 / 16 : ℝ) * (e : ℝ) := by
    have hle : E_bad.card ≤ S_bad.card :=
      Finset.card_le_card_of_injOn (Sym2.map ψH)
        (fun eg heg => (Finset.mem_filter.mp heg).2)
        (fun _ _ _ _ h => Sym2.map.injective ψH.injective h)
    exact ((by exact_mod_cast hle : (E_bad.card : ℝ) ≤ (S_bad.card : ℝ)).trans hSbad_card).trans
      (by linarith)
  -- Bound 3: |E_1| ≤ (1/100) * e
  have hE1 : (E_1.card : ℝ) ≤ (1 / 100 : ℝ) * (e : ℝ) :=
    narrow_degree_blue_E1_le hB hM ht G H J ℬ hℬprop hℬdisj hloc hJ_le he_pos ω₁ hω₁_cost ψH
  -- Bound 4: |E_2| ≤ (4/100) * e
  have hE2 : (E_2.card : ℝ) ≤ (4 / 100 : ℝ) * (e : ℝ) := by
    have h1 : (E_2.card : ℝ) ≤ (Δ : ℝ) * (V₂.card : ℝ) := by
      exact_mod_cast card_copy_edges_incident_le hΔG ψH V₂
    have hV2 : (V₂.card : ℝ) ≤
        ∑ c : Fin h_const × Var0 J₀ T t_const ℓ₂,
          if ω₂ c = true then ((blockOf J₀ T c.2.1).card : ℝ) else 0 := by
      have hnat : V₂.card ≤
          ∑ c ∈ Finset.univ.filter (fun c => ω₂ c = true), (blockOf J₀ T c.2.1).card :=
        Finset.card_biUnion_le
      have hnatr : (V₂.card : ℝ) ≤
          ∑ c ∈ Finset.univ.filter (fun c => ω₂ c = true), ((blockOf J₀ T c.2.1).card : ℝ) := by
        exact_mod_cast hnat
      rwa [Finset.sum_filter] at hnatr
    have h2 : (Δ : ℝ) * (V₂.card : ℝ) ≤
        ∑ c : Fin h_const × Var0 J₀ T t_const ℓ₂,
          if ω₂ c = true then (Δ : ℝ) * ((blockOf J₀ T c.2.1).card : ℝ) else 0 := by
      have hmul := mul_le_mul_of_nonneg_left hV2 hΔ_pos.le
      rw [Finset.mul_sum] at hmul
      exact hmul.trans_eq (Finset.sum_congr rfl fun c _ => by split_ifs <;> ring)
    have hcancel :
        2 * (h_const : ℝ) * (Δ : ℝ) * p₂ *
          ((2 * (J.edgeFinset.card : ℝ) / T) * (D : ℝ) ^ t_const) =
        (4 / 100 : ℝ) * ((J.edgeFinset.card : ℝ) / (M * (d : ℝ))) := by
      dsimp only [p₂, T, Δ, D]; unfold p₂_param c0_const
      have hT_ne : T_param A M d ≠ 0 := ht.hT_pos.ne'
      have hh_ne : (h_const : ℝ) ≠ 0 := by unfold h_const; norm_num
      have hMd_ne : M * (d : ℝ) ≠ 0 := (mul_pos (by linarith) hd_pos).ne'
      have hΔ_ne : (Δ_param A d : ℝ) ≠ 0 := hΔ_pos.ne'
      have hDt_ne : (D_param A M d : ℝ) ^ t_const ≠ 0 := (pow_pos hD_pos t_const).ne'
      generalize (D_param A M d : ℝ) ^ t_const = Dt at hDt_ne ⊢
      field_simp [hT_ne, hh_ne, hMd_ne, hΔ_ne, hDt_ne]; ring
    have hJdiv : (J.edgeFinset.card : ℝ) / (M * (d : ℝ)) ≤ (e : ℝ) := by
      rw [div_le_iff₀ (mul_pos (by linarith) hd_pos)]; linarith
    have h3 : (E_2.card : ℝ) ≤ (4 / 100 : ℝ) * ((J.edgeFinset.card : ℝ) / (M * (d : ℝ))) :=
      (h1.trans h2).trans (hω₂_cost.trans_eq hcancel)
    linarith
  -- Bound 5: |E_3| ≤ (2/100) * e
  have hE3 : (E_3.card : ℝ) ≤ (2 / 100 : ℝ) * (e : ℝ) := by
    let F₃ := Finset.univ.filter
      (fun eg : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } => ω₃ eg = true)
    have hle : E_3.card ≤ F₃.card := by
      have hsub : E_3.image (Sym2.map ψH) ⊆ F₃.image Subtype.val := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨eg, heg, rfl⟩
        rcases (Finset.mem_filter.mp heg).2 with ⟨hmem, htrue⟩
        exact Finset.mem_image.mpr ⟨⟨Sym2.map ψH eg, hmem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩, rfl⟩
      have h1 : E_3.card = (E_3.image (Sym2.map ψH)).card :=
        (Finset.card_image_of_injective E_3 (Sym2.map.injective ψH.injective)).symm
      have h2 : (F₃.image Subtype.val).card ≤ F₃.card := Finset.card_image_le
      exact h1 ▸ (Finset.card_le_card hsub).trans h2
    have h3 : (E_3.card : ℝ) ≤ 2 * p₃ * (J₁.edgeFinset.card : ℝ) :=
      (by exact_mod_cast hle : (E_3.card : ℝ) ≤ (F₃.card : ℝ)).trans hω₃_cost
    have hp3_nn : 0 ≤ p₃ := by
      dsimp only [p₃]; unfold p₃_param c0_const; positivity
    have h4 : 2 * p₃ * (J₁.edgeFinset.card : ℝ) ≤ 2 * p₃ * (M * (d : ℝ) * (e : ℝ)) :=
      mul_le_mul_of_nonneg_left hJ₁_le (by linarith)
    have h5 : 2 * p₃ * (M * (d : ℝ) * (e : ℝ)) = (2 / 100 : ℝ) * (e : ℝ) := by
      dsimp only [p₃]; unfold p₃_param c0_const
      have hMd_ne : M * (d : ℝ) ≠ 0 := (mul_pos (by linarith) hd_pos).ne'
      field_simp [hMd_ne]
    linarith
  -- Combine all 5 bounds
  have htot_nat : e ≤ E_hi.card + E_bad.card + E_1.card + E_2.card + E_3.card := by
    calc e = G.edgeFinset.card := rfl
      _ ≤ (E_hi ∪ E_bad ∪ E_1 ∪ E_2 ∪ E_3).card := Finset.card_le_card hcov
      _ ≤ (E_hi ∪ E_bad ∪ E_1 ∪ E_2).card + E_3.card := Finset.card_union_le _ _
      _ ≤ (E_hi ∪ E_bad ∪ E_1).card + E_2.card + E_3.card := by
          have := Finset.card_union_le (E_hi ∪ E_bad ∪ E_1) E_2; omega
      _ ≤ (E_hi ∪ E_bad).card + E_1.card + E_2.card + E_3.card := by
          have := Finset.card_union_le (E_hi ∪ E_bad) E_1; omega
      _ ≤ E_hi.card + E_bad.card + E_1.card + E_2.card + E_3.card := by
          have := Finset.card_union_le E_hi E_bad; omega
  have htot : (e : ℝ) ≤ (E_hi.card : ℝ) + (E_bad.card : ℝ) + (E_1.card : ℝ) +
      (E_2.card : ℝ) + (E_3.card : ℝ) := by exact_mod_cast htot_nat
  linarith

/-- Red-copy contradiction for Theorem 7.1: any copy `φG : G.Copy R` restricts to a copy of the
good component `F = inducedFin G C₀`, which is killed by Family 1, Family 2, or Family 3. -/
private lemma narrow_degree_red_contradiction {A B M K : ℝ} {d n N a : ℕ}
    (hM : 1 ≤ M) (ht : NarrowThresh A B M K d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C₀ : Finset (Fin n)) (hC₀conn : (inducedFin G C₀).Connected)
    (hC₀a : (inducedFin G C₀).edgeSet.ncard = a)
    (hF_lo : ∀ v : Fin C₀.card, d ≤ (inducedFin G C₀).degree v)
    (hF_hi : ∀ v : Fin C₀.card, (inducedFin G C₀).degree v ≤ Δ_param A d)
    (J J₀ J₁ R : SimpleGraph (Fin N))
    [DecidableRel J.Adj] [DecidableRel J₀.Adj] [DecidableRel J₁.Adj]
    (hJ₀J : J₀ ≤ J) (hJ₁J : J₁ ≤ J) (hD : ∀ w, J.degree w ≤ D_param A M d)
    (ℬ : List (ExtractedBlock N))
    (hpart : ∀ x y : Fin N, J.Adj x y → J₀.Adj x y ∨ ∃ i : Fin ℬ.length, s(x, y) ∈ ℬ[i].E)
    (hnodense₁ : ∀ A₁ B₁ : Finset (Fin N), A₁.card = ℓ₁_param d → B₁.card = ℓ₁_param d →
      Disjoint A₁ B₁ →
      ((∑ b ∈ B₁, (A₁.filter (J₀.Adj b)).card : ℕ) : ℝ) < (1 / 4 : ℝ) * (ℓ₁_param d : ℝ) ^ 2)
    (hno_bad : ∀ φ : (inducedFin G C₀).Copy J₁,
      let φJ : (inducedFin G C₀).Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩
      ¬IsRepeatBad ℬ (θ_param d) a φJ ∧
      ¬IsTupleBad J₀ (s_param d) (ε_param d) (T_param A M d) a φJ)
    (ω₁ : Fin ℬ.length → Bool)
    (hω₁_avoid : ∀ φ : (inducedFin G C₀).Copy J₁,
      let φJ : (inducedFin G C₀).Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ.toHom, φ.injective⟩
      IsHighKCopy ℬ (θ_param d) a φ → ¬IsRepeatBad ℬ (θ_param d) a φJ →
        ∃ i : Fin ℬ.length, ω₁ i = true ∧ ((copyImgEdges φ) ∩ ℬ[i].E).Nonempty)
    (ω₂ : Fin h_const × Var0 J₀ (T_param A M d) t_const (ℓ₂_param d) → Bool)
    (hω₂_avoid : ∀ σ : SeedConfig (inducedFin G C₀) J₁
        (3 * (C₀.card / (d + 1)) + 2 * Nat.floor (2 * ps_param A M d * (C₀.card : ℝ))),
      IsFam2Eligible (inducedFin G C₀) J₀ J₁ (s_param d) (ℓ₁_param d) a (Δ_param A d)
        (ε_param d) (T_param A M d) σ →
      ∃ M' : Finset (Fin C₀.card), M' ⊆ NonIgnNonSing J₀ (s_param d) (ε_param d) (T_param A M d) σ ∧
        Nat.floor (θ_param d * (a : ℝ) / (ε_param d * (d : ℝ))) <
          (M'.filter (fun v => ∀ y ∈ σ.rawList J₀ (ε_param d) v,
            ∃ (j : Fin h_const) (S : Var0 J₀ (T_param A M d) t_const (ℓ₂_param d)),
              ω₂ (j, S) = true ∧ y ∈ blockOf J₀ (T_param A M d) S.1)).card)
    (ω₃ : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset } → Bool)
    (hω₃_avoid : ∀ σ : SeedConfig (inducedFin G C₀) J₁
        (3 * (C₀.card / (d + 1)) + 2 * Nat.floor (2 * ps_param A M d * (C₀.card : ℝ))),
      IsFam3Eligible (inducedFin G C₀) J₀ J₁ a (ε_param d) σ →
      ∃ (M_sing : Finset (Fin C₀.card)) (g : Fin C₀.card → Fin N),
        M_sing ⊆ SingRoles J₀ (ε_param d) σ ∧ Set.InjOn g M_sing ∧
        (∀ v ∈ M_sing, σ.rawList J₀ (ε_param d) v = {g v}) ∧
        ∀ U ⊆ M_sing, U.card ≤ Nat.floor (θ_param d * (a : ℝ) / (ε_param d * (d : ℝ))) →
          ∃ e : { e : Sym2 (Fin N) // e ∈ J₁.edgeFinset },
            e.1 ∈ detEdges (inducedFin G C₀) J₁ M_sing g ∧
            (∀ v ∈ U, g v ∉ e.1) ∧ ω₃ e = true)
    (hR_iff : ∀ x y : Fin N, R.Adj x y ↔
      J₁.Adj x y ∧
      (∀ i : Fin ℬ.length, ω₁ i = true → s(x, y) ∉ ℬ[i].E) ∧
      x ∉ ((Finset.univ.filter (fun c => ω₂ c = true)).biUnion
        (fun c => blockOf J₀ (T_param A M d) c.2.1)) ∧
      y ∉ ((Finset.univ.filter (fun c => ω₂ c = true)).biUnion
        (fun c => blockOf J₀ (T_param A M d) c.2.1)) ∧
      (∀ h : s(x, y) ∈ J₁.edgeFinset, ω₃ ⟨s(x, y), h⟩ = false))
    (φG : G.Copy R) : False := by
  classical
  let F := inducedFin G C₀
  let Δ := Δ_param A d
  let ℓ₁ := ℓ₁_param d
  let s := s_param d
  let θ := θ_param d
  let ε := ε_param d
  let T := T_param A M d
  let p_s := ps_param A M d
  let u := Nat.floor (θ * (a : ℝ) / (ε * (d : ℝ)))
  let m_seed := 3 * (C₀.card / (d + 1)) + 2 * Nat.floor (2 * p_s * (C₀.card : ℝ))
  let V₂ : Finset (Fin N) :=
    (Finset.univ.filter (fun c => ω₂ c = true)).biUnion (fun c => blockOf J₀ T c.2.1)
  have hRJ₁ : R ≤ J₁ := fun _ _ h => (hR_iff _ _).mp h |>.1
  let ι := C₀.orderEmbOfFin rfl
  let φR : F.Copy R :=
    ⟨⟨fun v => φG (ι v), fun h => φG.toHom.map_rel h⟩, φG.injective.comp ι.injective⟩
  let φ₁ : F.Copy J₁ := ⟨(SimpleGraph.Hom.ofLE hRJ₁).comp φR.toHom, φR.injective⟩
  let φJ : F.Copy J := ⟨(SimpleGraph.Hom.ofLE hJ₁J).comp φ₁.toHom, φ₁.injective⟩
  rcases hno_bad φ₁ with ⟨hnorep, hnotup⟩
  -- Family 1 eliminates high-K copies
  have hlowK : ¬IsHighKCopy ℬ θ a φ₁ := by
    intro hhigh
    rcases hω₁_avoid φ₁ hhigh hnorep with ⟨i, hωi, e, he⟩
    rcases Finset.mem_inter.mp he with ⟨heimg, heB⟩
    rcases Finset.mem_image.mp heimg with ⟨eF, heF, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at heF
    induction eF using Sym2.ind with
    | _ x y =>
      have hadjR : R.Adj (φR x) (φR y) := φR.toHom.map_rel heF
      exact ((hR_iff _ _).mp hadjR).2.1 i hωi heB
  -- Obtain a good seed configuration for φ₁
  obtain ⟨σ, _, hExc_vol, hExc_card, _, htrue_in, _, hlist_lt, hign_vol⟩ :=
    exists_good_seedConfig F hC₀conn hF_lo hF_hi J J₀ J₁ hJ₀J hJ₁J hD ℬ hpart hnodense₁
      ht.hε_pos ht.hε_le ht.hps_pos ht.hps_le1 ht.hℓ₁_ge2 ht.hℓ₁_le_d le_rfl
      (narrow_seed_hlll hM ht) φ₁ hlowK hnotup
  let Exc : Finset (Fin C₀.card) := Finset.univ.filter (fun v : Fin C₀.card =>
    2 * ε * (F.degree v : ℝ) <
      (((F.neighborFinset v).filter (fun w => ¬J₀.Adj (φ₁ v) (φ₁ w))).card : ℝ))
  have hExc_le_u : Exc.card ≤ u := Nat.le_floor hExc_card
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have : 16 ≤ Δ := ht.hd_ge.trans ht.hΔ_ge_d
    exact_mod_cast (by omega : 0 < Δ)
  by_cases hcase : (a : ℝ) / 8 ≤ ∑ v ∈ (NonIgnNonSing J₀ s ε T σ) \ Exc, (F.degree v : ℝ)
  · -- Case 1: Family 2 eliminates φR
    let Mset := (NonIgnNonSing J₀ s ε T σ) \ Exc
    have hMcard : (a : ℝ) / (16 * (Δ : ℝ)) ≤ (Mset.card : ℝ) := by
      have hsum_le : ∑ v ∈ Mset, (F.degree v : ℝ) ≤ (Mset.card : ℝ) * (Δ : ℝ) := by
        calc ∑ v ∈ Mset, (F.degree v : ℝ)
            ≤ ∑ _v ∈ Mset, (Δ : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hF_hi v
          _ = (Mset.card : ℝ) * (Δ : ℝ) := by simp
      rw [div_le_iff₀ (by positivity)]
      linarith
    have helig₂ : IsFam2Eligible F J₀ J₁ s ℓ₁ a Δ ε T σ :=
      ⟨hlist_lt, Mset, φ₁, Finset.sdiff_subset, φ₁.injective.injOn,
        fun v hv => htrue_in v (Finset.mem_sdiff.mp hv).2, hMcard⟩
    rcases hω₂_avoid σ helig₂ with ⟨M', _, hcov_gt⟩
    let Cov := M'.filter (fun v => ∀ y ∈ σ.rawList J₀ ε v,
      ∃ (j : Fin h_const) (S : Var0 J₀ T t_const (ℓ₂_param d)),
        ω₂ (j, S) = true ∧ y ∈ blockOf J₀ T S.1)
    have hnot_sub : ¬(Cov ⊆ Exc) := fun hsub =>
      not_lt_of_ge ((Finset.card_le_card hsub).trans hExc_le_u) hcov_gt
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨v, hvCov, hvNotExc⟩
    have hv_in : φ₁ v ∈ σ.rawList J₀ ε v := htrue_in v hvNotExc
    rcases (Finset.mem_filter.mp hvCov).2 (φ₁ v) hv_in with ⟨j, S, hω₂t, hmemB⟩
    have hv_V₂ : φR v ∈ V₂ := Finset.mem_biUnion.mpr
      ⟨(j, S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₂t⟩, hmemB⟩
    have hdeg_pos : 0 < (F.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only [F]
      have h1 := hF_lo v; have h2 := ht.hd_ge; omega
    rcases Finset.card_pos.mp hdeg_pos with ⟨w, hw⟩
    have hadjF : F.Adj v w := (SimpleGraph.mem_neighborFinset F v w).mp hw
    exact ((hR_iff _ _).mp (φR.toHom.map_rel hadjF)).2.2.1 hv_V₂
  · -- Case 2: Family 3 eliminates φR
    push Not at hcase
    let M_sing := (SingRoles J₀ ε σ) \ Exc
    have hMs_sub : M_sing ⊆ SingRoles J₀ ε σ := Finset.sdiff_subset
    have hMs_eq : ∀ v ∈ M_sing, σ.rawList J₀ ε v = {φ₁ v} := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotExc⟩
      have hcard1 : (σ.rawList J₀ ε v).card = 1 := (Finset.mem_filter.mp hvS).2
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
      have hmem : φ₁ v ∈ σ.rawList J₀ ε v := htrue_in v hvNotExc
      rw [hy, Finset.mem_singleton] at hmem
      rw [hy, hmem]
    have hdet_ge : (a : ℝ) / 2 ≤ ((detEdges F J₁ M_sing φ₁).card : ℝ) := by
      let GoodE := F.edgeFinset.filter (fun eg => ∀ w ∈ eg, w ∈ M_sing)
      let BadE := F.edgeFinset.filter (fun eg => ¬(∀ w ∈ eg, w ∈ M_sing))
      let BadV := Finset.univ \ M_sing
      have hdet_eq : (detEdges F J₁ M_sing φ₁).card = GoodE.card := by
        have hsub : GoodE.image (Sym2.map φ₁) ⊆ J₁.edgeFinset := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨eg, heg, rfl⟩
          have hegF : eg ∈ F.edgeFinset := (Finset.mem_filter.mp heg).1
          rw [SimpleGraph.mem_edgeFinset] at hegF ⊢
          induction eg using Sym2.ind with
          | _ x y => exact φ₁.toHom.map_rel hegF
        dsimp only [detEdges]
        rw [Finset.inter_eq_left.mpr hsub]
        exact Finset.card_image_of_injective GoodE
          (Sym2.map.injective (show Function.Injective (fun v => φ₁ v) from φ₁.injective))
      have hpart_F : GoodE.card + BadE.card = a := by
        have h1 : GoodE.card + BadE.card = F.edgeFinset.card :=
          Finset.card_filter_add_card_filter_not (s := F.edgeFinset)
            (fun eg => ∀ w ∈ eg, w ∈ M_sing)
        have h2 : F.edgeFinset.card = a := by
          rw [← hC₀a, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        omega
      have hBadE_le : BadE.card ≤ ∑ v ∈ BadV, F.degree v := by
        have hsub : BadE ⊆ BadV.biUnion (fun v => F.incidenceFinset v) := by
          intro eg heg
          rcases Finset.mem_filter.mp heg with ⟨hegF, hnot⟩
          push Not at hnot
          rcases hnot with ⟨v, hv_eg, hv_notM⟩
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notM⟩,
            SimpleGraph.mem_incidenceFinset.mpr
              ⟨SimpleGraph.mem_edgeFinset.mp hegF, hv_eg⟩⟩
        calc BadE.card ≤ (BadV.biUnion (fun v => F.incidenceFinset v)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ v ∈ BadV, (F.incidenceFinset v).card := Finset.card_biUnion_le
          _ = ∑ v ∈ BadV, F.degree v :=
              Finset.sum_congr rfl fun v _ => F.card_incidenceFinset_eq_degree v
      let Ign := Finset.univ.filter (fun v : Fin C₀.card =>
        σ.rawList J₀ ε v = ∅ ∨
        ∃ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card ∧ W.card ≤ s ∧ ((commonNbrs J₀ W).card : ℝ) ≤ T)
      have hBadV_sub : BadV ⊆ Ign ∪ ((NonIgnNonSing J₀ s ε T σ) \ Exc) ∪ Exc := by
        intro v hv
        have hvNotM : v ∉ M_sing := (Finset.mem_sdiff.mp hv).2
        by_cases hvExc : v ∈ Exc
        · exact Finset.mem_union_right _ hvExc
        · apply Finset.mem_union_left
          have hvNotSing : v ∉ SingRoles J₀ ε σ := fun hS =>
            hvNotM (Finset.mem_sdiff.mpr ⟨hS, hvExc⟩)
          have hne1 : (σ.rawList J₀ ε v).card ≠ 1 := fun hc =>
            hvNotSing (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          by_cases h0 : (σ.rawList J₀ ε v).card = 0
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.card_eq_zero.mp h0)⟩)
          · have hge2 : 2 ≤ (σ.rawList J₀ ε v).card := by omega
            by_cases hall : ∀ W ⊆ σ.rawList J₀ ε v, 2 ≤ W.card → W.card ≤ s →
                T < ((commonNbrs J₀ W).card : ℝ)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2, hall⟩, hvExc⟩)
            · push Not at hall
              exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hall⟩)
      have hBadV_sum : (∑ v ∈ BadV, (F.degree v : ℝ)) ≤ (a : ℝ) / 2 := by
        have h1 : (∑ v ∈ BadV, (F.degree v : ℝ)) ≤
            (∑ v ∈ Ign, (F.degree v : ℝ)) +
            (∑ v ∈ (NonIgnNonSing J₀ s ε T σ) \ Exc, (F.degree v : ℝ)) +
            (∑ v ∈ Exc, (F.degree v : ℝ)) := by
          have ha : (∑ v ∈ BadV, (F.degree v : ℝ)) ≤
              ∑ v ∈ Ign ∪ ((NonIgnNonSing J₀ s ε T σ) \ Exc) ∪ Exc, (F.degree v : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hBadV_sub (fun _ _ _ => Nat.cast_nonneg _)
          have hb1 := Finset.sum_union_inter
            (s₁ := Ign ∪ ((NonIgnNonSing J₀ s ε T σ) \ Exc))
            (s₂ := Exc) (f := fun v => (F.degree v : ℝ))
          have hb2 : (0 : ℝ) ≤
              ∑ v ∈ (Ign ∪ ((NonIgnNonSing J₀ s ε T σ) \ Exc)) ∩ Exc, (F.degree v : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hc1 := Finset.sum_union_inter (s₁ := Ign)
            (s₂ := (NonIgnNonSing J₀ s ε T σ) \ Exc) (f := fun v => (F.degree v : ℝ))
          have hc2 : (0 : ℝ) ≤
              ∑ v ∈ Ign ∩ ((NonIgnNonSing J₀ s ε T σ) \ Exc), (F.degree v : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith only [ha, hb1, hb2, hc1, hc2]
        have h2 : (2 * θ / ε) * (a : ℝ) ≤ (1 / 4 : ℝ) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right ht.hθ_eps (Nat.cast_nonneg a)
        linarith [show 2 * (θ * (a : ℝ) / ε) = (2 * θ / ε) * (a : ℝ) by ring]
      have hBadEr : (BadE.card : ℝ) ≤ (a : ℝ) / 2 :=
        (by exact_mod_cast hBadE_le :
          (BadE.card : ℝ) ≤ ∑ v ∈ BadV, (F.degree v : ℝ)).trans hBadV_sum
      have hpartr : (GoodE.card : ℝ) + (BadE.card : ℝ) = (a : ℝ) := by exact_mod_cast hpart_F
      rw [hdet_eq]; linarith
    have helig₃ : IsFam3Eligible F J₀ J₁ a ε σ :=
      ⟨M_sing, φ₁, hMs_sub, φ₁.injective.injOn, hMs_eq, hdet_ge⟩
    rcases hω₃_avoid σ helig₃ with ⟨M', g', _, _, hg'eq, hkill⟩
    rcases hkill (M' ∩ Exc) Finset.inter_subset_left
        ((Finset.card_le_card Finset.inter_subset_right).trans hExc_le_u) with
      ⟨eJ, he_det, hdisjU, hω₃t⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp he_det).1 with ⟨eF, heF, hmap⟩
    rcases Finset.mem_filter.mp heF with ⟨heF_mem, hallM'⟩
    rw [SimpleGraph.mem_edgeFinset] at heF_mem
    induction eF using Sym2.ind with
    | _ v₁ v₂ =>
      have hv₁M : v₁ ∈ M' := hallM' v₁ (Sym2.mem_mk_left v₁ v₂)
      have hv₂M : v₂ ∈ M' := hallM' v₂ (Sym2.mem_mk_right v₁ v₂)
      have hv₁NotExc : v₁ ∉ Exc := fun hv₁E =>
        hdisjU v₁ (Finset.mem_inter.mpr ⟨hv₁M, hv₁E⟩) (hmap ▸ Sym2.mem_mk_left _ _)
      have hv₂NotExc : v₂ ∉ Exc := fun hv₂E =>
        hdisjU v₂ (Finset.mem_inter.mpr ⟨hv₂M, hv₂E⟩) (hmap ▸ Sym2.mem_mk_right _ _)
      have hφ₁ : φ₁ v₁ = g' v₁ := by
        have h := htrue_in v₁ hv₁NotExc
        rw [hg'eq v₁ hv₁M, Finset.mem_singleton] at h; exact h
      have hφ₂ : φ₁ v₂ = g' v₂ := by
        have h := htrue_in v₂ hv₂NotExc
        rw [hg'eq v₂ hv₂M, Finset.mem_singleton] at h; exact h
      have heq : s(φR v₁, φR v₂) = eJ.1 := by
        change s(φ₁ v₁, φ₁ v₂) = eJ.1
        rw [hφ₁, hφ₂]; exact hmap
      have hfalse : ω₃ eJ = false := by
        have hadjR := ((hR_iff _ _).mp (φR.toHom.map_rel heF_mem)).2.2.2.2
        have hm : s(φR v₁, φR v₂) ∈ J₁.edgeFinset := heq ▸ eJ.2
        have hsub : (⟨s(φR v₁, φR v₂), hm⟩ : { e // e ∈ J₁.edgeFinset }) = eJ := Subtype.ext heq
        rw [← hsub]; exact hadjR hm
      rw [hfalse] at hω₃t
      exact Bool.false_ne_true hω₃t

/-- Core contradiction for Theorem 7.1 at a single `d` satisfying `NarrowThresh A B M K d`. -/
private lemma narrow_degree_contradiction_core {A B M K : ℝ} {d n k a : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (ht : NarrowThresh A B M K d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (hdeg_lo : ∀ v : Fin n, d ≤ G.degree v)
    (hdeg_hi : ∀ v : Fin n, (G.degree v : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7)
    (hloc : ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ 2 * (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ))
    (hsr : (sizeRamsey G G : ℝ) ≤ M * (d : ℝ) * (G.edgeSet.ncard : ℝ))
    (𝒞 : Finset (Finset (Fin n)))
    (h𝒞prop : ∀ C ∈ 𝒞, C.Nonempty ∧ (inducedFin G C).Connected ∧
      (∀ u ∈ C, ∀ v : Fin n, G.Adj u v → v ∈ C) ∧
      C.card = k ∧ (inducedFin G C).edgeSet.ncard = a)
    (h𝒞noniso : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
      IsEmpty (inducedFin G C₁ ≃g inducedFin G C₂))
    (h𝒞card : Real.exp ((a : ℝ) * (Real.log (d : ℝ) -
      Real.log (Real.log (Real.log (d : ℝ))) - K)) ≤ (𝒞.card : ℝ)) : False := by
  classical
  let Δ := Δ_param A d
  let D := D_param A M d
  let ℓ₁ := ℓ₁_param d
  let ℓ₂ := ℓ₂_param d
  let ρ₂ := ρ₂_param d
  let θ := θ_param d
  let T := T_param A M d
  let ε := ε_param d
  let s := s_param d
  let T' := T'_param A M d
  let pK := pK_param A M d
  let p_s := ps_param A M d
  let p₂ := p₂_param A M d
  let β := β_param d
  let p₃ := p₃_param M d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 0 < d)
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [ht.hL_ge]
  have hD_pos : 0 < D := by have := ht.hD_ge16; omega
  have hΔG : ∀ v : Fin n, G.degree v ≤ Δ := fun v => Nat.le_floor (hdeg_hi v)
  have hΔ_pos : 0 < Δ := by have := ht.hd_ge; have := ht.hΔ_ge_d; omega
  have h𝒞ne : 𝒞.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at h𝒞card
    linarith [Real.exp_pos ((a : ℝ) * (Real.log (d : ℝ) -
      Real.log (Real.log (Real.log (d : ℝ))) - K))]
  -- Extract degree bounds on any component C ∈ 𝒞
  have hcomp_deg : ∀ C ∈ 𝒞,
      (∀ v : Fin C.card, d ≤ (inducedFin G C).degree v) ∧
      (∀ v : Fin C.card, (inducedFin G C).degree v ≤ Δ) := by
    intro C hC
    have hclosed := (h𝒞prop C hC).2.2.1
    have hdeg_eq : ∀ v : Fin C.card,
        (inducedFin G C).degree v = G.degree (C.orderEmbOfFin rfl v) := by
      intro v
      rw [inducedFin_degree_eq, SimpleGraph.degree]
      congr 1; ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hclosed _ (Finset.orderEmbOfFin_mem C rfl v) w h, h⟩⟩
    exact ⟨fun v => hdeg_eq v ▸ hdeg_lo _, fun v => hdeg_eq v ▸ hΔG _⟩
  -- Deduce d + 1 ≤ k, d * k ≤ 2 * a, 2 * a ≤ Δ * k
  rcases h𝒞ne with ⟨C_wit, hC_wit⟩
  have hCw_prop := h𝒞prop C_wit hC_wit
  have hk_ge : d + 1 ≤ k := by
    rcases hCw_prop.1 with ⟨u, hu⟩
    have hsub : insert u (G.neighborFinset u) ⊆ C_wit := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvN
      · exact hu
      · exact hCw_prop.2.2.1 u hu v ((SimpleGraph.mem_neighborFinset G u v).mp hvN)
    have hnotmem : u ∉ G.neighborFinset u := fun h =>
      G.loopless.irrefl u ((SimpleGraph.mem_neighborFinset G u u).mp h)
    have hcard : d + 1 ≤ (insert u (G.neighborFinset u)).card := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg_lo u; omega
    exact hcard.trans ((Finset.card_le_card hsub).trans_eq hCw_prop.2.2.2.1)
  have ha_lo : d * k ≤ 2 * a := by
    have h1 := (inducedFin G C_wit).sum_degrees_eq_twice_card_edges
    have h2 : (inducedFin G C_wit).edgeFinset.card = a := by
      rw [← hCw_prop.2.2.2.2, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h3 : C_wit.card * d ≤ ∑ v : Fin C_wit.card, (inducedFin G C_wit).degree v := by
      calc C_wit.card * d = ∑ _v : Fin C_wit.card, d := by simp
        _ ≤ ∑ v : Fin C_wit.card, (inducedFin G C_wit).degree v :=
            Finset.sum_le_sum fun v _ => (hcomp_deg C_wit hC_wit).1 v
    have hcard : C_wit.card = k := hCw_prop.2.2.2.1
    rw [h2] at h1
    nlinarith [h1, h3, hcard]
  have ha_hi : 2 * a ≤ Δ * k := by
    have h1 := (inducedFin G C_wit).sum_degrees_eq_twice_card_edges
    have h2 : (inducedFin G C_wit).edgeFinset.card = a := by
      rw [← hCw_prop.2.2.2.2, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h3 : ∑ v : Fin C_wit.card, (inducedFin G C_wit).degree v ≤ C_wit.card * Δ := by
      calc ∑ v : Fin C_wit.card, (inducedFin G C_wit).degree v
          ≤ ∑ _v : Fin C_wit.card, Δ :=
            Finset.sum_le_sum fun v _ => (hcomp_deg C_wit hC_wit).2 v
        _ = C_wit.card * Δ := by simp
    have hcard : C_wit.card = k := hCw_prop.2.2.2.1
    rw [h2] at h1
    nlinarith [h1, h3, hcard]
  have hkpos : 0 < k := by omega
  have hapos : 0 < a := by
    have hdk : 16 * 17 ≤ d * k := Nat.mul_le_mul ht.hd_ge (by have := ht.hd_ge; omega)
    omega
  -- Step 1: Minimal host H and high-degree deletion J
  rcases exists_min_sizeRamsey_host G with ⟨N, H, hHcard, hHram⟩
  have hH_le : (H.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (G.edgeFinset.card : ℝ) := by
    have h1 : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h2 : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h1, h2, hHcard]; exact hsr
  let V_hi : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => D < H.degree w)
  let J : SimpleGraph (Fin N) := deleteVertices H V_hi
  have hJH : J ≤ H := deleteVertices_le H V_hi
  have hDJ : ∀ w : Fin N, J.degree w ≤ D := deleteVertices_degree_le H D
  have hJ_le : (J.edgeFinset.card : ℝ) ≤ M * (d : ℝ) * (G.edgeFinset.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hJH) :
      (J.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card : ℝ)).trans hH_le
  have he_ge1 : 1 ≤ G.edgeFinset.card := by
    have h1 : d ≤ G.degree ⟨0, hn⟩ := hdeg_lo ⟨0, hn⟩
    have h2 : G.degree ⟨0, hn⟩ ≤ ∑ v : Fin n, G.degree v :=
      Finset.single_le_sum (f := fun v : Fin n => G.degree v)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    rw [G.sum_degrees_eq_twice_card_edges] at h2
    have := ht.hd_ge; omega
  -- Step 2: Two-scale dense bipartite block extraction on J
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos hd_pos _
  obtain ⟨ℬ, J₀, _, hJ₀J, hℬprop, hℬdisj, hJpart, _, hnodense₁, hnodense₂⟩ :=
    exists_two_scale_extraction J ℓ₁ ℓ₂ (by have := ht.hℓ₁_ge2; omega) ht.hℓ₂_ge1
      (1 / 4 : ℝ) ρ₂ (by norm_num) hρ₂_pos
  have hBsz : ∀ i : Fin ℬ.length, ℬ[i].E.card ≤ ℓ₂ * ℓ₂ := by
    intro i
    have hbi := hℬprop ℬ[i] (List.getElem_mem _)
    dsimp only at hbi
    split_ifs at hbi
    · exact hbi.2.2.2.2.2.2
    · exact hbi.2.2.2.2.2.2.trans (Nat.mul_le_mul ht.hℓ₁_le_ℓ₂ ht.hℓ₁_le_ℓ₂)
  have hDJ₀ : ∀ w : Fin N, J₀.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJ₀J).trans (hDJ w)
  have hcodeg : ∀ x : Fin N, (codegNbrs J₀ T' x).card < ℓ₂ :=
    card_codegNbrs_lt J₀ ht.hℓ₂_ge1 hD_pos hρ₂_pos.le ht.hT'_q ht.hT'_ρ hDJ₀ hnodense₂
  -- Step 3: Good type selection and bad-edge pruning
  have hε_pos : 0 < ε := ht.hε_pos
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hsε : (s : ℝ) * (5 * ε) ≤ 1 / 4 := by
    have hfl : (s : ℝ) ≤ (20 * ε)⁻¹ := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hfl (show 0 ≤ 5 * ε by positivity)
    have heq : (20 * ε)⁻¹ * (5 * ε) = 1 / 4 := by field_simp [hε_ne]; ring
    linarith only [hmul, heq]
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; unfold θ_param L0_const
    have : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [ht.hlogL_ge]
    positivity
  let j := Nat.floor (θ * (a : ℝ) / 6)
  have hj_le : (j : ℝ) ≤ θ * (a : ℝ) / 6 := Nat.floor_le (by positivity)
  obtain ⟨C₀, hC₀mem, S_bad, _, hSbad_card, hno_bad⟩ :=
    exists_good_type_and_prune G J J₀ hJ₀J hDJ hD_pos ℬ hℬdisj hBsz 𝒞 ⟨C_wit, hC_wit⟩
      h𝒞prop h𝒞noniso (fun v => by have := hdeg_lo v; have := ht.hd_ge; omega) hkpos hapos
      ht.hT_pos ht.hT_le_D hε_pos.le hsε hj_le
      (narrow_good_type_havg hA hM ht hk_ge ha_lo hJ_le he_ge1 h𝒞card)
  let J₁ := deleteEdgeFinset J S_bad
  have hJ₁J : J₁ ≤ J := deleteEdgeFinset_le J S_bad
  have hDJ₁ : ∀ w : Fin N, J₁.degree w ≤ D := fun w =>
    (SimpleGraph.degree_le_of_le hJ₁J).trans (hDJ w)
  let F := inducedFin G C₀
  have hC₀_prop := h𝒞prop C₀ hC₀mem
  have hC₀k : C₀.card = k := hC₀_prop.2.2.2.1
  have hC₀a : F.edgeSet.ncard = a := hC₀_prop.2.2.2.2
  have hF_lo : ∀ v : Fin C₀.card, d ≤ F.degree v := (hcomp_deg C₀ hC₀mem).1
  have hF_hi : ∀ v : Fin C₀.card, F.degree v ≤ Δ := (hcomp_deg C₀ hC₀mem).2
  have hΔ_le_D : Δ ≤ D := by
    have hDceil : 16 * (M * (d : ℝ)) * (Δ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 1 ≤ d)
    have h1 : (1 : ℝ) ≤ 16 * (M * (d : ℝ)) := by
      have hMd := one_le_mul_of_one_le_of_one_le hM hd1
      linarith only [hMd]
    have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ))
    exact_mod_cast (show (Δ : ℝ) ≤ (D : ℝ) by linarith only [hDceil, hmul])
  have hDF : ∀ v : Fin C₀.card, F.degree v ≤ D := fun v => (hF_hi v).trans hΔ_le_D
  -- Step 4: Family 1 coloring
  have hpK_nn : 0 ≤ pK := by
    dsimp only [pK]; unfold pK_param θ_param CK_const L0_const
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by have := ht.hD_ge16; omega : 1 ≤ D)
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
    have hLL : 0 < Real.log (Real.log (d : ℝ)) := by linarith only [ht.hlogL_ge]
    positivity
  let cost₁ : Fin ℬ.length → ℝ := fun i =>
    2 * B * Real.log (d : ℝ) * (if ℬ[i].isScale2 then (ℓ₂ : ℝ) else (ℓ₁ : ℝ))
  have hcost₁_nn : ∀ i, 0 ≤ cost₁ i := fun i => by
    dsimp only [cost₁]; split_ifs <;> positivity
  have hlll₁ := narrow_fam1_hlll hM ht hk_ge ha_lo ha_hi
  rw [← hC₀k] at hlll₁
  obtain ⟨ω₁, hω₁_avoid, hω₁_cost⟩ :=
    exists_family1_coloring F hC₀_prop.2.1 hC₀a J J₁ hJ₁J hDJ ℬ hℬdisj hBsz
      hpK_nn ht.hpK_le1 cost₁ hcost₁_nn hlll₁
  -- Step 5: Family 2 coloring
  let u := Nat.floor (θ * (a : ℝ) / (ε * (d : ℝ)))
  let m_seed := 3 * (C₀.card / (d + 1)) + 2 * Nat.floor (2 * p_s * (C₀.card : ℝ))
  have hT'_nn : 0 ≤ T' := mul_nonneg ht.hT_pos.le (Real.rpow_nonneg hd_pos.le _)
  have hT'_le_T : T' ≤ T := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := ht.hd_ge; omega : 1 ≤ d)
    have h1 : (d : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 ht.hT_pos.le
    dsimp only [T']; unfold T'_param
    linarith only [hmul]
  have hp₂_nn : 0 ≤ p₂ := by
    dsimp only [p₂]; unfold p₂_param c0_const
    have hT0 := ht.hT_pos.le
    have hDt : (0 : ℝ) ≤ (D : ℝ) ^ t_const :=
      pow_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ (D : ℝ)) t_const
    have hh : (0 : ℝ) ≤ (h_const : ℝ) := Nat.cast_nonneg _
    have hΔ0 : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg (by norm_num) hT0)
      (mul_nonneg (mul_nonneg (mul_nonneg hh (mul_nonneg (by linarith only [hM]) hd_pos.le))
        hΔ0) hDt)
  have hβ_nn : 0 ≤ β := Real.rpow_nonneg hL_pos.le _
  have hϑ_nn : 0 ≤ Real.log (2 * (D : ℝ) / T) / ((s - 1 : ℕ) : ℝ) := by
    have h2 : (1 : ℝ) ≤ 2 * (D : ℝ) / T := by
      rw [one_le_div ht.hT_pos]; linarith only [ht.hT_le_D, ht.hT_pos]
    exact div_nonneg (Real.log_nonneg h2) (Nat.cast_nonneg _)
  have hΔ_up : (Δ : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 := Nat.floor_le (by positivity)
  have hu_le_fam2 : (u : ℝ) ≤ (β * (a : ℝ) / (16 * (Δ : ℝ))) / 2 := by
    have hfl : (u : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) := Nat.floor_le (by positivity)
    have hΔ_posr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
    have h1 : (u : ℝ) * (32 * (Δ : ℝ)) ≤ β * (a : ℝ) := by
      have hstep1 := mul_le_mul hfl hΔ_up hΔ_posr.le (by positivity)
      have hstep2 : (θ * (a : ℝ) / (ε * (d : ℝ))) * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7) =
          (θ / ε) * (A * (Real.log (d : ℝ)) ^ kappa7) * (a : ℝ) := by
        field_simp [hε_ne, hd_pos.ne']
      rw [hstep2] at hstep1
      have hstep3 := mul_le_mul_of_nonneg_right ht.hθ_u_fam2
        (show 0 ≤ 32 * A * (Real.log (d : ℝ)) ^ kappa7 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hstep3
      have hstep4 := mul_le_mul_of_nonneg_right hstep3 (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))
      have heq1 : (u : ℝ) * (32 * (Δ : ℝ)) = 32 * ((u : ℝ) * (Δ : ℝ)) := by ring
      have heq2 : (θ / ε) * (32 * A * (Real.log (d : ℝ)) ^ kappa7) * (a : ℝ) =
          32 * ((θ / ε) * (A * (Real.log (d : ℝ)) ^ kappa7) * (a : ℝ)) := by ring
      linarith only [hstep1, hstep4, heq1, heq2]
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    linarith only [h1]
  have hβ_le' : ((1 / 2 : ℝ) * min 1
      (p₂ * ((1 / (2 * (t_const.factorial : ℝ) * (8 : ℝ) ^ t_const)) * T ^ t_const))) ^ h_const ≥
      β := by
    have h := ht.hβ_le
    unfold ct_const at h
    exact h
  have hlll₂ := narrow_fam2_hlll hA ht hk_ge ha_lo
  rw [← hC₀k] at hlll₂
  obtain ⟨ω₂, hω₂_avoid, hω₂_cost⟩ :=
    exists_family2_coloring (m_seed := m_seed) (ε := ε) F J J₀ J₁ hJ₀J hD_pos hΔ_pos hDF hDJ₀ hDJ₁
      ht.hs_ge2 (by unfold t_const; norm_num) ht.hℓ₂_ge1 (by unfold h_const; norm_num)
      (show ε < 1 / 4 by linarith only [ht.hε_le]) ht.hT_pos ht.hT_big hT'_nn hT'_le_T hp₂_nn
      ht.hp₂_le1 hβ_nn hcodeg ht.hbad_frac hϑ_nn ht.hϑ_small ht.hshrink hβ_le' hu_le_fam2 hlll₂
  -- Step 6: Family 3 coloring
  have hp₃_nn : 0 ≤ p₃ := by dsimp only [p₃]; unfold p₃_param c0_const; positivity
  have huΔ : (u : ℝ) * (Δ : ℝ) ≤ (a : ℝ) / 4 := by
    have hfl : (u : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) := Nat.floor_le (by positivity)
    have hstep1 := mul_le_mul hfl hΔ_up (Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ)) (by positivity)
    have hstep2 : (θ * (a : ℝ) / (ε * (d : ℝ))) * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7) =
        (θ * A * (Real.log (d : ℝ)) ^ kappa7 / ε) * (a : ℝ) := by
      field_simp [hε_ne, hd_pos.ne']
    rw [hstep2] at hstep1
    have hstep3 := mul_le_mul_of_nonneg_right ht.hθ_Δ_eps (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))
    linarith only [hstep1, hstep3]
  have hu_le_k : 2 * u ≤ C₀.card := by
    have hfl : (u : ℝ) ≤ θ * (a : ℝ) / (ε * (d : ℝ)) := Nat.floor_le (by positivity)
    have ha_hir : 2 * (a : ℝ) ≤ (Δ : ℝ) * (k : ℝ) := by exact_mod_cast ha_hi
    have ha_up : (a : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 * (k : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hΔ_up (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
      linarith only [ha_hir, hmul]
    have h1 : θ * (a : ℝ) / (ε * (d : ℝ)) ≤
        (θ * A * (Real.log (d : ℝ)) ^ kappa7 / ε) * ((k : ℝ) / 2) := by
      have heq : (θ * A * (Real.log (d : ℝ)) ^ kappa7 / ε) * ((k : ℝ) / 2) =
          θ * (A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7 * (k : ℝ) / 2) / (ε * (d : ℝ)) := by
        field_simp [hε_ne, hd_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_up hθ_pos.le) (by positivity)
    have h2 : (u : ℝ) ≤ (1 / 4 : ℝ) * ((k : ℝ) / 2) :=
      hfl.trans (h1.trans (mul_le_mul_of_nonneg_right ht.hθ_Δ_eps (by positivity)))
    have h3 : ((2 * u : ℕ) : ℝ) ≤ (k : ℝ) := by
      push_cast; linarith only [h2, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
    rw [hC₀k]; exact_mod_cast h3
  have hlll₃ := narrow_fam3_hlll hA hM ht hk_ge ha_lo ha_hi
  rw [← hC₀k] at hlll₃
  obtain ⟨ω₃, hω₃_avoid, hω₃_cost⟩ :=
    exists_family3_coloring (m_seed := m_seed) (ε := ε) F J₀ J₁ hD_pos hDF hF_hi hDJ₀ hDJ₁ hC₀a
      (show ε < 1 / 4 by linarith only [ht.hε_le]) hp₃_nn ht.hp₃_le1 hu_le_k huΔ hlll₃
  -- Step 7: Define the 2-coloring R ≤ H and obtain Ramsey contradiction
  let V₂ : Finset (Fin N) :=
    (Finset.univ.filter (fun c => ω₂ c = true)).biUnion (fun c => blockOf J₀ T c.2.1)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y =>
        J₁.Adj x y ∧
        (∀ i : Fin ℬ.length, ω₁ i = true → s(x, y) ∉ ℬ[i].E) ∧
        x ∉ V₂ ∧ y ∉ V₂ ∧
        (∀ h : s(x, y) ∈ J₁.edgeFinset, ω₃ ⟨s(x, y), h⟩ = false)
      symm := ⟨fun x y h => ⟨h.1.symm,
        fun i hi => by rw [Sym2.eq_swap]; exact h.2.1 i hi,
        h.2.2.2.1, h.2.2.1,
        fun hm => by
          have hm' : s(x, y) ∈ J₁.edgeFinset := by rwa [Sym2.eq_swap] at hm
          have hsub : (⟨s(y, x), hm⟩ : { e // e ∈ J₁.edgeFinset }) = ⟨s(x, y), hm'⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hsub]; exact h.2.2.2.2 hm'⟩⟩
      loopless := ⟨fun x h => J₁.loopless.irrefl x h.1⟩ }
  have hRH : R ≤ H := fun _ _ h => hJH (hJ₁J h.1)
  have hR_iff : ∀ x y : Fin N, R.Adj x y ↔
      J₁.Adj x y ∧
      (∀ i : Fin ℬ.length, ω₁ i = true → s(x, y) ∉ ℬ[i].E) ∧
      x ∉ V₂ ∧ y ∉ V₂ ∧
      (∀ h : s(x, y) ∈ J₁.edgeFinset, ω₃ ⟨s(x, y), h⟩ = false) := fun _ _ => Iff.rfl
  rcases hHram R hRH with hRcopy | hBcopy
  · have ⟨φG⟩ : Nonempty (G.Copy R) := hRcopy
    exact narrow_degree_red_contradiction hM ht G C₀ hC₀_prop.2.1 hC₀a hF_lo hF_hi
      J J₀ J₁ R hJ₀J hJ₁J hDJ ℬ hJpart hnodense₁ hno_bad ω₁ hω₁_avoid ω₂ hω₂_avoid
      ω₃ hω₃_avoid hR_iff φG
  · have ⟨ψG⟩ : Nonempty (G.Copy (H \ R)) := hBcopy
    exact narrow_degree_blue_contradiction hB hM ht G H J J₀ J₁ rfl hJ₀J S_bad rfl ℬ
      hℬprop hℬdisj hdeg_lo hΔG hn hloc hH_le hSbad_card ω₁ hω₁_cost ω₂ hω₂_cost
      ω₃ hω₃_cost R hR_iff ψG

/-- **Theorem 7.1 (Targets with a narrow degree range)**: parameterized by Proposition 6.2
(`hprop62`) and a local-density bound up to scale `2 ⌈d^{1/4}⌉`. For every `A, B, M ≥ 1` there
exists `d₀ ≥ 16` such that every non-empty graph `G` with `d ≤ deg(v) ≤ A d (log d)^κ` (where
`κ = 10⁻⁸`) and local density at most `B log d` satisfies `r̂(G) > M d e(G)`. -/
theorem narrow_degree_sizeRamsey_of_local_density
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
    (A B M : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → 0 < n →
        (∀ v : Fin n, d ≤ G.degree v) →
        (∀ v : Fin n, (G.degree v : ℝ) ≤ A * (d : ℝ) * (Real.log (d : ℝ)) ^ kappa7) →
        (∀ U : Finset (Fin n),
          (U.card : ℝ) ≤ 2 * (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) →
          ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ)) →
        M * (d : ℝ) * (G.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := by
  rcases hprop62 2 M B (by norm_num) hM hB with ⟨K, hK, d₁, hd₁, hprop⟩
  rcases exists_narrowThresh A B M K hA hB hM hK with ⟨d₂, hd₂, hthresh⟩
  refine ⟨max d₁ d₂, le_trans hd₁ (le_max_left _ _), ?_⟩
  intro d n G _ hd hn hdeg_lo hdeg_hi hloc
  by_contra hle
  push Not at hle
  have ht := hthresh d (le_trans (le_max_right _ _) hd)
  have hdeg_d2 : ∀ v : Fin n, (G.degree v : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) :=
    fun v => (hdeg_hi v).trans ht.hA_le_d2
  have hloc6 : ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ 2 * (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) →
      ((inducedFin G U).edgeSet.ncard : ℝ) ≤ B * Real.log (d : ℝ) * (U.card : ℝ) := by
    intro U hU
    apply hloc U
    have hceil : (Nat.ceil ((Real.log (d : ℝ)) ^ 6) : ℝ) ≤
        (Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
      exact_mod_cast Nat.ceil_mono ht.hlog6_le
    linarith
  rcases hprop d n G (le_trans (le_max_left _ _) hd) hn hdeg_lo hdeg_d2 hloc6 hle with
    ⟨k, a, 𝒞, h𝒞prop, h𝒞noniso, h𝒞card⟩
  exact narrow_degree_contradiction_core hA hB hM ht G hn hdeg_lo hdeg_hi hloc hle
    𝒞 h𝒞prop h𝒞noniso h𝒞card

end Erdos911Ws44
