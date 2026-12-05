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

public import Erdos81.Defs

/-!
# Regularity Subsampling and Counting Lemmas for WS59 (Erdős Problem 81)

This file provides reusable Szemerédi regularity primitives:
- `bipartiteGraph` and `binomial_hoeffding_subsample`: random subsampling of a regular bipartite
  pair via an elementary finite-product Hoeffding/Chernoff bound.
- `pairDensity` and `counting_lemma_subsets`: the standard graph counting lemma inside subsets of
  regular pairs.
- `counting_lemma_edge_extensions`: global homomorphism count and edge-extension concentration for
  `Fin h`-indexed graphs.
-/

@[expose] public section

namespace Ws59Regularity

open Finset SimpleGraph

/- ### Bipartite graph construction -/

/-- The bipartite simple graph on `Fin n` whose edges are precisely the pairs in `E' ⊆ U ×ˢ W`
(symmetrized), where `U` and `W` are disjoint finsets. -/
def bipartiteGraph {n : ℕ} (U W : Finset (Fin n)) (E' : Finset (Fin n × Fin n))
    (hdisj : Disjoint U W) (hE : E' ⊆ U ×ˢ W) : SimpleGraph (Fin n) where
  Adj x y := (x, y) ∈ E' ∨ (y, x) ∈ E'
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x hx ↦ by
    rcases hx with h | h <;>
    · have hm := Finset.mem_product.mp (hE h)
      exact Finset.disjoint_left.mp hdisj hm.1 hm.2⟩

instance instDecidableRelBipartiteGraph {n : ℕ} (U W : Finset (Fin n))
    (E' : Finset (Fin n × Fin n)) (hdisj : Disjoint U W) (hE : E' ⊆ U ×ˢ W) :
    DecidableRel (bipartiteGraph U W E' hdisj hE).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ E' ∨ (y, x) ∈ E'))

theorem bipartiteGraph_interedges_subset {n : ℕ} (U W : Finset (Fin n))
    (E' : Finset (Fin n × Fin n)) (hdisj : Disjoint U W) (hE : E' ⊆ U ×ˢ W)
    {S T : Finset (Fin n)} (hS : S ⊆ U) (_hT : T ⊆ W) :
    (bipartiteGraph U W E' hdisj hE).interedges S T = E' ∩ (S ×ˢ T) := by
  ext ⟨x, y⟩
  rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_inter, Finset.mem_product]
  simp only [bipartiteGraph]
  constructor
  · rintro ⟨hx, hy, h | h⟩
    · exact ⟨h, hx, hy⟩
    · have hm := Finset.mem_product.mp (hE h)
      exact (Finset.disjoint_left.mp hdisj (hS hx) hm.2).elim
  · rintro ⟨h, hx, hy⟩
    exact ⟨hx, hy, Or.inl h⟩

theorem bipartiteGraph_interedges {n : ℕ} (U W : Finset (Fin n))
    (E' : Finset (Fin n × Fin n)) (hdisj : Disjoint U W) (hE : E' ⊆ U ×ˢ W) :
    (bipartiteGraph U W E' hdisj hE).interedges U W = E' := by
  rw [bipartiteGraph_interedges_subset U W E' hdisj hE Subset.rfl Subset.rfl,
    Finset.inter_eq_left.mpr hE]

theorem bipartiteGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W : Finset (Fin n)) (E' : Finset (Fin n × Fin n))
    (hdisj : Disjoint U W) (hE' : E' ⊆ G.interedges U W) :
    bipartiteGraph U W E' hdisj (hE'.trans (Finset.filter_subset _ _)) ≤ G := by
  intro x y h
  rcases h with h | h
  · exact (G.mk_mem_interedges_iff.mp (hE' h)).2.2
  · exact G.symm.symm _ _ (G.mk_mem_interedges_iff.mp (hE' h)).2.2

/- ### Elementary exponential, sum, and binomial tail bounds -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

private lemma exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hb := Real.exp_bound ht (by norm_num : 0 < 2)
  have h1 : Real.exp t - (1 + t) ≤ (3 / 4 : ℝ) * t ^ 2 := by
    have hsum : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) = 1 + t := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    have hsub := (abs_sub_le_iff.mp hb).1
    have hrhs : |t| ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) =
        (3 / 4 : ℝ) * t ^ 2 := by
      rw [sq_abs]
      norm_num [Nat.factorial]
      ring
    linarith
  nlinarith [sq_nonneg t]

private lemma one_add_pow_le_one_add_two_mul {x : ℝ} {k : ℕ} (hx : 0 ≤ x)
    (hkx : (k : ℝ) * x ≤ 1) : (1 + x) ^ k ≤ 1 + 2 * ((k : ℝ) * x) := by
  have h1 : (1 + x) ^ k ≤ (Real.exp x) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
  rw [← Real.exp_nat_mul] at h1
  have habs : |(k : ℝ) * x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hx)]
    exact hkx
  have h2 := exp_le_one_add_add_sq habs
  have hsq : ((k : ℝ) * x) ^ 2 ≤ (k : ℝ) * x := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hx]
  linarith

private lemma one_sub_pow_ge {x : ℝ} {k : ℕ} (hx : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  have hge : (-2 : ℝ) ≤ -x := by linarith
  have hb := one_add_mul_le_pow hge k
  simpa [sub_eq_add_neg, mul_neg] using hb

private def binomWeight {α : Type*} (E : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (E.card - A.card)

private lemma binomWeight_nonneg {α : Type*} (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset α) : 0 ≤ binomWeight E p A := by
  unfold binomWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma sum_binomWeight_mul_prod {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ)
    (g : α → ℝ) :
    ∑ A ∈ E.powerset, binomWeight E p A * (∏ a ∈ A, g a) = ∏ a ∈ E, (1 - p + p * g a) := by
  induction E using Finset.induction_on with
  | empty =>
    simp [binomWeight]
  | @insert x E hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.prod_insert hx]
    · have h1 :
          ∑ A ∈ E.powerset, binomWeight (insert x E) p A * ∏ a ∈ A, g a =
            (1 - p) * ∑ A ∈ E.powerset, binomWeight E p A * ∏ a ∈ A, g a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hle : A.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        unfold binomWeight
        rw [Finset.card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]
        ring
      have h2 :
          ∑ A ∈ E.powerset, binomWeight (insert x E) p (insert x A) * ∏ a ∈ insert x A, g a =
            (p * g x) * ∑ A ∈ E.powerset, binomWeight E p A * ∏ a ∈ A, g a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
        unfold binomWeight
        rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxA,
          Nat.succ_sub_succ_eq_sub, pow_succ, Finset.prod_insert hxA]
        ring
      rw [h1, h2, ← add_mul, ih]
    · intro A hA B hB hAB
      have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h ↦ hx (Finset.mem_powerset.mp hB h)
      have := congrArg (fun s ↦ s.erase x) hAB
      simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

private lemma sum_binomWeight {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ) :
    ∑ A ∈ E.powerset, binomWeight E p A = 1 := by
  have h := sum_binomWeight_mul_prod E p (fun _ ↦ 1)
  simpa using h

private lemma sum_binomWeight_mul_exp {α : Type*} [DecidableEq α] (E F : Finset α) (hFE : F ⊆ E)
    (p t : ℝ) :
    ∑ A ∈ E.powerset, binomWeight E p A * Real.exp (t * ((A ∩ F).card : ℝ)) =
      (1 - p + p * Real.exp t) ^ F.card := by
  have h := sum_binomWeight_mul_prod E p (fun a ↦ if a ∈ F then Real.exp t else 1)
  have hlhs :
      ∑ A ∈ E.powerset, binomWeight E p A * ∏ a ∈ A, (if a ∈ F then Real.exp t else 1) =
        ∑ A ∈ E.powerset, binomWeight E p A * Real.exp (t * ((A ∩ F).card : ℝ)) := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, ← Real.exp_nat_mul, mul_comm]
  have hrhs :
      ∏ a ∈ E, (1 - p + p * if a ∈ F then Real.exp t else 1) =
        (1 - p + p * Real.exp t) ^ F.card := by
    have hrewrite :
        ∏ a ∈ E, (1 - p + p * if a ∈ F then Real.exp t else 1) =
          ∏ a ∈ E, (if a ∈ F then (1 - p + p * Real.exp t) else 1) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    rw [hrewrite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFE]
  rw [← hlhs, h, hrhs]

private lemma binom_chernoff_tail {α : Type*} [DecidableEq α] (E F : Finset α) (hFE : F ⊆ E)
    {p η M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hFM : (F.card : ℝ) ≤ M) :
    ∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ |((A ∩ F).card : ℝ) - p * (F.card : ℝ)|),
      binomWeight E p A ≤ 2 * Real.exp (-(η ^ 2 / 4) * M) := by
  have hmgf_bound : ∀ t : ℝ, |t| ≤ 1 →
      (1 - p + p * Real.exp t) ^ F.card ≤ Real.exp ((p * t + p * t ^ 2) * (F.card : ℝ)) := by
    intro t ht
    have hbase0 : 0 ≤ 1 - p + p * Real.exp t := by
      nlinarith [Real.exp_pos t]
    have hbase : 1 - p + p * Real.exp t ≤ Real.exp (p * t + p * t ^ 2) := by
      calc 1 - p + p * Real.exp t
          ≤ 1 - p + p * (1 + t + t ^ 2) := by
            gcongr
            exact exp_le_one_add_add_sq ht
        _ = (p * t + p * t ^ 2) + 1 := by ring
        _ ≤ Real.exp (p * t + p * t ^ 2) := Real.add_one_le_exp _
    calc (1 - p + p * Real.exp t) ^ F.card
        ≤ (Real.exp (p * t + p * t ^ 2)) ^ F.card := pow_le_pow_left₀ hbase0 hbase _
      _ = Real.exp ((p * t + p * t ^ 2) * (F.card : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
  set t : ℝ := η / 2
  have ht0 : 0 < t := by positivity
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht0]
    dsimp [t]
    linarith
  have hnt1 : |-t| ≤ 1 := by rwa [abs_neg]
  have hupper :
      ∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ)),
        binomWeight E p A ≤ Real.exp (-(η ^ 2 / 4) * M) := by
    set S := E.powerset.filter (fun A ↦ η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ))
    have h1 : Real.exp (t * (p * (F.card : ℝ) + η * M)) * ∑ A ∈ S, binomWeight E p A ≤
        ∑ A ∈ S, binomWeight E p A * Real.exp (t * ((A ∩ F).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hcond : η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ) := (Finset.mem_filter.mp hA).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith))
        (binomWeight_nonneg E hp0 hp1 A)
    have h2 : ∑ A ∈ S, binomWeight E p A * Real.exp (t * ((A ∩ F).card : ℝ)) ≤
        ∑ A ∈ E.powerset, binomWeight E p A * Real.exp (t * ((A ∩ F).card : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
        mul_nonneg (binomWeight_nonneg E hp0 hp1 A) (Real.exp_pos _).le
    have h3 := hmgf_bound t ht1
    rw [sum_binomWeight_mul_exp E F hFE p t] at h2
    have h4 : Real.exp (t * (p * (F.card : ℝ) + η * M)) * ∑ A ∈ S, binomWeight E p A ≤
        Real.exp ((p * t + p * t ^ 2) * (F.card : ℝ)) :=
      le_trans h1 (le_trans h2 h3)
    have h5 : ∑ A ∈ S, binomWeight E p A ≤
        Real.exp ((p * t + p * t ^ 2) * (F.card : ℝ) - t * (p * (F.card : ℝ) + η * M)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      rwa [mul_comm]
    refine le_trans h5 (Real.exp_le_exp.mpr ?_)
    have hpt : p * t ^ 2 * (F.card : ℝ) ≤ t ^ 2 * M := by
      have h1' : p * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      exact mul_le_mul h1' hFM (Nat.cast_nonneg _) (sq_nonneg t)
    have hcalc : (p * t + p * t ^ 2) * (F.card : ℝ) - t * (p * (F.card : ℝ) + η * M) =
        p * t ^ 2 * (F.card : ℝ) - t * η * M := by ring
    rw [hcalc]
    have hcalc2 : t ^ 2 * M - t * η * M = -(η ^ 2 / 4) * M := by
      dsimp [t]
      ring
    linarith
  have hlower :
      ∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ)),
        binomWeight E p A ≤ Real.exp (-(η ^ 2 / 4) * M) := by
    set S := E.powerset.filter (fun A ↦ η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ))
    have h1 : Real.exp ((-t) * (p * (F.card : ℝ)) + t * (η * M)) * ∑ A ∈ S, binomWeight E p A ≤
        ∑ A ∈ S, binomWeight E p A * Real.exp ((-t) * ((A ∩ F).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hcond : η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ) := (Finset.mem_filter.mp hA).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith))
        (binomWeight_nonneg E hp0 hp1 A)
    have h2 : ∑ A ∈ S, binomWeight E p A * Real.exp ((-t) * ((A ∩ F).card : ℝ)) ≤
        ∑ A ∈ E.powerset, binomWeight E p A * Real.exp ((-t) * ((A ∩ F).card : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
        mul_nonneg (binomWeight_nonneg E hp0 hp1 A) (Real.exp_pos _).le
    have h3 := hmgf_bound (-t) hnt1
    rw [sum_binomWeight_mul_exp E F hFE p (-t)] at h2
    have h4 : Real.exp ((-t) * (p * (F.card : ℝ)) + t * (η * M)) * ∑ A ∈ S, binomWeight E p A ≤
        Real.exp ((p * (-t) + p * (-t) ^ 2) * (F.card : ℝ)) :=
      le_trans h1 (le_trans h2 h3)
    have h5 : ∑ A ∈ S, binomWeight E p A ≤
        Real.exp ((p * (-t) + p * (-t) ^ 2) * (F.card : ℝ) -
          ((-t) * (p * (F.card : ℝ)) + t * (η * M))) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      rwa [mul_comm]
    refine le_trans h5 (Real.exp_le_exp.mpr ?_)
    have hpt : p * t ^ 2 * (F.card : ℝ) ≤ t ^ 2 * M := by
      have h1' : p * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      exact mul_le_mul h1' hFM (Nat.cast_nonneg _) (sq_nonneg t)
    have hcalc :
        (p * (-t) + p * (-t) ^ 2) * (F.card : ℝ) - ((-t) * (p * (F.card : ℝ)) + t * (η * M)) =
          p * t ^ 2 * (F.card : ℝ) - t * η * M := by ring
    rw [hcalc]
    have hcalc2 : t ^ 2 * M - t * η * M = -(η ^ 2 / 4) * M := by
      dsimp [t]
      ring
    linarith
  have hsub :
      E.powerset.filter (fun A ↦ η * M ≤ |((A ∩ F).card : ℝ) - p * (F.card : ℝ)|) ⊆
        E.powerset.filter (fun A ↦ η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ)) ∪
        E.powerset.filter (fun A ↦ η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ)) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hA.2 with h | h
    · exact Or.inl ⟨hA.1, h⟩
    · exact Or.inr ⟨hA.1, by linarith⟩
  calc ∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ |((A ∩ F).card : ℝ) - p * (F.card : ℝ)|),
        binomWeight E p A
      ≤ ∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ)) ∪
          E.powerset.filter (fun A ↦ η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ)),
          binomWeight E p A :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦ binomWeight_nonneg E hp0 hp1 A
    _ ≤ (∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ ((A ∩ F).card : ℝ) - p * (F.card : ℝ)),
          binomWeight E p A) +
        (∑ A ∈ E.powerset.filter (fun A ↦ η * M ≤ p * (F.card : ℝ) - ((A ∩ F).card : ℝ)),
          binomWeight E p A) :=
        sum_union_le_of_nonneg (binomWeight_nonneg E hp0 hp1)
    _ ≤ Real.exp (-(η ^ 2 / 4) * M) + Real.exp (-(η ^ 2 / 4) * M) := add_le_add hupper hlower
    _ = 2 * Real.exp (-(η ^ 2 / 4) * M) := by ring

/- ### Random subsampling of a regular pair -/

theorem binomial_hoeffding_subsample {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) :
    ∃ m₀ : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      {U W : Finset (Fin n)} {m : ℕ}, U.card = m → W.card = m →
      ∀ (hdisj : Disjoint U W), m₀ ≤ m →
      G.IsUniform ε₀ U W → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∃ (E' : Finset (Fin n × Fin n)) (hE' : E' ⊆ G.interedges U W),
        let H := bipartiteGraph U W E' hdisj (hE'.trans (Finset.filter_subset _ _))
        H ≤ G ∧
        H.IsUniform (2 * ε₀) U W ∧
        |(H.edgeDensity U W : ℝ) - p * (G.edgeDensity U W : ℝ)| < ε₀ := by
  classical
  refine ⟨Nat.ceil (128 / ε₀ ^ 4) + 1, ?_⟩
  intro n G _ U W m hU hW hdisj hm hreg p hp0 hp1
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : 128 / ε₀ ^ 4 < (m : ℝ) := by
    have h1 : (Nat.ceil (128 / ε₀ ^ 4) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  set E : Finset (Fin n × Fin n) := G.interedges U W
  set pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((U.powerset ×ˢ W.powerset).filter
      (fun ST ↦ (m : ℝ) * (2 * ε₀) ≤ (ST.1.card : ℝ) ∧ (m : ℝ) * (2 * ε₀) ≤ (ST.2.card : ℝ))) ∪
      {(U, W)}
  let badFor (ST : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
    E.powerset.filter (fun A ↦
      (ε₀ / 2) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) ≤
        |((A ∩ G.interedges ST.1 ST.2).card : ℝ) - p * ((G.interedges ST.1 ST.2).card : ℝ)|)
  set badAll : Finset (Finset (Fin n × Fin n)) := pairs.biUnion badFor
  have hbad_lt_one : ∑ A ∈ badAll, binomWeight E p A < 1 := by
    have h1 : ∑ A ∈ badAll, binomWeight E p A ≤
        ∑ ST ∈ pairs, ∑ A ∈ badFor ST, binomWeight E p A :=
      sum_biUnion_le_of_nonneg (binomWeight_nonneg E hp0 hp1)
    have h2 : ∀ ST ∈ pairs,
        ∑ A ∈ badFor ST, binomWeight E p A ≤ 2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2) := by
      intro ST hST
      have hSU : ST.1 ⊆ U := by
        rcases Finset.mem_union.mp hST with h | h
        · exact Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
        · rw [Finset.mem_singleton.mp h]
      have hTW : ST.2 ⊆ W := by
        rcases Finset.mem_union.mp hST with h | h
        · exact Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
        · rw [Finset.mem_singleton.mp h]
      have hFE : G.interedges ST.1 ST.2 ⊆ E := G.interedges_mono hSU hTW
      have hFM : ((G.interedges ST.1 ST.2).card : ℝ) ≤ (ST.1.card : ℝ) * (ST.2.card : ℝ) := by
        exact_mod_cast G.card_interedges_le_mul ST.1 ST.2
      have htail := binom_chernoff_tail E (G.interedges ST.1 ST.2) hFE hp0 hp1
        (by linarith : (0 : ℝ) < ε₀ / 2) (by linarith : ε₀ / 2 ≤ 1) hFM
      have hM_ge : ε₀ ^ 2 * (m : ℝ) ^ 2 ≤ (ST.1.card : ℝ) * (ST.2.card : ℝ) := by
        rcases Finset.mem_union.mp hST with h | h
        · obtain ⟨hS, hT⟩ := (Finset.mem_filter.mp h).2
          have hmul : ((m : ℝ) * (2 * ε₀)) * ((m : ℝ) * (2 * ε₀)) ≤
              (ST.1.card : ℝ) * (ST.2.card : ℝ) :=
            mul_le_mul hS hT (by positivity) (Nat.cast_nonneg _)
          nlinarith [sq_nonneg ε₀, sq_nonneg (m : ℝ)]
        · rw [Finset.mem_singleton.mp h, hU, hW, ← sq]
          have hε2 : ε₀ ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (m : ℝ)]
      have hexp : -((ε₀ / 2) ^ 2 / 4) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) ≤
          -(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2 := by
        have hcoef : (ε₀ / 2) ^ 2 / 4 = ε₀ ^ 2 / 16 := by ring
        rw [hcoef]
        nlinarith [sq_nonneg ε₀]
      exact le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
    have h3 : ∑ ST ∈ pairs, ∑ A ∈ badFor ST, binomWeight E p A ≤
        (pairs.card : ℝ) * (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) := by
      calc ∑ ST ∈ pairs, ∑ A ∈ badFor ST, binomWeight E p A
          ≤ ∑ _ST ∈ pairs, (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) :=
            Finset.sum_le_sum h2
        _ = (pairs.card : ℝ) * (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) := by
            simp
    have hpairs_card : (pairs.card : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
      have hc1 : pairs.card ≤ (U.powerset ×ˢ W.powerset).card + 1 := by
        calc pairs.card
            ≤ ((U.powerset ×ˢ W.powerset).filter _).card + ({(U, W)} : Finset _).card :=
              Finset.card_union_le _ _
          _ = ((U.powerset ×ˢ W.powerset).filter _).card + 1 := by rw [Finset.card_singleton]
          _ ≤ (U.powerset ×ˢ W.powerset).card + 1 :=
              Nat.add_le_add_right (Finset.card_filter_le _ _) 1
      have hc2 : (U.powerset ×ˢ W.powerset).card = 4 ^ m := by
        rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, hU, hW,
          ← mul_pow]
        norm_num
      have hc3 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      have hc4 : pairs.card ≤ 2 * 4 ^ m := by omega
      exact_mod_cast hc4
    have h4_le_exp : (4 : ℝ) ≤ Real.exp 4 := by
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hpow_le : (4 : ℝ) ^ m ≤ Real.exp (4 * (m : ℝ)) := by
      calc (4 : ℝ) ^ m
          ≤ (Real.exp 4) ^ m := pow_le_pow_left₀ (by norm_num) h4_le_exp m
        _ = Real.exp (4 * (m : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have h4 : (pairs.card : ℝ) * (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) ≤
        Real.exp (4 + 4 * (m : ℝ) - (ε₀ ^ 4 / 16) * (m : ℝ) ^ 2) := by
      calc (pairs.card : ℝ) * (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2))
          ≤ (2 * (4 : ℝ) ^ m) * (2 * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) := by
            gcongr
        _ = 4 * ((4 : ℝ) ^ m * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) := by ring
        _ ≤ Real.exp 4 * (Real.exp (4 * (m : ℝ)) * Real.exp (-(ε₀ ^ 4 / 16) * (m : ℝ) ^ 2)) := by
            gcongr
        _ = Real.exp (4 + 4 * (m : ℝ) - (ε₀ ^ 4 / 16) * (m : ℝ) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
    have hneg : 4 + 4 * (m : ℝ) - (ε₀ ^ 4 / 16) * (m : ℝ) ^ 2 < 0 := by
      have hε4 : 0 < ε₀ ^ 4 := by positivity
      have h128 : 128 < (m : ℝ) * ε₀ ^ 4 := (div_lt_iff₀ hε4).mp hm_gt
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    calc ∑ A ∈ badAll, binomWeight E p A
        ≤ Real.exp (4 + 4 * (m : ℝ) - (ε₀ ^ 4 / 16) * (m : ℝ) ^ 2) :=
          le_trans h1 (le_trans h3 h4)
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
      _ = 1 := Real.exp_zero
  have hexists : ∃ E' ∈ E.powerset, E' ∉ badAll := by
    by_contra h
    push Not at h
    have hsub : E.powerset ⊆ badAll := fun A hA ↦ h A hA
    have h1 : (1 : ℝ) ≤ ∑ A ∈ badAll, binomWeight E p A := by
      rw [← sum_binomWeight E p]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦
        binomWeight_nonneg E hp0 hp1 A
    linarith
  rcases hexists with ⟨E', hE'pow, hE'good⟩
  have hE' : E' ⊆ E := Finset.mem_powerset.mp hE'pow
  refine ⟨E', hE', ?_⟩
  dsimp only
  set H := bipartiteGraph U W E' hdisj (hE'.trans (Finset.filter_subset _ _))
  have hgood_pair : ∀ ST ∈ pairs,
      |((E' ∩ G.interedges ST.1 ST.2).card : ℝ) - p * ((G.interedges ST.1 ST.2).card : ℝ)| <
        (ε₀ / 2) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) := by
    intro ST hST
    by_contra hge
    push Not at hge
    exact hE'good (Finset.mem_biUnion.mpr ⟨ST, hST, Finset.mem_filter.mpr ⟨hE'pow, hge⟩⟩)
  have hdens_close : ∀ S T : Finset (Fin n), S ⊆ U → T ⊆ W →
      (S, T) ∈ pairs → (0 : ℝ) < (S.card : ℝ) * (T.card : ℝ) →
      |(H.edgeDensity S T : ℝ) - p * (G.edgeDensity S T : ℝ)| < ε₀ / 2 := by
    intro S T hSU hTW hmem hpos
    have hH_inter : H.interedges S T = E' ∩ G.interedges S T := by
      rw [bipartiteGraph_interedges_subset U W E' hdisj _ hSU hTW]
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, SimpleGraph.mk_mem_interedges_iff]
      constructor
      · rintro ⟨he, hx, hy⟩
        exact ⟨he, hx, hy, (G.mk_mem_interedges_iff.mp (hE' he)).2.2⟩
      · rintro ⟨he, hx, hy, _⟩
        exact ⟨he, hx, hy⟩
    have hlt := hgood_pair (S, T) hmem
    have hH_eq : (H.edgeDensity S T : ℝ) =
        ((E' ∩ G.interedges S T).card : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) := by
      rw [SimpleGraph.edgeDensity_def, hH_inter]
      push_cast
      rfl
    have hG_eq : (G.edgeDensity S T : ℝ) =
        ((G.interedges S T).card : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rfl
    rw [hH_eq, hG_eq, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    exact hlt
  have hUW_close : |(H.edgeDensity U W : ℝ) - p * (G.edgeDensity U W : ℝ)| < ε₀ / 2 := by
    refine hdens_close U W Subset.rfl Subset.rfl ?_ ?_
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [hU, hW]
      positivity
  refine ⟨bipartiteGraph_le G U W E' hdisj hE', ?_, by linarith⟩
  intro S hSU T hTW hScard hTcard
  rw [hU] at hScard
  rw [hW] at hTcard
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hScard
  have hTpos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hTcard
  have hST_mem : (S, T) ∈ pairs := by
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hScard, hTcard⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSU, Finset.mem_powerset.mpr hTW⟩
  have hST_close := hdens_close S T hSU hTW hST_mem (mul_pos hSpos hTpos)
  have hG_unif : |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| < ε₀ := by
    refine hreg hSU hTW ?_ ?_
    · rw [hU]; linarith
    · rw [hW]; linarith
  have hp_unif : |p * (G.edgeDensity S T : ℝ) - p * (G.edgeDensity U W : ℝ)| < ε₀ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hp0]
    calc p * |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)|
        ≤ 1 * |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| :=
          mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ = |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| := one_mul _
      _ < ε₀ := hG_unif
  have htri :
      |(H.edgeDensity S T : ℝ) - (H.edgeDensity U W : ℝ)| ≤
        |(H.edgeDensity S T : ℝ) - p * (G.edgeDensity S T : ℝ)| +
        |p * (G.edgeDensity S T : ℝ) - p * (G.edgeDensity U W : ℝ)| +
        |(H.edgeDensity U W : ℝ) - p * (G.edgeDensity U W : ℝ)| := by
    have h1 := abs_sub_le (H.edgeDensity S T : ℝ) (p * (G.edgeDensity S T : ℝ))
      (H.edgeDensity U W : ℝ)
    have h2 := abs_sub_le (p * (G.edgeDensity S T : ℝ)) (p * (G.edgeDensity U W : ℝ))
      (H.edgeDensity U W : ℝ)
    rw [abs_sub_comm (p * (G.edgeDensity U W : ℝ)) (H.edgeDensity U W : ℝ)] at h2
    linarith
  linarith

/- ### Pair density, product scaling, and bad-vertex degree bounds -/

/-- The edge density of `G` between the parts `U a` and `U b` indexed by an unordered pair
`e = s(a, b) : Sym2 V`. -/
noncomputable def pairDensity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Type*} (U : V → Finset (Fin n)) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (G.edgeDensity (U a) (U b) : ℝ),
    fun a b ↦ by simp [SimpleGraph.edgeDensity_comm]⟩ e

@[simp]
private lemma pairDensity_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Type*} (U : V → Finset (Fin n)) (a b : V) :
    pairDensity G U s(a, b) = (G.edgeDensity (U a) (U b) : ℝ) :=
  rfl

private lemma prod_scaled_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Finset ι) {f g d : ι → ℝ} {d₀ ε : ℝ}
    (hd₀ : 0 < d₀) (hε : 0 < ε) (hεd : ε ≤ d₀ / 2)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hd_ge : ∀ i ∈ N, d₀ ≤ d i)
    (hN_eq : ∀ i, i ∉ N → f i = g i)
    (hN_bd : ∀ i ∈ N, (d i - ε) * g i ≤ f i ∧ f i ≤ (d i + ε) * g i) :
    (1 - ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i : ι, g i) ≤ ∏ i : ι, f i ∧
    (∏ i : ι, f i) ≤ (1 + ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i : ι, g i) := by
  have h1sub_nonneg : 0 ≤ 1 - ε / d₀ := by
    have : ε / d₀ ≤ 1 / 2 := (div_le_iff₀ hd₀).mpr (by linarith)
    linarith
  have hsplit_f : ∏ i : ι, f i = (∏ i ∈ N, f i) * (∏ i ∈ Finset.univ \ N, f i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsplit_g : ∏ i : ι, g i = (∏ i ∈ N, g i) * (∏ i ∈ Finset.univ \ N, g i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hrest : ∏ i ∈ Finset.univ \ N, f i = ∏ i ∈ Finset.univ \ N, g i :=
    Finset.prod_congr rfl fun i hi ↦ hN_eq i (Finset.mem_sdiff.mp hi).2
  have hrest0 : 0 ≤ ∏ i ∈ Finset.univ \ N, g i := Finset.prod_nonneg fun i _ ↦ hg0 i
  constructor
  · have hN_low : ∏ i ∈ N, ((1 - ε / d₀) * d i * g i) ≤ ∏ i ∈ N, f i := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i hi
        exact mul_nonneg (mul_nonneg h1sub_nonneg (le_trans hd₀.le (hd_ge i hi))) (hg0 i)
      · intro i hi
        have hdi : d₀ ≤ d i := hd_ge i hi
        have hcoef : (1 - ε / d₀) * d i ≤ d i - ε := by
          have hε_le : ε ≤ (ε / d₀) * d i := by
            calc ε = (ε / d₀) * d₀ := by field_simp
              _ ≤ (ε / d₀) * d i := by gcongr
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hcoef (hg0 i)) (hN_bd i hi).1
    have hexp : ∏ i ∈ N, ((1 - ε / d₀) * d i * g i) =
        (1 - ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i ∈ N, g i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hsplit_f, hsplit_g, hrest]
    calc (1 - ε / d₀) ^ N.card * (∏ i ∈ N, d i) *
          ((∏ i ∈ N, g i) * (∏ i ∈ Finset.univ \ N, g i))
        = ((1 - ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i ∈ N, g i)) *
            (∏ i ∈ Finset.univ \ N, g i) := by ring
      _ ≤ (∏ i ∈ N, f i) * (∏ i ∈ Finset.univ \ N, g i) := by
          rw [← hexp]
          exact mul_le_mul_of_nonneg_right hN_low hrest0
  · have hN_high : ∏ i ∈ N, f i ≤ ∏ i ∈ N, ((1 + ε / d₀) * d i * g i) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ hf0 i) ?_
      intro i hi
      have hdi : d₀ ≤ d i := hd_ge i hi
      have hcoef : d i + ε ≤ (1 + ε / d₀) * d i := by
        have hε_le : ε ≤ (ε / d₀) * d i := by
          calc ε = (ε / d₀) * d₀ := by field_simp
            _ ≤ (ε / d₀) * d i := by gcongr
        linarith
      exact le_trans (hN_bd i hi).2 (mul_le_mul_of_nonneg_right hcoef (hg0 i))
    have hexp : ∏ i ∈ N, ((1 + ε / d₀) * d i * g i) =
        (1 + ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i ∈ N, g i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hsplit_f, hsplit_g, hrest]
    calc (∏ i ∈ N, f i) * (∏ i ∈ Finset.univ \ N, g i)
        ≤ ((1 + ε / d₀) ^ N.card * (∏ i ∈ N, d i) * (∏ i ∈ N, g i)) *
            (∏ i ∈ Finset.univ \ N, g i) := by
          rw [← hexp]
          exact mul_le_mul_of_nonneg_right hN_high hrest0
      _ = (1 + ε / d₀) ^ N.card * (∏ i ∈ N, d i) *
            ((∏ i ∈ N, g i) * (∏ i ∈ Finset.univ \ N, g i)) := by ring

private lemma card_interedges_eq_sum_inter_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S T : Finset (Fin n)) :
    (G.interedges S T).card = ∑ x ∈ S, (T ∩ G.neighborFinset x).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) ?_ ?_ ?_
  · intro ⟨x, y⟩ h
    rcases G.mk_mem_interedges_iff.mp h with ⟨hx, hy, hadj⟩
    exact Finset.mem_sigma.mpr ⟨hx, Finset.mem_inter.mpr ⟨hy, (G.mem_neighborFinset x y).mpr hadj⟩⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨x, y⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hx, hy⟩
    rcases Finset.mem_inter.mp hy with ⟨hyT, hyn⟩
    exact ⟨(x, y), G.mk_mem_interedges_iff.mpr ⟨hx, hyT, (G.mem_neighborFinset x y).mp hyn⟩, rfl⟩

private noncomputable def badVertices {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) (U₁ U₂ T : Finset (Fin n)) : Finset (Fin n) :=
  U₁.filter (fun x ↦
    ((T ∩ G.neighborFinset x).card : ℝ) < ((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ) ∨
    ((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ) < ((T ∩ G.neighborFinset x).card : ℝ))

private lemma card_badVertices_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} {U₁ U₂ T : Finset (Fin n)} (hreg : G.IsUniform ε U₁ U₂)
    (hTU : T ⊆ U₂) (hT : (U₂.card : ℝ) * ε ≤ (T.card : ℝ)) :
    ((badVertices G ε U₁ U₂ T).card : ℝ) ≤ 2 * ε * (U₁.card : ℝ) := by
  have hε : 0 < ε := hreg.pos
  set Blow := U₁.filter (fun x ↦
    ((T ∩ G.neighborFinset x).card : ℝ) < ((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ))
  set Bhigh := U₁.filter (fun x ↦
    ((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ) < ((T ∩ G.neighborFinset x).card : ℝ))
  have hBlow : (Blow.card : ℝ) ≤ ε * (U₁.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hB_ge : (U₁.card : ℝ) * ε ≤ (Blow.card : ℝ) := by linarith
    have hB_pos : (0 : ℝ) < (Blow.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hε.le (Nat.cast_nonneg _)) hgt
    have hB_ne : Blow.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_pos)
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
      have hU2_pos : (0 : ℝ) < (U₂.card : ℝ) := by
        by_contra h0
        push Not at h0
        have hU2_zero : U₂.card = 0 := Nat.le_zero.mp (by exact_mod_cast h0)
        have hT_zero : T.card = 0 := Nat.le_zero.mp (hU2_zero ▸ Finset.card_le_card hTU)
        rcases hB_ne with ⟨x, hx⟩
        have hlt := (Finset.mem_filter.mp hx).2
        rw [hT_zero] at hlt
        simp only [Nat.cast_zero, mul_zero] at hlt
        have hnn : (0 : ℝ) ≤ ((T ∩ G.neighborFinset x).card : ℝ) := Nat.cast_nonneg _
        linarith
      exact lt_of_lt_of_le (mul_pos hU2_pos hε) hT
    have hsum_lt :
        ((G.interedges Blow T).card : ℝ) <
          (Blow.card : ℝ) * (((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ)) := by
      rw [card_interedges_eq_sum_inter_neighborFinset, Nat.cast_sum]
      calc ∑ x ∈ Blow, ((T ∩ G.neighborFinset x).card : ℝ)
          < ∑ _x ∈ Blow, (((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hB_ne fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = (Blow.card : ℝ) * (((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ)) := by simp
    have hdens_lt : (G.edgeDensity Blow T : ℝ) < (G.edgeDensity U₁ U₂ : ℝ) - ε := by
      rw [SimpleGraph.edgeDensity_def G Blow T]
      push_cast
      rw [div_lt_iff₀ (mul_pos hB_pos hT_pos)]
      linarith
    have hunif := hreg (Finset.filter_subset _ _) hTU hB_ge hT
    have habs : ε < |(G.edgeDensity Blow T : ℝ) - (G.edgeDensity U₁ U₂ : ℝ)| := by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    linarith
  have hBhigh : (Bhigh.card : ℝ) ≤ ε * (U₁.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hB_ge : (U₁.card : ℝ) * ε ≤ (Bhigh.card : ℝ) := by linarith
    have hB_pos : (0 : ℝ) < (Bhigh.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hε.le (Nat.cast_nonneg _)) hgt
    have hB_ne : Bhigh.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_pos)
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
      by_contra h0
      push Not at h0
      have hT_zero : T.card = 0 := Nat.le_zero.mp (by exact_mod_cast h0)
      have hT_emp : T = ∅ := Finset.card_eq_zero.mp hT_zero
      rcases hB_ne with ⟨x, hx⟩
      have hlt := (Finset.mem_filter.mp hx).2
      rw [hT_emp] at hlt
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, lt_self_iff_false]
        at hlt
    have hsum_gt :
        (Bhigh.card : ℝ) * (((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ)) <
          ((G.interedges Bhigh T).card : ℝ) := by
      rw [card_interedges_eq_sum_inter_neighborFinset, Nat.cast_sum]
      calc (Bhigh.card : ℝ) * (((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ))
          = ∑ _x ∈ Bhigh, (((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ)) := by simp
        _ < ∑ x ∈ Bhigh, ((T ∩ G.neighborFinset x).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hB_ne fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hdens_gt : (G.edgeDensity U₁ U₂ : ℝ) + ε < (G.edgeDensity Bhigh T : ℝ) := by
      rw [SimpleGraph.edgeDensity_def G Bhigh T]
      push_cast
      rw [lt_div_iff₀ (mul_pos hB_pos hT_pos)]
      linarith
    have hunif := hreg (Finset.filter_subset _ _) hTU hB_ge hT
    have habs : ε < |(G.edgeDensity Bhigh T : ℝ) - (G.edgeDensity U₁ U₂ : ℝ)| :=
      lt_of_lt_of_le (by linarith) (le_abs_self _)
    linarith
  have hsub : badVertices G ε U₁ U₂ T ⊆ Blow ∪ Bhigh := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxU, h | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxU, h⟩)
  have hcard : (badVertices G ε U₁ U₂ T).card ≤ Blow.card + Bhigh.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le Blow Bhigh)
  have hcardR : ((badVertices G ε U₁ U₂ T).card : ℝ) ≤ (Blow.card : ℝ) + (Bhigh.card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma mem_not_badVertices_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} {U₁ U₂ T : Finset (Fin n)} {x : Fin n} (hx : x ∈ U₁)
    (hnot : x ∉ badVertices G ε U₁ U₂ T) :
    ((G.edgeDensity U₁ U₂ : ℝ) - ε) * (T.card : ℝ) ≤ ((T ∩ G.neighborFinset x).card : ℝ) ∧
    ((T ∩ G.neighborFinset x).card : ℝ) ≤ ((G.edgeDensity U₁ U₂ : ℝ) + ε) * (T.card : ℝ) := by
  simp only [badVertices, Finset.mem_filter, not_and, not_or, not_lt] at hnot
  exact hnot hx

private instance instDecidableRelComap {α β : Type*} (G : SimpleGraph β) [DecidableRel G.Adj]
    (f : α → β) : DecidableRel (G.comap f).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj (f a) (f b)))

/- ### Counting lemma inside subsets -/

private theorem counting_lemma_subsets_aux :
    ∀ (k : ℕ), ∀ {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = k →
      ∀ (J : SimpleGraph V) [DecidableRel J.Adj]
        {α d₀ δ : ℝ}, 0 < α → 0 < d₀ → 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (m : ℕ), 1 ≤ m → ∀ (U W : V → Finset (Fin n)),
          (∀ a, (U a).card = m) →
          (∀ a, W a ⊆ U a) →
          (∀ a, α * (m : ℝ) ≤ ((W a).card : ℝ)) →
          (∀ a b, J.Adj a b →
            G.IsUniform ε (U a) (U b) ∧ d₀ ≤ (G.edgeDensity (U a) (U b) : ℝ)) →
          let D : ℝ := ∏ e ∈ J.edgeFinset, pairDensity G U e
          let P : ℝ := ∏ a : V, ((W a).card : ℝ)
          let homs : Finset (V → Fin n) :=
            (Fintype.piFinset W).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
          (1 - δ) * D * P ≤ (homs.card : ℝ) ∧ (homs.card : ℝ) ≤ (1 + δ) * D * P := by
  intro k
  induction k with
  | zero =>
    intro V _ _ hcard J _ α d₀ δ hα hd₀ hδ
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨1, zero_lt_one, ?_⟩
    intro n G _ m hm U W hU hWU hW hreg
    dsimp only
    have hJempty : J.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ a b => exact isEmptyElim a
    have hD : (∏ e ∈ J.edgeFinset, pairDensity G U e) = 1 := by simp [hJempty]
    have hP : (∏ a : V, ((W a).card : ℝ)) = 1 := by simp
    have hhoms :
        ((Fintype.piFinset W).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))).card = 1 := by
      have hfilt :
          (Fintype.piFinset W).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b)) =
            Fintype.piFinset W := by
        refine Finset.filter_true_of_mem fun f _ a ↦ isEmptyElim a
      rw [hfilt, Fintype.card_piFinset]
      simp
    rw [hD, hP, hhoms]
    norm_num
    exact hδ.le
  | succ k' ih =>
    intro V _ _ hcard J _ α d₀ δ hα hd₀ hδ
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v₀ : V := Classical.arbitrary V
    have hcard' : Fintype.card { a : V // a ≠ v₀ } = k' := by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    set δ₁ : ℝ := min δ 1 / 4
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₁_le1 : δ₁ ≤ 1 / 4 := by
      have := min_le_right δ 1
      dsimp [δ₁]
      linarith only [this]
    have h4δ₁_le : 4 * δ₁ ≤ δ := by
      have := min_le_left δ 1
      dsimp [δ₁]
      linarith only [this]
    set α' : ℝ := min α (d₀ * α / 2)
    have hα'_pos : 0 < α' := lt_min hα (by positivity)
    obtain ⟨ε_ih, hε_ih_pos, h_ih⟩ :=
      ih hcard' (J.comap (Subtype.val : { a : V // a ≠ v₀ } → V)) hα'_pos hd₀ hδ₁_pos
    set c₁ : ℝ := (k' : ℝ) + 1
    have hc₁_pos : 0 < c₁ := by positivity
    set edPow : ℝ := d₀ ^ J.edgeFinset.card
    have hedPow_pos : 0 < edPow := pow_pos hd₀ _
    set ε : ℝ :=
      min ε_ih (min α (min (d₀ / 2)
        (min (d₀ * δ₁ / (4 * c₁))
          (min (α * δ₁ / (2 * c₁))
            (α * edPow * δ₁ / (2 * c₁))))))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le_ih : ε ≤ ε_ih := min_le_left _ _
    have hε_le_α : ε ≤ α := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_d2 : ε ≤ d₀ / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_d : ε ≤ d₀ * δ₁ / (4 * c₁) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hε_a : ε ≤ α * δ₁ / (2 * c₁) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hε_ae : ε ≤ α * edPow * δ₁ / (2 * c₁) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    refine ⟨ε, hε_pos, ?_⟩
    intro n G _ m hm U W hU hWU hW hreg
    dsimp only
    let J' : SimpleGraph { a : V // a ≠ v₀ } := J.comap Subtype.val
    set D : ℝ := ∏ e ∈ J.edgeFinset, pairDensity G U e
    set P : ℝ := ∏ a : V, ((W a).card : ℝ)
    set homs : Finset (V → Fin n) :=
      (Fintype.piFinset W).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
    set N : Finset { a : V // a ≠ v₀ } := Finset.univ.filter (fun a ↦ J.Adj v₀ a.1)
    have hN_card_le : (N.card : ℝ) ≤ (k' : ℝ) := by
      have : N.card ≤ Fintype.card { a : V // a ≠ v₀ } := Finset.card_le_univ N
      rw [hcard'] at this
      exact_mod_cast this
    set D' : ℝ := ∏ e ∈ J'.edgeFinset, pairDensity G (U ∘ Subtype.val) e
    set D_inc : ℝ := ∏ a ∈ N, (G.edgeDensity (U v₀) (U a.1) : ℝ)
    have hD_eq : D = D_inc * D' := by
      set e_inc : Finset (Sym2 V) := N.image (fun a ↦ s(v₀, a.1))
      set e_rem : Finset (Sym2 V) := J'.edgeFinset.image (Sym2.map Subtype.val)
      have hdisj : Disjoint e_inc e_rem := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨e', _, he'⟩
        have hv0 : v₀ ∈ Sym2.map Subtype.val e' := by
          rw [he']
          exact Sym2.mem_mk_left v₀ a.1
        rcases Sym2.mem_map.mp hv0 with ⟨b, _, hb⟩
        exact b.2 hb
      have hunion : J.edgeFinset = e_inc ∪ e_rem := by
        ext e
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y =>
          constructor
          · intro hxy
            by_cases hx : x = v₀
            · subst x
              have hy : y ≠ v₀ := (J.ne_of_adj hxy).symm
              refine Or.inl (Finset.mem_image.mpr ⟨⟨y, hy⟩, ?_, rfl⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
            · by_cases hy : y = v₀
              · subst y
                refine Or.inl (Finset.mem_image.mpr ⟨⟨x, hx⟩, ?_, Sym2.eq_swap⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.symm.symm _ _ hxy⟩
              · refine Or.inr (Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩)
                exact SimpleGraph.mem_edgeFinset.mpr hxy
          · rintro (h | h)
            · rcases Finset.mem_image.mp h with ⟨a, ha, hea⟩
              rw [← hea]
              exact (Finset.mem_filter.mp ha).2
            · rcases Finset.mem_image.mp h with ⟨e', he', hea⟩
              rw [← hea]
              induction e' using Sym2.ind with
              | _ a b =>
                change J.Adj a.1 b.1
                exact SimpleGraph.mem_edgeFinset.mp he'
      have hprod_inc : ∏ e ∈ e_inc, pairDensity G U e = D_inc := by
        rw [Finset.prod_image]
        · rfl
        · intro a _ b _ hab
          rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact Subtype.ext h
          · exact (b.2 h.symm).elim
      have hprod_rem : ∏ e ∈ e_rem, pairDensity G U e = D' := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun e' _ ↦ ?_
          induction e' using Sym2.ind with
          | _ a b => rfl
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Subtype.val_injective h
      dsimp [D]
      rw [hunion, Finset.prod_union hdisj, hprod_inc, hprod_rem]
    set P' : ℝ := ∏ a : { a : V // a ≠ v₀ }, ((W a.1).card : ℝ)
    have hP_eq : P = ((W v₀).card : ℝ) * P' := by
      dsimp [P, P']
      rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ((W a).card : ℝ)) (Finset.mem_univ v₀)]
      congr 1
      refine Finset.prod_bij (fun a ha ↦ (⟨a, (Finset.mem_erase.mp ha).1⟩ : { a : V // a ≠ v₀ }))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hD_nonneg : 0 ≤ D := by
      refine Finset.prod_nonneg fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => rw [pairDensity_mk]; exact_mod_cast G.edgeDensity_nonneg (U a) (U b)
    have hD'_nonneg : 0 ≤ D' := by
      refine Finset.prod_nonneg fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => rw [pairDensity_mk]; exact_mod_cast G.edgeDensity_nonneg (U a.1) (U b.1)
    have hP'_nonneg : 0 ≤ P' := Finset.prod_nonneg fun a _ ↦ Nat.cast_nonneg _
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun a _ ↦ Nat.cast_nonneg _
    have hD_ge_pow : edPow ≤ D := by
      dsimp [edPow, D]
      have hconst : d₀ ^ J.edgeFinset.card = ∏ _e ∈ J.edgeFinset, d₀ := by simp
      rw [hconst]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hd₀.le) fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [pairDensity_mk]
        exact (hreg a b (SimpleGraph.mem_edgeFinset.mp he)).2
    -- Decompose homs by x = f v₀ ∈ W v₀
    let W' (x : Fin n) : { a : V // a ≠ v₀ } → Finset (Fin n) :=
      fun a ↦ if J.Adj v₀ a.1 then W a.1 ∩ G.neighborFinset x else W a.1
    let homs_x (x : Fin n) : Finset ({ a : V // a ≠ v₀ } → Fin n) :=
      (Fintype.piFinset (W' x)).filter (fun g ↦ ∀ a b, J'.Adj a b → G.Adj (g a) (g b))
    have hhoms_sum : homs.card = ∑ x ∈ W v₀, (homs_x x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ ↦ ⟨f v₀, fun a ↦ f a.1⟩) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfpi, hfadj⟩
        have hfW : ∀ v, f v ∈ W v := Fintype.mem_piFinset.mp hfpi
        refine Finset.mem_sigma.mpr ⟨hfW v₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · refine Fintype.mem_piFinset.mpr fun a ↦ ?_
          dsimp [W']
          split_ifs with hadj
          · exact Finset.mem_inter.mpr ⟨hfW a.1, (G.mem_neighborFinset _ _).mpr (hfadj v₀ a.1 hadj)⟩
          · exact hfW a.1
        · intro a b hab
          exact hfadj a.1 b.1 hab
      · intro f₁ _ f₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        funext v
        by_cases hv : v = v₀
        · subst v; exact h.1
        · exact congrFun h.2 ⟨v, hv⟩
      · intro ⟨x, g⟩ hxg
        rcases Finset.mem_sigma.mp hxg with ⟨hx, hg⟩
        rcases Finset.mem_filter.mp hg with ⟨hgpi, hgadj⟩
        have hgW : ∀ a, g a ∈ W' x a := Fintype.mem_piFinset.mp hgpi
        let f : V → Fin n := fun v ↦ if hv : v = v₀ then x else g ⟨v, hv⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun v ↦ ?_
          dsimp [f]
          split_ifs with hv
          · subst v; exact hx
          · have hmem := hgW ⟨v, hv⟩
            dsimp [W'] at hmem
            split_ifs at hmem
            · exact (Finset.mem_inter.mp hmem).1
            · exact hmem
        · intro a b hab
          dsimp [f]
          by_cases ha : a = v₀
          · subst a
            have hb : b ≠ v₀ := (J.ne_of_adj hab).symm
            simp only [dite_true, dite_eq_right hb]
            have hmem := hgW ⟨b, hb⟩
            dsimp [W'] at hmem
            rw [ite_eq_left hab] at hmem
            exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hmem).2
          · by_cases hb : b = v₀
            · subst b
              simp only [dite_eq_right ha, dite_true]
              have hmem := hgW ⟨a, ha⟩
              dsimp [W'] at hmem
              rw [ite_eq_left (J.symm.symm _ _ hab)] at hmem
              exact G.symm.symm _ _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hmem).2)
            · simp only [dite_eq_right ha, dite_eq_right hb]
              exact hgadj ⟨a, ha⟩ ⟨b, hb⟩ hab
        · refine Sigma.ext ?_ (heq_of_eq ?_)
          · simp [f]
          · funext a
            simp [f, a.2]
    -- Bad vertices in U v₀
    set B : Finset (Fin n) := N.biUnion (fun a ↦ badVertices G ε (U v₀) (U a.1) (W a.1))
    have hB_card : (B.card : ℝ) ≤ 2 * (k' : ℝ) * ε * (m : ℝ) := by
      have h1 : (B.card : ℝ) ≤ ∑ a ∈ N, ((badVertices G ε (U v₀) (U a.1) (W a.1)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∀ a ∈ N, ((badVertices G ε (U v₀) (U a.1) (W a.1)).card : ℝ) ≤ 2 * ε * (m : ℝ) := by
        intro a ha
        have hadj : J.Adj v₀ a.1 := (Finset.mem_filter.mp ha).2
        have hreg_a := (hreg v₀ a.1 hadj).1
        have hWa_ge : ((U a.1).card : ℝ) * ε ≤ ((W a.1).card : ℝ) := by
          rw [hU a.1]
          calc (m : ℝ) * ε ≤ (m : ℝ) * α := by gcongr
            _ = α * (m : ℝ) := mul_comm _ _
            _ ≤ ((W a.1).card : ℝ) := hW a.1
        have hbd := card_badVertices_le G hreg_a (hWU a.1) hWa_ge
        rwa [hU v₀] at hbd
      calc (B.card : ℝ)
          ≤ ∑ a ∈ N, ((badVertices G ε (U v₀) (U a.1) (W a.1)).card : ℝ) := h1
        _ ≤ ∑ _a ∈ N, (2 * ε * (m : ℝ)) := Finset.sum_le_sum h2
        _ = (N.card : ℝ) * (2 * ε * (m : ℝ)) := by simp
        _ ≤ (k' : ℝ) * (2 * ε * (m : ℝ)) := by gcongr
        _ = 2 * (k' : ℝ) * ε * (m : ℝ) := by ring
    -- Good vertices x ∈ W v₀ \ B
    have hgood_bounds : ∀ x ∈ W v₀ \ B,
        (1 - δ₁) * (1 - ε / d₀) ^ N.card * D * P' ≤ ((homs_x x).card : ℝ) ∧
        ((homs_x x).card : ℝ) ≤ (1 + δ₁) * (1 + ε / d₀) ^ N.card * D * P' := by
      intro x hx
      have hxW : x ∈ W v₀ := (Finset.mem_sdiff.mp hx).1
      have hxU : x ∈ U v₀ := hWU v₀ hxW
      have hxnotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      have hx_deg : ∀ a ∈ N,
          ((G.edgeDensity (U v₀) (U a.1) : ℝ) - ε) * ((W a.1).card : ℝ) ≤ ((W' x a).card : ℝ) ∧
          ((W' x a).card : ℝ) ≤ ((G.edgeDensity (U v₀) (U a.1) : ℝ) + ε) * ((W a.1).card : ℝ) := by
        intro a ha
        have hadj : J.Adj v₀ a.1 := (Finset.mem_filter.mp ha).2
        have hnot : x ∉ badVertices G ε (U v₀) (U a.1) (W a.1) :=
          fun h ↦ hxnotB (Finset.mem_biUnion.mpr ⟨a, ha, h⟩)
        have hbd := mem_not_badVertices_bounds G hxU hnot
        dsimp [W']
        rwa [ite_eq_left hadj]
      have hW'_sub : ∀ a : { a : V // a ≠ v₀ }, W' x a ⊆ U a.1 := by
        intro a
        dsimp [W']
        split_ifs
        · exact Finset.inter_subset_left.trans (hWU a.1)
        · exact hWU a.1
      have hW'_ge : ∀ a : { a : V // a ≠ v₀ }, α' * (m : ℝ) ≤ ((W' x a).card : ℝ) := by
        intro a
        by_cases hadj : J.Adj v₀ a.1
        · have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          have hd_ge : d₀ ≤ (G.edgeDensity (U v₀) (U a.1) : ℝ) := (hreg v₀ a.1 hadj).2
          have hlow := (hx_deg a haN).1
          have h1 : d₀ / 2 ≤ (G.edgeDensity (U v₀) (U a.1) : ℝ) - ε := by
            linarith only [hd_ge, hε_le_d2]
          calc α' * (m : ℝ)
              ≤ (d₀ * α / 2) * (m : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
            _ = (d₀ / 2) * (α * (m : ℝ)) := by ring
            _ ≤ ((G.edgeDensity (U v₀) (U a.1) : ℝ) - ε) * ((W a.1).card : ℝ) :=
                mul_le_mul h1 (hW a.1) (by positivity) (by linarith only [h1, hd₀])
            _ ≤ ((W' x a).card : ℝ) := hlow
        · dsimp [W']
          rw [ite_eq_right hadj]
          calc α' * (m : ℝ)
              ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
            _ ≤ ((W a.1).card : ℝ) := hW a.1
      have hreg' : ∀ a b : { a : V // a ≠ v₀ }, J'.Adj a b →
          G.IsUniform ε_ih (U a.1) (U b.1) ∧ d₀ ≤ (G.edgeDensity (U a.1) (U b.1) : ℝ) := by
        intro a b hab
        have h := hreg a.1 b.1 hab
        exact ⟨h.1.mono hε_le_ih, h.2⟩
      have hih_x := h_ih G m hm (U ∘ Subtype.val) (W' x) (fun a ↦ hU a.1) hW'_sub hW'_ge hreg'
      dsimp only at hih_x
      have hP'_bd := prod_scaled_bounds N (f := fun a ↦ ((W' x a).card : ℝ))
        (g := fun a ↦ ((W a.1).card : ℝ)) (d := fun a ↦ (G.edgeDensity (U v₀) (U a.1) : ℝ))
        hd₀ hε_pos hε_le_d2 (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
        (fun a ha ↦ (hreg v₀ a.1 (Finset.mem_filter.mp ha).2).2)
        (fun a ha ↦ by
          have hnot : ¬ J.Adj v₀ a.1 := fun hadj ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          dsimp [W']; rw [ite_eq_right hnot])
        hx_deg
      constructor
      · calc (1 - δ₁) * (1 - ε / d₀) ^ N.card * D * P'
            = (1 - δ₁) * D' * ((1 - ε / d₀) ^ N.card * D_inc * P') := by rw [hD_eq]; ring
          _ ≤ (1 - δ₁) * D' * (∏ a : { a : V // a ≠ v₀ }, ((W' x a).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hP'_bd.1
                (mul_nonneg (by linarith only [hδ₁_le1]) hD'_nonneg)
          _ ≤ ((homs_x x).card : ℝ) := hih_x.1
      · calc ((homs_x x).card : ℝ)
            ≤ (1 + δ₁) * D' * (∏ a : { a : V // a ≠ v₀ }, ((W' x a).card : ℝ)) := hih_x.2
          _ ≤ (1 + δ₁) * D' * ((1 + ε / d₀) ^ N.card * D_inc * P') :=
              mul_le_mul_of_nonneg_left hP'_bd.2
                (mul_nonneg (by linarith only [hδ₁_pos]) hD'_nonneg)
          _ = (1 + δ₁) * (1 + ε / d₀) ^ N.card * D * P' := by rw [hD_eq]; ring
    -- Elementary factor bounds
    have hN_ed_le : (N.card : ℝ) * (ε / d₀) ≤ δ₁ / 4 := by
      have h1 : c₁ * (ε / d₀) ≤ δ₁ / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hd₀]
        have h2 : ε * (4 * c₁) ≤ d₀ * δ₁ := (le_div_iff₀ (by positivity : 0 < 4 * c₁)).mp hε_d
        linarith only [h2]
      have hNc : (N.card : ℝ) ≤ c₁ := by dsimp [c₁]; linarith only [hN_card_le]
      exact le_trans (mul_le_mul_of_nonneg_right hNc (by positivity)) h1
    have hpow_low : 1 - δ₁ ≤ (1 - ε / d₀) ^ N.card := by
      have hε_d0 : ε / d₀ ≤ 1 := (div_le_iff₀ hd₀).mpr (by linarith only [hε_le_d2, hd₀])
      have h1 := one_sub_pow_ge (k := N.card) hε_d0
      linarith only [h1, hN_ed_le, hδ₁_pos]
    have hpow_high : (1 + ε / d₀) ^ N.card ≤ 1 + δ₁ := by
      have h1 := one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ ε / d₀)
        (by linarith only [hN_ed_le, hδ₁_le1] : (N.card : ℝ) * (ε / d₀) ≤ 1)
      linarith only [h1, hN_ed_le, hδ₁_pos]
    -- Split sum over W v₀ into W v₀ \ B and W v₀ ∩ B
    have hsplit_sum :
        (homs.card : ℝ) =
          (∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ)) + (∑ x ∈ W v₀ ∩ B, ((homs_x x).card : ℝ)) := by
      rw [hhoms_sum, Nat.cast_sum, ← Finset.sum_union (Finset.disjoint_sdiff_inter (W v₀) B),
        Finset.sdiff_union_inter]
    constructor
    · -- Lower bound
      have hgood_card : (1 - δ₁) * ((W v₀).card : ℝ) ≤ ((W v₀ \ B).card : ℝ) := by
        have hsub : (W v₀).card ≤ (W v₀ \ B).card + B.card := by
          have h1 : (W v₀).card = (W v₀ \ B).card + (W v₀ ∩ B).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (W v₀) B),
              Finset.sdiff_union_inter]
          have h2 : (W v₀ ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hsubR : ((W v₀).card : ℝ) ≤ ((W v₀ \ B).card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast hsub
        have hB_le : (B.card : ℝ) ≤ δ₁ * ((W v₀).card : ℝ) := by
          have h2c : 2 * (k' : ℝ) * ε ≤ α * δ₁ := by
            have h1 : ε * (2 * c₁) ≤ α * δ₁ :=
              (le_div_iff₀ (by positivity : 0 < 2 * c₁)).mp hε_a
            have hkc : (k' : ℝ) ≤ c₁ := by dsimp [c₁]; linarith
            nlinarith only [h1, hkc, hε_pos]
          calc (B.card : ℝ)
              ≤ 2 * (k' : ℝ) * ε * (m : ℝ) := hB_card
            _ ≤ (α * δ₁) * (m : ℝ) := mul_le_mul_of_nonneg_right h2c (Nat.cast_nonneg _)
            _ = δ₁ * (α * (m : ℝ)) := by ring
            _ ≤ δ₁ * ((W v₀).card : ℝ) := mul_le_mul_of_nonneg_left (hW v₀) hδ₁_pos.le
        linarith only [hsubR, hB_le]
      have hsum_good :
          (1 - δ₁) ^ 3 * D * P ≤ ∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ) := by
        calc (1 - δ₁) ^ 3 * D * P
            = ((1 - δ₁) * ((W v₀).card : ℝ)) * ((1 - δ₁) * (1 - δ₁) * D * P') := by
              rw [hP_eq]; ring
          _ ≤ ((W v₀ \ B).card : ℝ) * ((1 - δ₁) * (1 - ε / d₀) ^ N.card * D * P') := by
              refine mul_le_mul hgood_card ?_ ?_ (Nat.cast_nonneg _)
              · have hcoef : (1 - δ₁) * (1 - δ₁) ≤ (1 - δ₁) * (1 - ε / d₀) ^ N.card :=
                  mul_le_mul_of_nonneg_left hpow_low (by linarith only [hδ₁_le1])
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoef hD_nonneg) hP'_nonneg
              · exact mul_nonneg
                  (mul_nonneg (mul_nonneg (by linarith only [hδ₁_le1]) (by linarith only [hδ₁_le1]))
                    hD_nonneg) hP'_nonneg
          _ = ∑ _x ∈ W v₀ \ B, ((1 - δ₁) * (1 - ε / d₀) ^ N.card * D * P') := by simp
          _ ≤ ∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ) :=
              Finset.sum_le_sum fun x hx ↦ (hgood_bounds x hx).1
      have hbad_nonneg : 0 ≤ ∑ x ∈ W v₀ ∩ B, ((homs_x x).card : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hcube : 1 - δ ≤ (1 - δ₁) ^ 3 := by
        have hsq : 0 ≤ δ₁ ^ 2 := sq_nonneg δ₁
        nlinarith only [h4δ₁_le, hδ₁_pos, hδ₁_le1, hsq]
      calc (1 - δ) * D * P
          ≤ (1 - δ₁) ^ 3 * D * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcube hD_nonneg) hP_nonneg
        _ ≤ ∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ) := hsum_good
        _ ≤ (homs.card : ℝ) := by linarith only [hsplit_sum, hbad_nonneg]
    · -- Upper bound
      have hsum_good :
          ∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ) ≤ (1 + δ₁) ^ 2 * D * P := by
        have hsub_card : ((W v₀ \ B).card : ℝ) ≤ ((W v₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        calc ∑ x ∈ W v₀ \ B, ((homs_x x).card : ℝ)
            ≤ ∑ _x ∈ W v₀ \ B, ((1 + δ₁) * (1 + ε / d₀) ^ N.card * D * P') :=
              Finset.sum_le_sum fun x hx ↦ (hgood_bounds x hx).2
          _ = ((W v₀ \ B).card : ℝ) * ((1 + δ₁) * (1 + ε / d₀) ^ N.card * D * P') := by simp
          _ ≤ ((W v₀).card : ℝ) * ((1 + δ₁) * (1 + δ₁) * D * P') := by
              refine mul_le_mul hsub_card ?_ ?_ (Nat.cast_nonneg _)
              · have hcoef : (1 + δ₁) * (1 + ε / d₀) ^ N.card ≤ (1 + δ₁) * (1 + δ₁) :=
                  mul_le_mul_of_nonneg_left hpow_high (by linarith only [hδ₁_pos])
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoef hD_nonneg) hP'_nonneg
              · exact mul_nonneg
                  (mul_nonneg (mul_nonneg (by linarith only [hδ₁_pos]) (by positivity)) hD_nonneg)
                  hP'_nonneg
          _ = (1 + δ₁) ^ 2 * D * P := by rw [hP_eq]; ring
      have hsum_bad :
          ∑ x ∈ W v₀ ∩ B, ((homs_x x).card : ℝ) ≤ δ₁ * D * P := by
        have htriv : ∀ x, ((homs_x x).card : ℝ) ≤ P' := by
          intro x
          have h1 : (homs_x x).card ≤ (Fintype.piFinset (W' x)).card :=
            Finset.card_filter_le _ _
          have h2 : (Fintype.piFinset (W' x)).card ≤
              (Fintype.piFinset (fun a : { a : V // a ≠ v₀ } ↦ W a.1)).card := by
            refine Finset.card_le_card fun g hg ↦ Fintype.mem_piFinset.mpr fun a ↦ ?_
            have hmem := Fintype.mem_piFinset.mp hg a
            dsimp [W'] at hmem
            split_ifs at hmem
            · exact (Finset.mem_inter.mp hmem).1
            · exact hmem
          have h3 : ((Fintype.piFinset (fun a : { a : V // a ≠ v₀ } ↦ W a.1)).card : ℝ) = P' := by
            rw [Fintype.card_piFinset, Nat.cast_prod]
          have h12 : ((homs_x x).card : ℝ) ≤
              ((Fintype.piFinset (fun a : { a : V // a ≠ v₀ } ↦ W a.1)).card : ℝ) := by
            exact_mod_cast le_trans h1 h2
          linarith only [h12, h3]
        have hB_le : (B.card : ℝ) ≤ δ₁ * edPow * ((W v₀).card : ℝ) := by
          have h2c : 2 * (k' : ℝ) * ε ≤ α * edPow * δ₁ := by
            have h1 : ε * (2 * c₁) ≤ α * edPow * δ₁ :=
              (le_div_iff₀ (by positivity : 0 < 2 * c₁)).mp hε_ae
            have hkc : (k' : ℝ) ≤ c₁ := by dsimp [c₁]; linarith
            nlinarith only [h1, hkc, hε_pos]
          calc (B.card : ℝ)
              ≤ 2 * (k' : ℝ) * ε * (m : ℝ) := hB_card
            _ ≤ (α * edPow * δ₁) * (m : ℝ) := mul_le_mul_of_nonneg_right h2c (Nat.cast_nonneg _)
            _ = δ₁ * edPow * (α * (m : ℝ)) := by ring
            _ ≤ δ₁ * edPow * ((W v₀).card : ℝ) :=
                mul_le_mul_of_nonneg_left (hW v₀) (by positivity)
        have hinter_le : ((W v₀ ∩ B).card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        calc ∑ x ∈ W v₀ ∩ B, ((homs_x x).card : ℝ)
            ≤ ∑ _x ∈ W v₀ ∩ B, P' := Finset.sum_le_sum fun x _ ↦ htriv x
          _ = ((W v₀ ∩ B).card : ℝ) * P' := by simp
          _ ≤ (B.card : ℝ) * P' := mul_le_mul_of_nonneg_right hinter_le hP'_nonneg
          _ ≤ (δ₁ * edPow * ((W v₀).card : ℝ)) * P' :=
              mul_le_mul_of_nonneg_right hB_le hP'_nonneg
          _ = δ₁ * edPow * P := by rw [hP_eq]; ring
          _ ≤ δ₁ * D * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_ge_pow hδ₁_pos.le) hP_nonneg
      have hquad : (1 + δ₁) ^ 2 + δ₁ ≤ 1 + δ := by
        nlinarith only [h4δ₁_le, hδ₁_pos, hδ₁_le1, sq_nonneg δ₁]
      calc (homs.card : ℝ)
          ≤ (1 + δ₁) ^ 2 * D * P + δ₁ * D * P := by linarith only [hsplit_sum, hsum_good, hsum_bad]
        _ = ((1 + δ₁) ^ 2 + δ₁) * D * P := by ring
        _ ≤ (1 + δ) * D * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad hD_nonneg) hP_nonneg

theorem counting_lemma_subsets {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj]
    {α d₀ δ : ℝ} (hα : 0 < α) (hd₀ : 0 < d₀) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (m : ℕ), 1 ≤ m → ∀ (U W : V → Finset (Fin n)),
        (∀ a, (U a).card = m) →
        (∀ a, W a ⊆ U a) →
        (∀ a, α * (m : ℝ) ≤ ((W a).card : ℝ)) →
        (∀ a b, J.Adj a b → G.IsUniform ε (U a) (U b) ∧ d₀ ≤ (G.edgeDensity (U a) (U b) : ℝ)) →
        let D : ℝ := ∏ e ∈ J.edgeFinset, pairDensity G U e
        let P : ℝ := ∏ a : V, ((W a).card : ℝ)
        let homs : Finset (V → Fin n) :=
          (Fintype.piFinset W).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
        (1 - δ) * D * P ≤ (homs.card : ℝ) ∧ (homs.card : ℝ) ≤ (1 + δ) * D * P :=
  counting_lemma_subsets_aux (Fintype.card V) rfl J hα hd₀ hδ

/- ### Counting lemma with edge-extension concentration -/

private lemma counting_lemma_single_edge_extension {h : ℕ}
    (J : SimpleGraph (Fin h)) [DecidableRel J.Adj]
    {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ : 0 < δ)
    (a₀ b₀ : Fin h) (hab₀ : J.Adj a₀ b₀) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (m : ℕ), 1 ≤ m → ∀ (U : Fin h → Finset (Fin n)),
        (∀ a, (U a).card = m) →
        (∀ a b, J.Adj a b → G.IsUniform ε (U a) (U b) ∧ d₀ ≤ (G.edgeDensity (U a) (U b) : ℝ)) →
        let homs : Finset (Fin h → Fin n) :=
          (Fintype.piFinset U).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
        let D_rem : ℝ := ∏ e ∈ J.edgeFinset.erase s(a₀, b₀), pairDensity G U e
        let extCount : Fin n → Fin n → ℕ :=
          fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
        let badEdges : Finset (Fin n × Fin n) :=
          (G.interedges (U a₀) (U b₀)).filter (fun e ↦
            ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (h - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
               (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2)))
        (badEdges.card : ℝ) ≤ δ * (m : ℝ) ^ 2 := by
  have hne_ab : a₀ ≠ b₀ := J.ne_of_adj hab₀
  have hcard'' : Fintype.card { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } = h - 2 := by
    have hset : (Finset.univ.filter (fun c : Fin h ↦ c ≠ a₀ ∧ c ≠ b₀)) =
        (Finset.univ.erase a₀).erase b₀ := by
      ext c
      simp [and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    omega
  set δ₁ : ℝ := min δ 1 / 4
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le1 : δ₁ ≤ 1 / 4 := by
    have := min_le_right δ 1; dsimp [δ₁]; linarith only [this]
  have h4δ₁_le : 4 * δ₁ ≤ δ := by
    have := min_le_left δ 1; dsimp [δ₁]; linarith only [this]
  set α₁ : ℝ := min 1 (d₀ / 2)
  have hα₁_pos : 0 < α₁ := lt_min zero_lt_one (by positivity)
  set α'' : ℝ := min 1 (min (d₀ / 2) ((d₀ / 2) ^ 2))
  have hα''_pos : 0 < α'' := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  obtain ⟨ε_sub, hε_sub_pos, h_sub⟩ :=
    counting_lemma_subsets (J.comap (Subtype.val : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } → Fin h))
      hα''_pos hd₀ hδ₁_pos
  set c₂ : ℝ := 2 * (h : ℝ) + 1
  have hc₂_pos : 0 < c₂ := by positivity
  set ε : ℝ :=
    min ε_sub (min α₁ (min (d₀ * δ₁ / (4 * c₂)) (δ / (4 * (h : ℝ) + 1))))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le_sub : ε ≤ ε_sub := min_le_left _ _
  have hε_le_α₁ : ε ≤ α₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := le_trans hε_le_α₁ (min_le_left _ _)
  have hε_le_d2 : ε ≤ d₀ / 2 := le_trans hε_le_α₁ (min_le_right _ _)
  have hε_d : ε ≤ d₀ * δ₁ / (4 * c₂) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_δ : ε ≤ δ / (4 * (h : ℝ) + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨ε, hε_pos, ?_⟩
  intro n G _ m hm U hU hreg
  dsimp only
  let J'' : SimpleGraph { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } := J.comap Subtype.val
  set homs : Finset (Fin h → Fin n) :=
    (Fintype.piFinset U).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
  set D_rem : ℝ := ∏ e ∈ J.edgeFinset.erase s(a₀, b₀), pairDensity G U e
  let extCount : Fin n → Fin n → ℕ :=
    fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
  set badEdges : Finset (Fin n × Fin n) :=
    (G.interedges (U a₀) (U b₀)).filter (fun e ↦
      ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (h - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
         (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2)))
  set Na : Finset { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } := Finset.univ.filter (fun c ↦ J.Adj a₀ c.1)
  set Nb : Finset { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } := Finset.univ.filter (fun c ↦ J.Adj b₀ c.1)
  have hNa_le : (Na.card : ℝ) ≤ (h : ℝ) := by
    have : Na.card ≤ Fintype.card { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } := Finset.card_le_univ Na
    rw [hcard''] at this
    have : Na.card ≤ h := le_trans this (Nat.sub_le h 2)
    exact_mod_cast this
  have hNb_le : (Nb.card : ℝ) ≤ (h : ℝ) := by
    have : Nb.card ≤ Fintype.card { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } := Finset.card_le_univ Nb
    rw [hcard''] at this
    have : Nb.card ≤ h := le_trans this (Nat.sub_le h 2)
    exact_mod_cast this
  set Da : ℝ := ∏ c ∈ Na, (G.edgeDensity (U a₀) (U c.1) : ℝ)
  set Db : ℝ := ∏ c ∈ Nb, (G.edgeDensity (U b₀) (U c.1) : ℝ)
  set D'' : ℝ := ∏ e ∈ J''.edgeFinset, pairDensity G (U ∘ Subtype.val) e
  have hDa_nonneg : 0 ≤ Da :=
    Finset.prod_nonneg fun c _ ↦ by exact_mod_cast G.edgeDensity_nonneg (U a₀) (U c.1)
  have hDb_nonneg : 0 ≤ Db :=
    Finset.prod_nonneg fun c _ ↦ by exact_mod_cast G.edgeDensity_nonneg (U b₀) (U c.1)
  have hD''_nonneg : 0 ≤ D'' := by
    refine Finset.prod_nonneg fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ c₁ c₂ => rw [pairDensity_mk]; exact_mod_cast G.edgeDensity_nonneg (U c₁.1) (U c₂.1)
  have hD_rem_eq : D_rem = Da * Db * D'' := by
    set ea : Finset (Sym2 (Fin h)) := Na.image (fun c ↦ s(a₀, c.1))
    set eb : Finset (Sym2 (Fin h)) := Nb.image (fun c ↦ s(b₀, c.1))
    set er : Finset (Sym2 (Fin h)) := J''.edgeFinset.image (Sym2.map Subtype.val)
    have hdisj_ab : Disjoint ea eb := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, _, h2'⟩
      rcases Sym2.eq_iff.mp h2' with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne_ab h.symm
      · exact c₁.2.2 h.symm
    have hdisj_ar : Disjoint ea er := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e', _, he'⟩
      have ha : a₀ ∈ Sym2.map Subtype.val e' := by rw [he']; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_map.mp ha with ⟨c, _, hc⟩
      exact c.2.1 hc
    have hdisj_br : Disjoint eb er := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e', _, he'⟩
      have hb : b₀ ∈ Sym2.map Subtype.val e' := by rw [he']; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_map.mp hb with ⟨c, _, hc⟩
      exact c.2.2 hc
    have hunion : J.edgeFinset.erase s(a₀, b₀) = (ea ∪ eb) ∪ er := by
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y =>
        constructor
        · rintro ⟨hne, hxy⟩
          by_cases hx : x = a₀
          · subst x
            have hya : y ≠ a₀ := (J.ne_of_adj hxy).symm
            have hyb : y ≠ b₀ := fun hy ↦ hne (by subst y; rfl)
            refine Or.inl (Or.inl (Finset.mem_image.mpr ⟨⟨y, hya, hyb⟩, ?_, rfl⟩))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          · by_cases hy : y = a₀
            · subst y
              have hxb : x ≠ b₀ := fun hx' ↦ hne (by subst x; exact Sym2.eq_swap)
              refine Or.inl (Or.inl (Finset.mem_image.mpr ⟨⟨x, hx, hxb⟩, ?_, Sym2.eq_swap⟩))
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.symm.symm _ _ hxy⟩
            · by_cases hxb : x = b₀
              · subst x
                have hyb : y ≠ b₀ := (J.ne_of_adj hxy).symm
                refine Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨y, hy, hyb⟩, ?_, rfl⟩))
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
              · by_cases hyb : y = b₀
                · subst y
                  refine Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨x, hx, hxb⟩, ?_, Sym2.eq_swap⟩))
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.symm.symm _ _ hxy⟩
                · refine Or.inr (Finset.mem_image.mpr ⟨s(⟨x, hx, hxb⟩, ⟨y, hy, hyb⟩), ?_, rfl⟩)
                  exact SimpleGraph.mem_edgeFinset.mpr hxy
        · rintro ((h | h) | h)
          · rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩
            rw [← heq]
            refine ⟨?_, (Finset.mem_filter.mp hc).2⟩
            intro heq'
            rcases Sym2.eq_iff.mp heq' with ⟨_, h⟩ | ⟨h, _⟩
            · exact c.2.2 h
            · exact hne_ab h
          · rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩
            rw [← heq]
            refine ⟨?_, (Finset.mem_filter.mp hc).2⟩
            intro heq'
            rcases Sym2.eq_iff.mp heq' with ⟨h, _⟩ | ⟨_, h⟩
            · exact hne_ab h.symm
            · exact c.2.1 h
          · rcases Finset.mem_image.mp h with ⟨e', he', heq⟩
            rw [← heq]
            refine ⟨?_, ?_⟩
            · intro heq'
              have ha : a₀ ∈ Sym2.map Subtype.val e' := by rw [heq']; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_map.mp ha with ⟨c, _, hc⟩
              exact c.2.1 hc
            · induction e' using Sym2.ind with
              | _ c₁ c₂ =>
                change J.Adj c₁.1 c₂.1
                exact SimpleGraph.mem_edgeFinset.mp he'
    have hprod_a : ∏ e ∈ ea, pairDensity G U e = Da := by
      rw [Finset.prod_image]
      · rfl
      · intro c₁ _ c₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact Subtype.ext h
        · exact (c₂.2.1 h.symm).elim
    have hprod_b : ∏ e ∈ eb, pairDensity G U e = Db := by
      rw [Finset.prod_image]
      · rfl
      · intro c₁ _ c₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact Subtype.ext h
        · exact (c₂.2.2 h.symm).elim
    have hprod_r : ∏ e ∈ er, pairDensity G U e = D'' := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun e' _ ↦ ?_
        induction e' using Sym2.ind with
        | _ c₁ c₂ => rfl
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective Subtype.val_injective h
    dsimp [D_rem]
    rw [hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_ar, hdisj_br⟩),
      Finset.prod_union hdisj_ab, hprod_a, hprod_b, hprod_r]
  -- Two-stage peeling
  let W₁ (u : Fin n) : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } → Finset (Fin n) :=
    fun c ↦ if J.Adj a₀ c.1 then U c.1 ∩ G.neighborFinset u else U c.1
  let W₂ (u v : Fin n) : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } → Finset (Fin n) :=
    fun c ↦ if J.Adj b₀ c.1 then W₁ u c ∩ G.neighborFinset v else W₁ u c
  set B₁ : Finset (Fin n) := Na.biUnion (fun c ↦ badVertices G ε (U a₀) (U c.1) (U c.1))
  let B₂ (u : Fin n) : Finset (Fin n) :=
    Nb.biUnion (fun c ↦ badVertices G ε (U b₀) (U c.1) (W₁ u c))
  have hB₁_card : (B₁.card : ℝ) ≤ 2 * (h : ℝ) * ε * (m : ℝ) := by
    have h1 : (B₁.card : ℝ) ≤ ∑ c ∈ Na, ((badVertices G ε (U a₀) (U c.1) (U c.1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ c ∈ Na, ((badVertices G ε (U a₀) (U c.1) (U c.1)).card : ℝ) ≤ 2 * ε * (m : ℝ) := by
      intro c hc
      have hadj : J.Adj a₀ c.1 := (Finset.mem_filter.mp hc).2
      have hge : ((U c.1).card : ℝ) * ε ≤ ((U c.1).card : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((U c.1).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hε_le_1, hnn]
      have hbd := card_badVertices_le G (hreg a₀ c.1 hadj).1 Subset.rfl hge
      rwa [hU a₀] at hbd
    calc (B₁.card : ℝ)
        ≤ ∑ c ∈ Na, ((badVertices G ε (U a₀) (U c.1) (U c.1)).card : ℝ) := h1
      _ ≤ ∑ _c ∈ Na, (2 * ε * (m : ℝ)) := Finset.sum_le_sum h2
      _ = (Na.card : ℝ) * (2 * ε * (m : ℝ)) := by simp
      _ ≤ (h : ℝ) * (2 * ε * (m : ℝ)) := by gcongr
      _ = 2 * (h : ℝ) * ε * (m : ℝ) := by ring
  have hW₁_good : ∀ u ∈ U a₀ \ B₁, ∀ c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ },
      (J.Adj a₀ c.1 →
        ((G.edgeDensity (U a₀) (U c.1) : ℝ) - ε) * (m : ℝ) ≤ ((W₁ u c).card : ℝ) ∧
        ((W₁ u c).card : ℝ) ≤ ((G.edgeDensity (U a₀) (U c.1) : ℝ) + ε) * (m : ℝ)) ∧
      α₁ * (m : ℝ) ≤ ((W₁ u c).card : ℝ) ∧
      W₁ u c ⊆ U c.1 := by
    intro u hu c
    have huU : u ∈ U a₀ := (Finset.mem_sdiff.mp hu).1
    have hunot : u ∉ B₁ := (Finset.mem_sdiff.mp hu).2
    have hdeg : J.Adj a₀ c.1 →
        ((G.edgeDensity (U a₀) (U c.1) : ℝ) - ε) * (m : ℝ) ≤ ((W₁ u c).card : ℝ) ∧
        ((W₁ u c).card : ℝ) ≤ ((G.edgeDensity (U a₀) (U c.1) : ℝ) + ε) * (m : ℝ) := by
      intro hadj
      have hcN : c ∈ Na := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hnot : u ∉ badVertices G ε (U a₀) (U c.1) (U c.1) :=
        fun h ↦ hunot (Finset.mem_biUnion.mpr ⟨c, hcN, h⟩)
      have hbd := mem_not_badVertices_bounds G huU hnot
      rw [hU c.1] at hbd
      dsimp [W₁]
      rwa [ite_eq_left hadj]
    refine ⟨hdeg, ?_, ?_⟩
    · by_cases hadj : J.Adj a₀ c.1
      · have hd := (hreg a₀ c.1 hadj).2
        have hlow := (hdeg hadj).1
        calc α₁ * (m : ℝ)
            ≤ (d₀ / 2) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
          _ ≤ ((G.edgeDensity (U a₀) (U c.1) : ℝ) - ε) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hd, hε_le_d2]) (Nat.cast_nonneg _)
          _ ≤ ((W₁ u c).card : ℝ) := hlow
      · dsimp [W₁]
        rw [ite_eq_right hadj, hU c.1]
        have h1 : α₁ ≤ 1 := min_le_left _ _
        have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hnn]
    · dsimp [W₁]
      split_ifs
      · exact Finset.inter_subset_left
      · exact Subset.rfl
  have hB₂_card : ∀ u ∈ U a₀ \ B₁, ((B₂ u).card : ℝ) ≤ 2 * (h : ℝ) * ε * (m : ℝ) := by
    intro u hu
    have h1 : ((B₂ u).card : ℝ) ≤
        ∑ c ∈ Nb, ((badVertices G ε (U b₀) (U c.1) (W₁ u c)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ c ∈ Nb,
        ((badVertices G ε (U b₀) (U c.1) (W₁ u c)).card : ℝ) ≤ 2 * ε * (m : ℝ) := by
      intro c hc
      have hadj : J.Adj b₀ c.1 := (Finset.mem_filter.mp hc).2
      have hW1 := hW₁_good u hu c
      have hge : ((U c.1).card : ℝ) * ε ≤ ((W₁ u c).card : ℝ) := by
        rw [hU c.1]
        calc (m : ℝ) * ε ≤ (m : ℝ) * α₁ := by gcongr
          _ = α₁ * (m : ℝ) := mul_comm _ _
          _ ≤ ((W₁ u c).card : ℝ) := hW1.2.1
      have hbd := card_badVertices_le G (hreg b₀ c.1 hadj).1 hW1.2.2 hge
      rwa [hU b₀] at hbd
    calc ((B₂ u).card : ℝ)
        ≤ ∑ c ∈ Nb, ((badVertices G ε (U b₀) (U c.1) (W₁ u c)).card : ℝ) := h1
      _ ≤ ∑ _c ∈ Nb, (2 * ε * (m : ℝ)) := Finset.sum_le_sum h2
      _ = (Nb.card : ℝ) * (2 * ε * (m : ℝ)) := by simp
      _ ≤ (h : ℝ) * (2 * ε * (m : ℝ)) := by gcongr
      _ = 2 * (h : ℝ) * ε * (m : ℝ) := by ring
  -- Every good edge (u, v) satisfies the extension count bounds
  have hgood_edge : ∀ u v : Fin n, (u, v) ∈ G.interedges (U a₀) (U b₀) →
      u ∉ B₁ → v ∉ B₂ u →
      (1 - δ) * D_rem * (m : ℝ) ^ (h - 2) ≤ (extCount u v : ℝ) ∧
      (extCount u v : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2) := by
    intro u v huv hunot hvnot
    rcases G.mk_mem_interedges_iff.mp huv with ⟨huU, hvU, huv_adj⟩
    have hu_sdiff : u ∈ U a₀ \ B₁ := Finset.mem_sdiff.mpr ⟨huU, hunot⟩
    set homs_uv : Finset ({ c : Fin h // c ≠ a₀ ∧ c ≠ b₀ } → Fin n) :=
      (Fintype.piFinset (W₂ u v)).filter (fun g ↦ ∀ c₁ c₂, J''.Adj c₁ c₂ → G.Adj (g c₁) (g c₂))
    have hext_eq : extCount u v = homs_uv.card := by
      dsimp [extCount]
      refine Finset.card_bij (fun f _ ↦ fun c ↦ f c.1) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfhoms, hfa, hfb⟩
        rcases Finset.mem_filter.mp hfhoms with ⟨hfpi, hfadj⟩
        have hfU : ∀ c, f c ∈ U c := Fintype.mem_piFinset.mp hfpi
        refine Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun c ↦ ?_, fun c₁ c₂ hc ↦ hfadj c₁.1 c₂.1 hc⟩
        have hW1_mem : f c.1 ∈ W₁ u c := by
          dsimp [W₁]
          split_ifs with hadj
          · rw [← hfa]
            exact Finset.mem_inter.mpr ⟨hfU c.1, (G.mem_neighborFinset _ _).mpr (hfadj a₀ c.1 hadj)⟩
          · exact hfU c.1
        dsimp [W₂]
        split_ifs with hadj
        · rw [← hfb]
          exact Finset.mem_inter.mpr ⟨hW1_mem, (G.mem_neighborFinset _ _).mpr (hfadj b₀ c.1 hadj)⟩
        · exact hW1_mem
      · intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        funext c
        by_cases hca : c = a₀
        · subst c; exact h1.1.trans h2.1.symm
        · by_cases hcb : c = b₀
          · subst c; exact h1.2.trans h2.2.symm
          · exact congrFun hEq ⟨c, hca, hcb⟩
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgpi, hgadj⟩
        have hgW : ∀ c, g c ∈ W₂ u v c := Fintype.mem_piFinset.mp hgpi
        let f : Fin h → Fin n :=
          fun c ↦ if h1 : c = a₀ then u else if h2 : c = b₀ then v else g ⟨c, h1, h2⟩
        have hW2_in_W1 : ∀ c, g c ∈ W₁ u c := by
          intro c
          have hm' := hgW c
          dsimp [W₂] at hm'
          split_ifs at hm'
          · exact (Finset.mem_inter.mp hm').1
          · exact hm'
        have hW2_in_U : ∀ c, g c ∈ U c.1 := fun c ↦ (hW₁_good u hu_sdiff c).2.2 (hW2_in_W1 c)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun c ↦ ?_
          dsimp [f]
          split_ifs with h1 h2
          · subst c; exact huU
          · subst c; exact hvU
          · exact hW2_in_U ⟨c, h1, h2⟩
        · intro c₁ c₂ hc
          by_cases h1a : c₁ = a₀
          · subst c₁
            have h2a : c₂ ≠ a₀ := (J.ne_of_adj hc).symm
            by_cases h2b : c₂ = b₀
            · subst c₂; simpa [f, hne_ab.symm] using huv_adj
            · simp only [f, dite_true, dite_eq_right h2a, dite_eq_right h2b]
              have hm' := hW2_in_W1 ⟨c₂, h2a, h2b⟩
              dsimp [W₁] at hm'
              rw [ite_eq_left hc] at hm'
              exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm').2
          · by_cases h1b : c₁ = b₀
            · subst c₁
              have h2b : c₂ ≠ b₀ := (J.ne_of_adj hc).symm
              by_cases h2a : c₂ = a₀
              · subst c₂; simpa [f, hne_ab.symm] using G.symm.symm _ _ huv_adj
              · simp only [f, dite_eq_right h1a, dite_true, dite_eq_right h2a, dite_eq_right h2b]
                have hm' := hgW ⟨c₂, h2a, h2b⟩
                dsimp [W₂] at hm'
                rw [ite_eq_left hc] at hm'
                exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm').2
            · by_cases h2a : c₂ = a₀
              · subst c₂
                simp only [f, dite_eq_right h1a, dite_eq_right h1b, dite_true]
                have hm' := hW2_in_W1 ⟨c₁, h1a, h1b⟩
                dsimp [W₁] at hm'
                rw [ite_eq_left (J.symm.symm _ _ hc)] at hm'
                exact G.symm.symm _ _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm').2)
              · by_cases h2b : c₂ = b₀
                · subst c₂
                  simp only [f, dite_eq_right h1a, dite_eq_right h1b, dite_eq_right h2a, dite_true]
                  have hm' := hgW ⟨c₁, h1a, h1b⟩
                  dsimp [W₂] at hm'
                  rw [ite_eq_left (J.symm.symm _ _ hc)] at hm'
                  exact G.symm.symm _ _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm').2)
                · simp only [f, dite_eq_right h1a, dite_eq_right h1b, dite_eq_right h2a, dite_eq_right h2b]
                  exact hgadj ⟨c₁, h1a, h1b⟩ ⟨c₂, h2a, h2b⟩ hc
        · simp [f, hne_ab.symm]
        · funext c
          simp [f, c.2.1, c.2.2]
    have hv_deg : ∀ c ∈ Nb,
        ((G.edgeDensity (U b₀) (U c.1) : ℝ) - ε) * ((W₁ u c).card : ℝ) ≤ ((W₂ u v c).card : ℝ) ∧
        ((W₂ u v c).card : ℝ) ≤ ((G.edgeDensity (U b₀) (U c.1) : ℝ) + ε) * ((W₁ u c).card : ℝ) := by
      intro c hc
      have hadj : J.Adj b₀ c.1 := (Finset.mem_filter.mp hc).2
      have hnot : v ∉ badVertices G ε (U b₀) (U c.1) (W₁ u c) :=
        fun h ↦ hvnot (Finset.mem_biUnion.mpr ⟨c, hc, h⟩)
      have hbd := mem_not_badVertices_bounds G hvU hnot
      dsimp [W₂]
      rwa [ite_eq_left hadj]
    have hW₂_sub : ∀ c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, W₂ u v c ⊆ U c.1 := by
      intro c
      dsimp [W₂]
      split_ifs
      · exact Finset.inter_subset_left.trans (hW₁_good u hu_sdiff c).2.2
      · exact (hW₁_good u hu_sdiff c).2.2
    have hW₂_ge : ∀ c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, α'' * (m : ℝ) ≤ ((W₂ u v c).card : ℝ) := by
      intro c
      have hW1 := (hW₁_good u hu_sdiff c).2.1
      by_cases hadj : J.Adj b₀ c.1
      · have hcN : c ∈ Nb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        have hd := (hreg b₀ c.1 hadj).2
        have hlow := (hv_deg c hcN).1
        have hα_le : α'' ≤ (d₀ / 2) * α₁ := by
          dsimp [α'', α₁]
          by_cases h1 : (1 : ℝ) ≤ d₀ / 2
          · rw [min_eq_left h1, mul_one]
            exact le_trans (min_le_right _ _) (min_le_left _ _)
          · push Not at h1
            rw [min_eq_right h1.le, ← sq]
            exact le_trans (min_le_right _ _) (min_le_right _ _)
        calc α'' * (m : ℝ)
            ≤ ((d₀ / 2) * α₁) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg _)
          _ = (d₀ / 2) * (α₁ * (m : ℝ)) := by ring
          _ ≤ ((G.edgeDensity (U b₀) (U c.1) : ℝ) - ε) * ((W₁ u c).card : ℝ) :=
              mul_le_mul (by linarith only [hd, hε_le_d2]) hW1 (by positivity)
                (by linarith only [hd, hε_le_d2, hd₀])
          _ ≤ ((W₂ u v c).card : ℝ) := hlow
      · dsimp [W₂]
        rw [ite_eq_right hadj]
        have hα_le : α'' ≤ α₁ := by
          dsimp [α'', α₁]
          exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        exact le_trans (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg _)) hW1
    have hreg'' : ∀ c₁ c₂ : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, J''.Adj c₁ c₂ →
        G.IsUniform ε_sub (U c₁.1) (U c₂.1) ∧ d₀ ≤ (G.edgeDensity (U c₁.1) (U c₂.1) : ℝ) := by
      intro c₁ c₂ hc
      have h := hreg c₁.1 c₂.1 hc
      exact ⟨h.1.mono hε_le_sub, h.2⟩
    have hsub_uv :=
      h_sub G m hm (U ∘ Subtype.val) (W₂ u v) (fun c ↦ hU c.1) hW₂_sub hW₂_ge hreg''
    dsimp only at hsub_uv
    set P₁ : ℝ := ∏ c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, ((W₁ u c).card : ℝ)
    set P₂ : ℝ := ∏ c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, ((W₂ u v c).card : ℝ)
    have h1sub_nonneg : 0 ≤ 1 - ε / d₀ := by
      have : ε / d₀ ≤ 1 / 2 := (div_le_iff₀ hd₀).mpr (by linarith only [hε_le_d2])
      linarith only [this]
    have hprod_m : (∏ _c : { c : Fin h // c ≠ a₀ ∧ c ≠ b₀ }, (m : ℝ)) = (m : ℝ) ^ (h - 2) := by
      rw [Finset.prod_const, Finset.card_univ, hcard'']
    have hP₁_bd := prod_scaled_bounds Na (f := fun c ↦ ((W₁ u c).card : ℝ))
      (g := fun _ ↦ (m : ℝ)) (d := fun c ↦ (G.edgeDensity (U a₀) (U c.1) : ℝ))
      hd₀ hε_pos hε_le_d2 (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
      (fun c hc ↦ (hreg a₀ c.1 (Finset.mem_filter.mp hc).2).2)
      (fun c hc ↦ by
        have hnot : ¬ J.Adj a₀ c.1 := fun hadj ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        dsimp [W₁]; rw [ite_eq_right hnot, hU c.1])
      (fun c hc ↦ (hW₁_good u hu_sdiff c).1 (Finset.mem_filter.mp hc).2)
    rw [hprod_m] at hP₁_bd
    have hP₂_bd := prod_scaled_bounds Nb (f := fun c ↦ ((W₂ u v c).card : ℝ))
      (g := fun c ↦ ((W₁ u c).card : ℝ)) (d := fun c ↦ (G.edgeDensity (U b₀) (U c.1) : ℝ))
      hd₀ hε_pos hε_le_d2 (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
      (fun c hc ↦ (hreg b₀ c.1 (Finset.mem_filter.mp hc).2).2)
      (fun c hc ↦ by
        have hnot : ¬ J.Adj b₀ c.1 := fun hadj ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        dsimp [W₂]; rw [ite_eq_right hnot])
      hv_deg
    have hNab_le : ((Na.card + Nb.card : ℕ) : ℝ) * (ε / d₀) ≤ δ₁ / 4 := by
      have h1 : c₂ * (ε / d₀) ≤ δ₁ / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hd₀]
        have h2 : ε * (4 * c₂) ≤ d₀ * δ₁ :=
          (le_div_iff₀ (by positivity : 0 < 4 * c₂)).mp hε_d
        linarith only [h2]
      have hNc : ((Na.card + Nb.card : ℕ) : ℝ) ≤ c₂ := by
        push_cast; dsimp [c₂]; linarith only [hNa_le, hNb_le]
      exact le_trans (mul_le_mul_of_nonneg_right hNc (by positivity)) h1
    have hpow_low : 1 - δ₁ ≤ (1 - ε / d₀) ^ (Na.card + Nb.card) := by
      have hε_d0 : ε / d₀ ≤ 1 := (div_le_iff₀ hd₀).mpr (by linarith only [hε_le_d2, hd₀])
      have h1 := one_sub_pow_ge (k := Na.card + Nb.card) hε_d0
      linarith only [h1, hNab_le, hδ₁_pos]
    have hpow_high : (1 + ε / d₀) ^ (Na.card + Nb.card) ≤ 1 + δ₁ := by
      have h1 := one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ ε / d₀)
        (by linarith only [hNab_le, hδ₁_le1] : ((Na.card + Nb.card : ℕ) : ℝ) * (ε / d₀) ≤ 1)
      linarith only [h1, hNab_le, hδ₁_pos]
    have hDrem_nonneg : 0 ≤ D_rem := by
      rw [hD_rem_eq]; exact mul_nonneg (mul_nonneg hDa_nonneg hDb_nonneg) hD''_nonneg
    have hmpow_nonneg : 0 ≤ (m : ℝ) ^ (h - 2) := pow_nonneg (Nat.cast_nonneg _) _
    rw [hext_eq]
    constructor
    · have h1 : 1 - δ ≤ (1 - δ₁) * (1 - δ₁) := by
        nlinarith only [h4δ₁_le, hδ₁_pos, sq_nonneg δ₁]
      calc (1 - δ) * D_rem * (m : ℝ) ^ (h - 2)
          ≤ ((1 - δ₁) * (1 - δ₁)) * D_rem * (m : ℝ) ^ (h - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hDrem_nonneg) hmpow_nonneg
        _ ≤ ((1 - δ₁) * (1 - ε / d₀) ^ (Na.card + Nb.card)) * D_rem * (m : ℝ) ^ (h - 2) := by
            have hcoef : (1 - δ₁) * (1 - δ₁) ≤ (1 - δ₁) * (1 - ε / d₀) ^ (Na.card + Nb.card) :=
              mul_le_mul_of_nonneg_left hpow_low (by linarith only [hδ₁_le1])
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef hDrem_nonneg) hmpow_nonneg
        _ = (1 - δ₁) * D'' * ((1 - ε / d₀) ^ Nb.card * Db *
              ((1 - ε / d₀) ^ Na.card * Da * (m : ℝ) ^ (h - 2))) := by
            rw [hD_rem_eq, pow_add]; ring
        _ ≤ (1 - δ₁) * D'' * ((1 - ε / d₀) ^ Nb.card * Db * P₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hP₁_bd.1
                (mul_nonneg (pow_nonneg h1sub_nonneg _) hDb_nonneg))
              (mul_nonneg (by linarith only [hδ₁_le1]) hD''_nonneg)
        _ ≤ (1 - δ₁) * D'' * P₂ :=
            mul_le_mul_of_nonneg_left hP₂_bd.1 (mul_nonneg (by linarith only [hδ₁_le1]) hD''_nonneg)
        _ ≤ (homs_uv.card : ℝ) := hsub_uv.1
    · have h1 : (1 + δ₁) * (1 + δ₁) ≤ 1 + δ := by
        nlinarith only [h4δ₁_le, hδ₁_pos, hδ₁_le1, sq_nonneg δ₁]
      calc (homs_uv.card : ℝ)
          ≤ (1 + δ₁) * D'' * P₂ := hsub_uv.2
        _ ≤ (1 + δ₁) * D'' * ((1 + ε / d₀) ^ Nb.card * Db * P₁) :=
            mul_le_mul_of_nonneg_left hP₂_bd.2 (mul_nonneg (by linarith only [hδ₁_pos]) hD''_nonneg)
        _ ≤ (1 + δ₁) * D'' * ((1 + ε / d₀) ^ Nb.card * Db *
              ((1 + ε / d₀) ^ Na.card * Da * (m : ℝ) ^ (h - 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hP₁_bd.2 (mul_nonneg (by positivity) hDb_nonneg))
              (mul_nonneg (by linarith only [hδ₁_pos]) hD''_nonneg)
        _ = ((1 + δ₁) * (1 + ε / d₀) ^ (Na.card + Nb.card)) * D_rem * (m : ℝ) ^ (h - 2) := by
            rw [hD_rem_eq, pow_add]; ring
        _ ≤ ((1 + δ₁) * (1 + δ₁)) * D_rem * (m : ℝ) ^ (h - 2) := by
            have hcoef : (1 + δ₁) * (1 + ε / d₀) ^ (Na.card + Nb.card) ≤ (1 + δ₁) * (1 + δ₁) :=
              mul_le_mul_of_nonneg_left hpow_high (by linarith only [hδ₁_pos])
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef hDrem_nonneg) hmpow_nonneg
        _ ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hDrem_nonneg) hmpow_nonneg
  -- Bound badEdges.card
  set S₁ : Finset (Fin n × Fin n) := B₁ ×ˢ U b₀
  set S₂ : Finset (Fin n × Fin n) :=
    (U a₀ \ B₁).biUnion (fun u ↦ (B₂ u).image (fun v ↦ (u, v)))
  have hbad_sub : badEdges ⊆ S₁ ∪ S₂ := by
    intro ⟨u, v⟩ he
    rcases Finset.mem_filter.mp he with ⟨huv, hbad⟩
    rcases G.mk_mem_interedges_iff.mp huv with ⟨huU, hvU, _⟩
    by_cases huB : u ∈ B₁
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨huB, hvU⟩)
    · refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huU, huB⟩, ?_⟩)
      by_contra hvnot
      have hvnot' : v ∉ B₂ u := fun hvB ↦ hvnot (Finset.mem_image.mpr ⟨v, hvB, rfl⟩)
      exact hbad (hgood_edge u v huv huB hvnot')
  have hcard_le : (badEdges.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    have : badEdges.card ≤ S₁.card + S₂.card :=
      le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le S₁ S₂)
    exact_mod_cast this
  have hS₁ : (S₁.card : ℝ) ≤ 2 * (h : ℝ) * ε * (m : ℝ) ^ 2 := by
    have hc : (S₁.card : ℝ) = (B₁.card : ℝ) * (m : ℝ) := by
      dsimp [S₁]
      rw [Finset.card_product, hU b₀, Nat.cast_mul]
    rw [hc]
    have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith only [hB₁_card, hnn]
  have hS₂ : (S₂.card : ℝ) ≤ 2 * (h : ℝ) * ε * (m : ℝ) ^ 2 := by
    have h1 : (S₂.card : ℝ) ≤ ∑ u ∈ U a₀ \ B₁, (((B₂ u).image (fun v ↦ (u, v))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ u ∈ U a₀ \ B₁,
        (((B₂ u).image (fun v ↦ (u, v))).card : ℝ) ≤ 2 * (h : ℝ) * ε * (m : ℝ) := by
      intro u hu
      have hi : ((B₂ u).image (fun v ↦ (u, v))).card ≤ (B₂ u).card := Finset.card_image_le
      exact le_trans (by exact_mod_cast hi) (hB₂_card u hu)
    have hcard_sdiff : ((U a₀ \ B₁).card : ℝ) ≤ (m : ℝ) := by
      have : (U a₀ \ B₁).card ≤ (U a₀).card := Finset.card_le_card Finset.sdiff_subset
      rw [hU a₀] at this
      exact_mod_cast this
    calc (S₂.card : ℝ)
        ≤ ∑ u ∈ U a₀ \ B₁, (((B₂ u).image (fun v ↦ (u, v))).card : ℝ) := h1
      _ ≤ ∑ _u ∈ U a₀ \ B₁, (2 * (h : ℝ) * ε * (m : ℝ)) := Finset.sum_le_sum h2
      _ = ((U a₀ \ B₁).card : ℝ) * (2 * (h : ℝ) * ε * (m : ℝ)) := by simp
      _ ≤ (m : ℝ) * (2 * (h : ℝ) * ε * (m : ℝ)) := by gcongr
      _ = 2 * (h : ℝ) * ε * (m : ℝ) ^ 2 := by ring
  have h4hε : 4 * (h : ℝ) * ε ≤ δ := by
    have h1 : ε * (4 * (h : ℝ) + 1) ≤ δ :=
      (le_div_iff₀ (by positivity : 0 < 4 * (h : ℝ) + 1)).mp hε_δ
    linarith only [h1, hε_pos]
  calc (badEdges.card : ℝ)
      ≤ 2 * (h : ℝ) * ε * (m : ℝ) ^ 2 + 2 * (h : ℝ) * ε * (m : ℝ) ^ 2 := by
        linarith only [hcard_le, hS₁, hS₂]
    _ = (4 * (h : ℝ) * ε) * (m : ℝ) ^ 2 := by ring
    _ ≤ δ * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4hε (sq_nonneg _)

theorem counting_lemma_edge_extensions {h : ℕ}
    (J : SimpleGraph (Fin h)) [DecidableRel J.Adj]
    {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (m : ℕ), 1 ≤ m → ∀ (U : Fin h → Finset (Fin n)),
        (∀ a, (U a).card = m) →
        (∀ a b, J.Adj a b → G.IsUniform ε (U a) (U b) ∧ d₀ ≤ (G.edgeDensity (U a) (U b) : ℝ)) →
        let D : ℝ := ∏ e ∈ J.edgeFinset, pairDensity G U e
        let homs : Finset (Fin h → Fin n) :=
          (Fintype.piFinset U).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
        ((1 - δ) * D * (m : ℝ) ^ h ≤ (homs.card : ℝ) ∧
          (homs.card : ℝ) ≤ (1 + δ) * D * (m : ℝ) ^ h) ∧
        ∀ (a₀ b₀ : Fin h), J.Adj a₀ b₀ →
          let D_rem : ℝ := ∏ e ∈ J.edgeFinset.erase s(a₀, b₀), pairDensity G U e
          let extCount : Fin n → Fin n → ℕ :=
            fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
          let badEdges : Finset (Fin n × Fin n) :=
            (G.interedges (U a₀) (U b₀)).filter (fun e ↦
              ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (h - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
                 (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2)))
          (badEdges.card : ℝ) ≤ δ * (m : ℝ) ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hcount₀⟩ := counting_lemma_subsets J zero_lt_one hd₀ hδ
  let adjPairs : Finset (Fin h × Fin h) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ J.Adj p.1 p.2)
  have hex : ∀ p ∈ adjPairs,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (m : ℕ), 1 ≤ m → ∀ (U : Fin h → Finset (Fin n)),
          (∀ a, (U a).card = m) →
          (∀ a b, J.Adj a b → G.IsUniform ε (U a) (U b) ∧ d₀ ≤ (G.edgeDensity (U a) (U b) : ℝ)) →
          let homs : Finset (Fin h → Fin n) :=
            (Fintype.piFinset U).filter (fun f ↦ ∀ a b, J.Adj a b → G.Adj (f a) (f b))
          let D_rem : ℝ := ∏ e ∈ J.edgeFinset.erase s(p.1, p.2), pairDensity G U e
          let extCount : Fin n → Fin n → ℕ :=
            fun u v ↦ (homs.filter (fun f ↦ f p.1 = u ∧ f p.2 = v)).card
          let badEdges : Finset (Fin n × Fin n) :=
            (G.interedges (U p.1) (U p.2)).filter (fun e ↦
              ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (h - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
                 (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (h - 2)))
          (badEdges.card : ℝ) ≤ δ * (m : ℝ) ^ 2 := by
    intro p hp
    exact counting_lemma_single_edge_extension J hd₀ hδ p.1 p.2 (Finset.mem_filter.mp hp).2
  choose εp hεp_pos hεp_spec using hex
  let epsVals : Finset ℝ :=
    insert ε₀ (adjPairs.attach.image (fun p ↦ εp p.1 p.2))
  have heps_ne : epsVals.Nonempty := Finset.insert_nonempty _ _
  set ε : ℝ := epsVals.min' heps_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hε₀_pos
    · rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
      exact hεp_pos p hp
  have hε_le₀ : ε ≤ ε₀ := Finset.min'_le epsVals ε₀ (Finset.mem_insert_self _ _)
  have hε_lep : ∀ (p : Fin h × Fin h) (hp : p ∈ adjPairs), ε ≤ εp p hp := by
    intro p hp
    refine Finset.min'_le epsVals (εp p hp) (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro n G _ m hm U hU hreg
  dsimp only
  constructor
  · have hres := hcount₀ G m hm U U hU (fun _ ↦ Subset.rfl)
      (fun a ↦ by rw [hU a, one_mul])
      (fun a b hab ↦ ⟨(hreg a b hab).1.mono hε_le₀, (hreg a b hab).2⟩)
    dsimp only at hres
    have hP : (∏ a : Fin h, ((U a).card : ℝ)) = (m : ℝ) ^ h := by
      simp [hU]
    rw [hP] at hres
    convert hres
  · intro a₀ b₀ hab₀
    have hp : (a₀, b₀) ∈ adjPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab₀⟩
    exact hεp_spec (a₀, b₀) hp G m hm U hU
      (fun a b hab ↦ ⟨(hreg a b hab).1.mono (hε_lep (a₀, b₀) hp), (hreg a b hab).2⟩)

end Ws59Regularity
