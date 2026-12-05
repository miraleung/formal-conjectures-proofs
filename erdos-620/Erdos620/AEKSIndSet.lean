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

public import Erdos620.Defs
public import Erdos620.AEKSBase

/-!
# From Triangle Mass to Independent Sets (AEKS Section 6)

This module formalizes Section 6 (Proposition 6.1) of the AEKS proof and the degree-threshold
deduction of the lower bound for Erdős Problem 620:

1. `exists_indepSet_of_triMass_bound`: Given a uniform triangle-mass bound
   `triMass H w ≤ B * edgeMass H w` for `potF`-maximizers on $K_r$-free graphs, every $K_r$-free
   graph on $n$ vertices with maximum degree at most $\Delta \ge 3$ has an independent set of size
   at least $n \log \Delta / (4 (3 + \frac{3}{2} B) \Delta)$.
2. `erdos_620_lower_of_triMass_bound`: Setting $\Delta = \sqrt{n \log n}$ and branching on whether
   a vertex of degree at least $\Delta$ exists yields a triangle-free induced subgraph of size
   $\Omega(\sqrt{n \log n})$ in every $K_4$-free graph on $n$ vertices.
-/

@[expose] public section

namespace Erdos620.AEKS

/-! ### Part 1: Elementary Real and Graph Weight Helpers -/

private lemma one_le_log_of_three_le {Δ : ℝ} (hΔ : 3 ≤ Δ) : 1 ≤ Real.log Δ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma log_le_one_add_quarter {t : ℝ} (ht : 0 < t) : Real.log t ≤ 1 + t / 4 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div ht.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h1
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp2
  linarith

private lemma sum_mul_nbhdWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, w v * nbhdWeight G w v = 2 * edgeMass G w := by
  unfold nbhdWeight edgeMass
  have h : ∑ v : V, w v * ∑ u : V, (if G.Adj v u then w u else 0) =
      ∑ v : V, ∑ u : V, (if G.Adj v u then w v * w u else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h]
  ring

private lemma sum_nbhdWeight_eq_sum_degree_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, nbhdWeight G w v = ∑ v : V, (G.degree v : ℝ) * w v := by
  unfold nbhdWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (∑ v : V, if G.Adj v u then w u else 0) =
      ∑ v : V, if G.Adj u v then w u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma wSum_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    wSum w (insert v (G.neighborFinset v)) = w v + nbhdWeight G w v := by
  unfold wSum nbhdWeight
  have hv_notMem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_insert hv_notMem]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-! ### Part 2: Closed-Neighborhood Deletion Cost and Weighted Average (6.2)–(6.3) -/

private lemma potF_sub_zero_on_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    let Av : Finset V := insert v (G.neighborFinset v)
    let q : V → ℝ := fun x => if x ∈ Av then 0 else w x
    potF G w - potF G q = wSum w Av + edgeMass G (fun x => if x ∈ Av then w x else 0) := by
  intro Av q
  have hq : ∀ x : V, 0 ≤ q x := fun x => by
    dsimp [q]
    split_ifs
    · exact le_rfl
    · exact hw.1 x
  have hsub := (potF_sub_eq_of_isMaxPotF G hw hq).2
  rw [hsub]
  congr 1
  · unfold wSum
    have hfilt : (Finset.univ.filter (fun x : V => x ∈ Av)) = Av := by
      ext x; simp
    have hsum : (∑ x : V, (q x * Real.log (q x / w x) - q x + w x)) =
        ∑ x : V, (if x ∈ Av then w x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [q]
      by_cases hx : x ∈ Av
      · simp [hx]
      · have hwx : 0 < w x := (isMaxPotF_pos_and_stationarity G hw x).1
        simp [hx, div_self hwx.ne']
    rw [hsum, ← Finset.sum_filter, hfilt]
  · unfold edgeMass
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [q]
    by_cases ha : a ∈ Av <;> by_cases hb : b ∈ Av <;> simp [ha, hb]

private lemma weighted_deletion_cost_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) :
    ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
      edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) ≤
    (∑ v : V, w v) + 4 * edgeMass G w + 3 * triMass G w := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hw_le1 : ∀ v : V, w v ≤ 1 := fun v => (isMaxPotF_pos_and_stationarity G hw v).2.1
  have hsplit :
      ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
        edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) =
      (∑ v : V, w v * wSum w (insert v (G.neighborFinset v))) +
      (∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  have hpart1 : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) ≤
      (∑ v : V, w v) + 2 * edgeMass G w := by
    have heq : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) =
        (∑ v : V, w v * w v) + ∑ v : V, w v * nbhdWeight G w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [wSum_closedNbhd G w v]
      ring
    rw [heq, sum_mul_nbhdWeight_eq G w]
    have hsq : ∑ v : V, w v * w v ≤ ∑ v : V, w v :=
      Finset.sum_le_sum fun v _ => by nlinarith [hw_pos v, hw_le1 v]
    linarith
  have hpart2 :
      ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) ≤
      2 * edgeMass G w + 3 * triMass G w := by
    have hrearr :
        ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) := by
      unfold edgeMass
      have h1 :
          ∑ v : V, w v * ((1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) then w a else 0) *
              (if b ∈ insert v (G.neighborFinset v) then w b else 0)
            else 0) =
          (1 / 2 : ℝ) * ∑ v : V, ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
                then w v * (w a * w b) else 0)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, mul_comm (w v) (1 / 2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hadj : G.Adj a b
        · simp only [hadj, ↓reduceIte]
          by_cases ha : a ∈ insert v (G.neighborFinset v) <;>
            by_cases hb : b ∈ insert v (G.neighborFinset v) <;> simp [ha, hb]
        · simp [hadj]
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hadj : G.Adj a b
      · simp [hadj]
      · simp [hadj]
    rw [hrearr]
    have hinner : ∀ a b : V, G.Adj a b →
        ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
          then w v * (w a * w b) else 0) =
        w a * (w a * w b) + w b * (w a * w b) + w a * w b * commonWeight G w a b := by
      intro a b hab
      have hne : a ≠ b := G.ne_of_adj hab
      have hpt : ∀ v : V,
          (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
            then w v * (w a * w b) else 0) =
          (if v = a then w a * (w a * w b) else 0) +
          (if v = b then w b * (w a * w b) else 0) +
          (if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) := by
        intro v
        by_cases hva : v = a
        · subst hva
          have ha_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
          have hb_mem : b ∈ insert v (G.neighborFinset v) :=
            Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hab)
          simp [ha_mem, hb_mem, hne]
        · by_cases hvb : v = b
          · subst hvb
            have ha_mem : a ∈ insert v (G.neighborFinset v) :=
              Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hab.symm)
            have hb_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
            simp [ha_mem, hb_mem, hne.symm]
          · have hiff : (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)) ↔
                (G.Adj a v ∧ G.Adj b v) := by
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Ne.symm hva,
                Ne.symm hvb, false_or]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
            rw [ite_eq_right hva, ite_eq_right hvb, zero_add, zero_add, if_congr hiff rfl rfl]
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : (∑ v : V, if v = a then w a * (w a * w b) else 0) = w a * (w a * w b) := by simp
      have h2 : (∑ v : V, if v = b then w b * (w a * w b) else 0) = w b * (w a * w b) := by simp
      have h3 : (∑ v : V, if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) =
          w a * w b * commonWeight G w a b := by
        unfold commonWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h1, h2, h3]
    have hsum_eq :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) +
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * w b * commonWeight G w a b else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : G.Adj a b
      · simp only [hab, ↓reduceIte, hinner a b hab]
      · simp [hab]
    rw [hsum_eq, sum_edge_commonWeight_eq G w]
    have hdeg_term :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
        2 * edgeMass G w := by
      unfold edgeMass
      have hbound :
          ∑ a : V, ∑ b : V, (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · have hab_pos : 0 ≤ w a * w b := mul_nonneg (hw_pos a).le (hw_pos b).le
          nlinarith [hw_le1 a, hw_le1 b]
        · exact le_rfl
      have hfactor :
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) =
          2 * ∑ a : V, ∑ b : V, (if G.Adj a b then w a * w b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      linarith
    linarith
  linarith

/-! ### Part 3: Entropy-Degree Bounds (6.4)–(6.5) -/

private lemma two_mul_edgeMass_le_weight_mul_log_delta
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {w : Fin n → ℝ} (hw : IsMaxPotF G w) {Δ : ℝ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    2 * edgeMass G w ≤ (∑ v : Fin n, w v) * Real.log Δ := by
  set W : ℝ := ∑ v : Fin n, w v
  have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hstat : ∀ v : Fin n, Real.log (1 / w v) = nbhdWeight G w v :=
    fun v => (isMaxPotF_pos_and_stationarity G hw v).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- Step 1: n * log (n / W) ≤ ∑ v, log (1 / w v) ≤ Δ * W
  have hlog_sum_ge : (n : ℝ) * Real.log ((n : ℝ) / W) ≤ ∑ v : Fin n, Real.log (1 / w v) := by
    have hpt : ∀ v : Fin n,
        Real.log ((n : ℝ) / W) - Real.log (1 / w v) ≤ ((n : ℝ) / W) * w v - 1 := fun v => by
      have hpos : 0 < ((n : ℝ) / W) * w v := mul_pos (div_pos hn_pos hW_pos) (hw_pos v)
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_mul (div_pos hn_pos hW_pos).ne' (hw_pos v).ne'] at hle
      rw [one_div, Real.log_inv]
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hcancel : (n : ℝ) / W * W = (n : ℝ) := div_mul_cancel₀ _ hW_pos.ne'
    linarith
  have hlog_sum_le : ∑ v : Fin n, Real.log (1 / w v) ≤ Δ * W := by
    calc ∑ v : Fin n, Real.log (1 / w v)
        = ∑ v : Fin n, nbhdWeight G w v := Finset.sum_congr rfl fun v _ => hstat v
      _ = ∑ v : Fin n, (G.degree v : ℝ) * w v := sum_nbhdWeight_eq_sum_degree_mul G w
      _ ≤ ∑ v : Fin n, Δ * w v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hdeg v) (hw_pos v).le
      _ = Δ * W := by rw [← Finset.mul_sum]
  -- Step 2: Deduce n / W ≤ Δ
  have hnW_le_Δ : (n : ℝ) / W ≤ Δ := by
    by_contra hgt
    push Not at hgt
    have hΔ_pos : 0 < Δ := by linarith
    have h1_le : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
    have hlog_lt : Real.log Δ < Real.log ((n : ℝ) / W) := Real.log_lt_log hΔ_pos hgt
    have h1_lt : 1 < Real.log ((n : ℝ) / W) := lt_of_le_of_lt h1_le hlog_lt
    have hΔW_lt : Δ * W < (n : ℝ) := (lt_div_iff₀ hW_pos).mp hgt
    have hn_lt : (n : ℝ) < (n : ℝ) * Real.log ((n : ℝ) / W) := by nlinarith
    linarith
  -- Step 3: 2 * edgeMass G w ≤ W * log (n / W)
  have hedge_le : 2 * edgeMass G w ≤ W * Real.log ((n : ℝ) / W) := by
    have h2M : 2 * edgeMass G w = ∑ v : Fin n, w v * Real.log (1 / w v) := by
      rw [← sum_mul_nbhdWeight_eq G w]
      exact Finset.sum_congr rfl fun v _ => by rw [hstat v]
    have hpt : ∀ v : Fin n,
        w v * Real.log (1 / w v) - w v * Real.log ((n : ℝ) / W) ≤ W / (n : ℝ) - w v := fun v => by
      have hpos : 0 < W / ((n : ℝ) * w v) := div_pos hW_pos (mul_pos hn_pos (hw_pos v))
      have hle := Real.log_le_sub_one_of_pos hpos
      have hratio : W / ((n : ℝ) * w v) = (1 / w v) / ((n : ℝ) / W) := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      rw [hratio, Real.log_div (one_div_pos.mpr (hw_pos v)).ne' (div_pos hn_pos hW_pos).ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (hw_pos v).le
      have hrhs : w v * ((1 / w v) / ((n : ℝ) / W) - 1) = W / (n : ℝ) - w v := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcancel : (n : ℝ) * (W / (n : ℝ)) = W := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  -- Step 4: Combine with log (n / W) ≤ log Δ
  have hlog_mono : Real.log ((n : ℝ) / W) ≤ Real.log Δ :=
    Real.log_le_log (div_pos hn_pos hW_pos) hnW_le_Δ
  exact hedge_le.trans (mul_le_mul_of_nonneg_left hlog_mono hW_pos.le)

/-! ### Part 4: Proposition 6.1 (Potential Induction and Constant Test Weight) -/

private lemma exists_indepSet_potF_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree r → (∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) →
      ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
        ∀ w : Fin n → ℝ, IsMaxPotF G w →
          potF G w / ((3 + (3 / 2 : ℝ) * B) * Real.log Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hKr hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨∅, by simp [SimpleGraph.IsIndepSet], fun w _ => ?_⟩
      have hpot0 : potF G w = 0 := by
        unfold potF edgeMass
        simp
      simp [hpot0]
    · obtain ⟨w, hw⟩ := exists_isMaxPotF G
      set W : ℝ := ∑ v : Fin n, w v
      have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
      have hW_pos : 0 < W :=
        Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      -- Bound the weighted sum of deletion costs by W * (D * log Δ)
      have hsum_cost_le :
          ∑ v : Fin n, w v * (potF G w -
            potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) ≤
          W * (D * Real.log Δ) := by
        have heq :
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) =
            ∑ v : Fin n, w v * (wSum w (insert v (G.neighborFinset v)) +
              edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) :=
          Finset.sum_congr rfl fun v _ => by rw [potF_sub_zero_on_closedNbhd G hw v]
        rw [heq]
        have hstep1 := weighted_deletion_cost_sum_le G hw
        have htri := hTri G w hKr hw
        have h2M := two_mul_edgeMass_le_weight_mul_log_delta hn G hw hΔ hdeg
        have hcoeff_nonneg : 0 ≤ 2 + (3 / 2 : ℝ) * B := by linarith
        have hW_le : W ≤ W * Real.log Δ := by nlinarith
        have hM_term : (4 + 3 * B) * edgeMass G w ≤ (2 + (3 / 2 : ℝ) * B) * (W * Real.log Δ) := by
          have : (4 + 3 * B) * edgeMass G w = (2 + (3 / 2 : ℝ) * B) * (2 * edgeMass G w) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h2M hcoeff_nonneg
        have hD_def : D = 3 + (3 / 2 : ℝ) * B := rfl
        nlinarith
      -- Pick a vertex v with deletion cost ≤ D * log Δ
      have hex_v : ∃ v : Fin n,
          potF G w - potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x) ≤
          D * Real.log Δ := by
        by_contra hall
        push Not at hall
        have hlt : ∑ v : Fin n, w v * (D * Real.log Δ) <
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            fun v _ => mul_lt_mul_of_pos_left (hall v) (hw_pos v)
        rw [← Finset.sum_mul] at hlt
        linarith
      obtain ⟨v, hv_cost⟩ := hex_v
      set Av : Finset (Fin n) := insert v (G.neighborFinset v)
      set q : Fin n → ℝ := fun x => if x ∈ Av then 0 else w x
      set R : Finset (Fin n) := Finset.univ \ Av
      set m : ℕ := R.card
      have hm_lt : m < n := by
        have hv_mem : v ∈ Av := Finset.mem_insert_self _ _
        have hsub : R ⊆ Finset.univ.erase v := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hv_mem), Finset.mem_univ x⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
        omega
      let e : {x : Fin n // x ∈ R} ≃ Fin m :=
        Fintype.equivFinOfCardEq (by simp [m])
      let ι : Fin m → Fin n := fun i => (e.symm i).1
      have hι_mem : ∀ i : Fin m, ι i ∈ R := fun i => (e.symm i).2
      have hι_inj : Function.Injective ι := fun i j hij =>
        e.symm.injective (Subtype.ext hij)
      let H : SimpleGraph (Fin m) :=
        { Adj := fun i j => G.Adj (ι i) (ι j)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
      let : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (ι i) (ι j)))
      have hHKr : H.CliqueFree r := by
        intro t ht
        refine hKr (t.image ι) ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hxy (congrArg ι h)
          exact ht.1 hi hj hij
        · rw [Finset.card_image_of_injective t hι_inj]
          exact ht.2
      have hHdeg : ∀ i : Fin m, (H.degree i : ℝ) ≤ Δ := fun i => by
        have hsub : (H.neighborFinset i).image ι ⊆ G.neighborFinset (ι i) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact (G.mem_neighborFinset (ι i) (ι j)).mpr ((H.mem_neighborFinset i j).mp hj)
        have hle : H.degree i ≤ G.degree (ι i) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree,
            ← Finset.card_image_of_injective (H.neighborFinset i) hι_inj]
          exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle).trans (hdeg (ι i))
      -- Compare potF G q with potF H (w ∘ ι)
      have hpot_eq : potF G q = potF H (fun i => w (ι i)) := by
        have hbij_sum : ∀ f : Fin n → ℝ, (∀ x ∈ Av, f x = 0) →
            (∑ x : Fin n, f x) = ∑ i : Fin m, f (ι i) := fun f hf => by
          have h1 : (∑ x : Fin n, f x) = ∑ x ∈ R, f x := by
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            intro x _ hxR
            have hxAv : x ∈ Av := by
              by_contra hnot
              exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            exact hf x hxAv
          rw [h1]
          symm
          refine Finset.sum_bij (fun i _ => ι i) (fun i _ => hι_mem i)
            (fun i₁ _ i₂ _ h => hι_inj h)
            (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by
              change (e.symm (e ⟨x, hx⟩)).1 = x
              rw [e.symm_apply_apply]⟩)
            (fun _ _ => rfl)
        unfold potF edgeMass
        congr 1
        · rw [hbij_sum (fun x => q x * (1 - Real.log (q x))) (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnotAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          simp [q, hnotAv]
        · congr 1
          rw [hbij_sum (fun x => ∑ y : Fin n, if G.Adj x y then q x * q y else 0)
            (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hbij_sum (fun y => if G.Adj (ι i) y then q (ι i) * q y else 0)
            (fun y hy => by simp [q, hy])]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
          simp [q, hi_notAv, hj_notAv, H]
      -- Apply induction hypothesis to H
      obtain ⟨S', hS'_ind, hS'_card⟩ := ih m hm_lt H hHKr hHdeg
      obtain ⟨wH, hwH⟩ := exists_isMaxPotF H
      have hq_le_wH : potF G q ≤ potF H wH := by
        rw [hpot_eq]
        exact hwH.2 (fun i => w (ι i)) (fun i => (hw_pos (ι i)).le)
      -- Adjoin v to S'.image ι
      refine ⟨insert v (S'.image ι), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image] at hx hy
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · rcases hy with rfl | ⟨j, _, rfl⟩
          · exact (hxy rfl).elim
          · intro hadj
            have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
            exact hj_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset x (ι j)).mpr hadj))
        · rcases hy with rfl | ⟨j, hj, rfl⟩
          · intro hadj
            have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
            exact hi_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset y (ι i)).mpr hadj.symm))
          · have hij : i ≠ j := fun h => hxy (congrArg ι h)
            exact hS'_ind hi hj hij
      · intro w' hw'
        have hpot_w'_eq : potF G w' = potF G w :=
          le_antisymm (hw.2 w' hw'.1) (hw'.2 w hw.1)
        rw [hpot_w'_eq]
        have hv_notMem : v ∉ S'.image ι := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          exact hi_notAv (hi ▸ Finset.mem_insert_self v (G.neighborFinset v))
        have hcard : ((insert v (S'.image ι)).card : ℝ) = (S'.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_image_of_injective S' hι_inj]
          push_cast
          ring
        rw [hcard]
        have hS'_bound := hS'_card wH hwH
        have hdiv : potF G w / (D * Real.log Δ) ≤ potF G q / (D * Real.log Δ) + 1 := by
          rw [div_le_iff₀ hDlog_pos]
          have h1 : (potF G q / (D * Real.log Δ) + 1) * (D * Real.log Δ) =
              potF G q + D * Real.log Δ := by
            field_simp [hDlog_pos.ne']
          linarith
        have hq_div : potF G q / (D * Real.log Δ) ≤ potF H wH / (D * Real.log Δ) :=
          div_le_div_of_nonneg_right hq_le_wH hDlog_pos.le
        linarith

/-- Proposition 6.1 (AEKS): Given a uniform triangle-mass bound `triMass H w ≤ B * edgeMass H w`
for `potF`-maximizers on $K_r$-free graphs, every $K_r$-free graph on `n` vertices with maximum
degree at most `Δ ≥ 3` has an independent set of size at least
`n * log Δ / (4 * (3 + 3/2 * B) * Δ)`. -/
theorem exists_indepSet_of_triMass_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hKr : G.CliqueFree r) (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
      (n : ℝ) * Real.log Δ / (4 * (3 + (3 / 2 : ℝ) * B) * Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hlogΔ_pos : 0 < Real.log Δ := by linarith
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos hlogΔ_pos
  obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_potF_bound hB hΔ hTri n G hKr hdeg
  obtain ⟨w, hw⟩ := exists_isMaxPotF G
  refine ⟨S, hS_ind, ?_⟩
  -- Constant test weight p = log Δ / Δ
  set p : ℝ := Real.log Δ / Δ
  have hp_pos : 0 < p := div_pos hlogΔ_pos hΔ_pos
  have hedge_p : edgeMass G (fun _ => p) ≤ (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
    unfold edgeMass
    have hsum : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0) ≤
        (n : ℝ) * (Δ * (p * p)) := by
      calc ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0)
          = ∑ u : Fin n, (G.degree u : ℝ) * (p * p) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 2
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1
            ext v
            simp [SimpleGraph.mem_neighborFinset]
        _ ≤ ∑ _u : Fin n, Δ * (p * p) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
        _ = (n : ℝ) * (Δ * (p * p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hpot_p : (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) ≤ potF G (fun _ => p) := by
    have hpot_def : potF G (fun _ => p) =
        (n : ℝ) * (p * (1 - Real.log p)) - edgeMass G (fun _ => p) := by
      unfold potF
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlog_p : Real.log p = Real.log (Real.log Δ) - Real.log Δ :=
      Real.log_div hlogΔ_pos.ne' hΔ_pos.ne'
    have hΔp : Δ * p = Real.log Δ := mul_div_cancel₀ _ hΔ_pos.ne'
    have hloglog := log_le_one_add_quarter hlogΔ_pos
    have hbracket : (1 / 4 : ℝ) * Real.log Δ ≤ 1 - Real.log p - Δ * p / 2 := by
      rw [hlog_p, hΔp]
      linarith
    have hnp_nonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp_pos.le
    have hmul := mul_le_mul_of_nonneg_left hbracket hnp_nonneg
    have hlhs : (n : ℝ) * p * ((1 / 4 : ℝ) * Real.log Δ) =
        (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) := by
      dsimp [p]
      field_simp [hΔ_pos.ne']
    have hrhs : (n : ℝ) * p * (1 - Real.log p - Δ * p / 2) =
        (n : ℝ) * (p * (1 - Real.log p)) - (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
      ring
    linarith
  have hp_le_w : potF G (fun _ => p) ≤ potF G w := hw.2 (fun _ => p) (fun _ => hp_pos.le)
  have hbound : (n : ℝ) * Real.log Δ / (4 * D * Δ) ≤ potF G w / (D * Real.log Δ) := by
    have hEq : (n : ℝ) * Real.log Δ / (4 * D * Δ) =
        ((n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ)) / (D * Real.log Δ) := by
      field_simp [hD_pos.ne', hΔ_pos.ne', hlogΔ_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (hpot_p.trans hp_le_w) hDlog_pos.le
  exact hbound.trans (hS_card w hw)

/-! ### Part 5: Degree-Threshold Deduction for Erdős Problem 620 -/

/-- From a uniform triangle-mass bound on $K_4$-free graphs, every $K_4$-free graph on `n` vertices
(for all sufficiently large `n`) contains a triangle-free vertex set of size
`Ω(√(n log n))`. -/
theorem erdos_620_lower_of_triMass_bound
    {B : ℝ} (hB : 0 ≤ B)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree 4 → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧
          c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  refine ⟨1 / (8 * D), by positivity, Filter.eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set Δ : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hΔ_sq : Δ ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (mul_nonneg hn_pos.le hlogn_pos.le)
  have hΔ_ge3 : 3 ≤ Δ := by
    have h9 : (9 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc (3 : ℝ) = Real.sqrt 9 := by norm_num
      _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt h9
  have hΔ_pos : 0 < Δ := by linarith
  have hhalf_logn : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log Δ := by
    have hn_le : (n : ℝ) ≤ Δ ^ 2 := by nlinarith
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (Δ ^ 2) := Real.log_le_log hn_pos hn_le
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  intro G hK4
  classical
  by_cases hhigh : ∃ v : Fin n, Δ ≤ (G.degree v : ℝ)
  · obtain ⟨v, hv⟩ := hhigh
    refine ⟨G.neighborFinset v, ?_, ?_⟩
    · intro t htS ht
      have hv_notMem : v ∉ t := by
        intro hvt
        have hv_nbhd : v ∈ G.neighborFinset v := Finset.mem_coe.mp (htS hvt)
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv_nbhd)
      refine hK4 (insert v t) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (G.mem_neighborFinset x y).mp (Finset.mem_coe.mp (htS hy))
        · rcases hy with rfl | hy
          · exact ((G.mem_neighborFinset y x).mp (Finset.mem_coe.mp (htS hx))).symm
          · exact ht.1 hx hy hxy
      · rw [Finset.card_insert_of_notMem hv_notMem, ht.2]
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hc_le1 : 1 / (8 * D) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  · push Not at hhigh
    have hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ := fun v => (hhigh v).le
    obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_of_triMass_bound hB hΔ_ge3 hTri G hK4 hdeg
    refine ⟨S, ?_, ?_⟩
    · intro t htS ht
      have h1lt : 1 < t.card := by
        have hcard : t.card = 3 := ht.2
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      exact hS_ind (htS hx) (htS hy) hxy (ht.1 hx hy hxy)
    · have hcalc : 1 / (8 * D) * Δ ≤ (n : ℝ) * Real.log Δ / (4 * D * Δ) := by
        have hstep1 : 1 / (8 * D) * Δ = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) / (4 * D * Δ) := by
          have hsq' : (n : ℝ) * Real.log (n : ℝ) = Δ * Δ := by linarith [hΔ_sq]
          field_simp [hD_pos.ne', hΔ_pos.ne']
          linarith
        rw [hstep1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf_logn hn_pos.le) (by positivity)
      exact hcalc.trans hS_card

end Erdos620.AEKS
