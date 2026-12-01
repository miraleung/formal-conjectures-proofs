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

public import Erdos643PartsI.Rank3
public import Mathlib

/-!
# Rank t = 3 Section 3 Structural Reductions
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: Rank3Sec3 === -/
section Mod_Rank3Sec3
set_option maxHeartbeats 800000

namespace Erdos643Rank3

open scoped BigOperators
open Finset

namespace TriGraph

variable {V : Type*} [DecidableEq V]

/- ### Helper lemmas -/

lemma isActive_symm (K : TriGraph V) {i j : Fin 3} :
    K.isActive i j ↔ K.isActive j i := by
  unfold isActive
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩

lemma not_isActive_self (K : TriGraph V) (i : Fin 3) : ¬ K.isActive i i :=
  fun h => h.1 rfl

/-- Permutation of `Fin 3` mapping `0 ↦ i`, `1 ↦ j`, `2 ↦ k` for distinct `i, j, k`. -/
noncomputable def permOfTriple {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![i, j, k] (by
    revert hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide)

@[simp]
lemma permOfTriple_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    permOfTriple hij hik hjk 0 = i := rfl

@[simp]
lemma permOfTriple_one {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    permOfTriple hij hik hjk 1 = j := rfl

@[simp]
lemma permOfTriple_two {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    permOfTriple hij hik hjk 2 = k := rfl

lemma Phi_eq_noIsolates {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates) :
    K.Phi =
      (1 / (((K.parts 0).card : ℚ) + 1) +
       1 / (((K.parts 1).card : ℚ) + 1) +
       1 / (((K.parts 2).card : ℚ) + 1)) +
      (((K.switches 0).card : ℚ) + (K.switches 1).card + (K.switches 2).card) / 6 +
      ((1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 1, (1 : ℚ) / (K.deg (0, x) + 1) +
       (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1)) +
      ((1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 2, (1 : ℚ) / (K.deg (0, x) + 1) +
       (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1)) +
      ((1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) +
       (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1)) := by
  unfold Phi
  rw [Fin.sum_univ_three, sum_verts_eq_sum_parts, Fin.sum_univ_three]
  rw [sum_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)]
  rw [sum_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)]
  rw [sum_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)]
  have hs0 := sum_switches_contrib hK 0
  have hs1 := sum_switches_contrib hK 1
  have hs2 := sum_switches_contrib hK 2
  linarith

lemma sum_ord_nonneg (K : TriGraph V) (i j : Fin 3) :
    (0 : ℚ) ≤ (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun x _ => div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos (K.deg (i, x))))

lemma inactive_cauchy_val {K : TriGraph V} {i j : Fin 3} (r d : ℕ) (c : ℚ)
    (hr : (K.ordClass i j).card = r) (hd : (K.switches j).card - (K.switches i).card = d)
    (hbound : ((K.ordClass i j).card : ℚ) ^ 2 /
      (2 * (((K.ordClass i j).card : ℚ) + ((K.switches j).card - (K.switches i).card : ℕ))) ≤
      (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1))
    (hc : c ≤ (r : ℚ) ^ 2 / (2 * ((r : ℚ) + (d : ℕ)))) :
    c ≤ (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
  rw [hr, hd] at hbound
  exact le_trans hc hbound

lemma sum_swDeg_le_switches {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3} (hij : i ≠ j) :
    ∑ x ∈ K.ordClass i j, K.swDeg (i, x) ≤ (K.switches j).card := by
  rw [sum_swDeg_ordClass hK hij]
  exact Nat.sub_le _ _

lemma swDeg_zero_of_switches_empty {K : TriGraph V} {i j : Fin 3}
    (hem : K.switches j = ∅) {x : V} (hx : x ∈ K.ordClass i j) :
    K.swDeg (i, x) = 0 := by
  unfold swDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hsw
  obtain ⟨hw1, hmem⟩ := nbr_of_ordClass_mem K hx hw
  rcases hmem with h1 | h2
  · rw [hem] at h1; exact notMem_empty _ h1
  · have hsw' : K.isSwitch (j, w.2) := by
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rwa [this]
    have hmem_sw : w.2 ∈ K.switches j := mem_filter.2 ⟨(mem_filter.1 h2).1, hsw'⟩
    rw [hem] at hmem_sw; exact notMem_empty _ hmem_sw

lemma ordClass_zero_swDeg_bound (K : TriGraph V) {i j : Fin 3}
    (h0 : ∀ x ∈ K.ordClass i j, K.swDeg (i, x) = 0) :
    ((K.ordClass i j).card : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + 1)) ≤
      (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
  have h1 : ∀ x ∈ K.ordClass i j,
      (1 : ℚ) / (((K.ordClass j i).card : ℚ) + 1) ≤ (1 : ℚ) / (K.deg (i, x) + 1) := by
    intro x hx
    have hd := ordClass_deg_le K hx
    rw [h0 x hx, add_zero] at hd
    have hd' : (K.deg (i, x) : ℚ) ≤ (K.ordClass j i).card := by exact_mod_cast hd
    rw [div_le_div_iff₀ (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)]
    linarith
  have hs := Finset.sum_le_sum h1
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have heq : ((K.ordClass i j).card : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + 1)) =
      (1 / 2 : ℚ) * (((K.ordClass i j).card : ℚ) * (1 / (((K.ordClass j i).card : ℚ) + 1))) := by
    field_simp
  rw [heq]
  linarith

lemma ordClass_single_target_bound (K : TriGraph V) {i j : Fin 3} (hact : K.isActive i j)
    (n : ℕ)
    (hconc : ∃ x0 ∈ K.ordClass i j,
      (∀ x ∈ K.ordClass i j, x ≠ x0 → K.swDeg (i, x) = 0) ∧ K.swDeg (i, x0) ≤ n) :
    (((K.ordClass i j).card : ℚ) - 1) / (2 * (((K.ordClass j i).card : ℚ) + 1)) +
      1 / (2 * (((K.ordClass j i).card : ℚ) + n + 1)) ≤
    (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
  obtain ⟨x0, hx0, hrest, hle⟩ := hconc
  rw [← Finset.add_sum_erase _ _ hx0]
  have hx0_deg : (K.deg (i, x0) : ℚ) ≤ (K.ordClass j i).card + n := by
    have := ordClass_deg_le K hx0
    exact_mod_cast le_trans this (Nat.add_le_add_left hle _)
  have hpos_jn : (0 : ℚ) < ((K.ordClass j i).card : ℚ) + n + 1 := by
    have h1 : (0 : ℚ) ≤ (K.ordClass j i).card := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
    linarith
  have hx0_b : (1 : ℚ) / (((K.ordClass j i).card : ℚ) + n + 1) ≤ (1 : ℚ) / (K.deg (i, x0) + 1) := by
    rw [div_le_div_iff₀ hpos_jn (Nat.cast_add_one_pos _)]
    linarith
  have hrest_b :
      ∑ x ∈ (K.ordClass i j).erase x0, (1 : ℚ) / (((K.ordClass j i).card : ℚ) + 1) ≤
      ∑ x ∈ (K.ordClass i j).erase x0, (1 : ℚ) / (K.deg (i, x) + 1) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hxm := (mem_erase.1 hx).2
    have hne := (mem_erase.1 hx).1
    have hd := ordClass_deg_le K hxm
    rw [hrest x hxm hne, add_zero] at hd
    have hd' : (K.deg (i, x) : ℚ) ≤ (K.ordClass j i).card := by exact_mod_cast hd
    rw [div_le_div_iff₀ (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)]
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hx0] at hrest_b
  have ha1 : 1 ≤ (K.ordClass i j).card := Finset.card_pos.2 hact.2.1
  have hcast : (((K.ordClass i j).card - 1 : ℕ) : ℚ) = ((K.ordClass i j).card : ℚ) - 1 := by
    rw [Nat.cast_sub ha1, Nat.cast_one]
  rw [hcast] at hrest_b
  have hr1 : (((K.ordClass i j).card : ℚ) - 1) / (2 * (((K.ordClass j i).card : ℚ) + 1)) =
      (1 / 2 : ℚ) * ((((K.ordClass i j).card : ℚ) - 1) * (1 / (((K.ordClass j i).card : ℚ) + 1))) := by
    field_simp
  have hr2 : (1 : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + n + 1)) =
      (1 / 2 : ℚ) * (1 / (((K.ordClass j i).card : ℚ) + n + 1)) := by
    field_simp
  linarith

lemma hconc_of_switches_le_one {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3}
    (hact : K.isActive i j) (hsw : (K.switches j).card ≤ 1) :
    ∃ x0 ∈ K.ordClass i j,
      (∀ x ∈ K.ordClass i j, x ≠ x0 → K.swDeg (i, x) = 0) ∧ K.swDeg (i, x0) ≤ 1 := by
  have hsum : ∑ x ∈ K.ordClass i j, K.swDeg (i, x) ≤ 1 :=
    le_trans (sum_swDeg_le_switches hK hact.1) hsw
  by_cases hex : ∃ x0 ∈ K.ordClass i j, 0 < K.swDeg (i, x0)
  · obtain ⟨x0, hx0, hpos⟩ := hex
    refine ⟨x0, hx0, ?_, ?_⟩
    · intro x hx hne
      have hsub : ({x, x0} : Finset V) ⊆ K.ordClass i j := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 := Finset.sum_le_sum_of_subset (f := fun z => K.swDeg (i, z)) hsub
      rw [Finset.sum_pair hne] at h2
      omega
    · have h1 := Finset.single_le_sum (f := fun z => K.swDeg (i, z)) (fun _ _ => Nat.zero_le _) hx0
      omega
  · push Not at hex
    obtain ⟨x0, hx0⟩ := hact.2.1
    exact ⟨x0, hx0, fun x hx _ => Nat.eq_zero_of_le_zero (hex x hx), by have := hex x0 hx0; omega⟩

lemma hconc_of_common_target {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3}
    (hact : K.isActive i j) {y : V}
    (hcomm : ∀ s ∈ K.switches j, K.isSwitchTarget j s y) :
    ∃ x0 ∈ K.ordClass i j,
      (∀ x ∈ K.ordClass i j, x ≠ x0 → K.swDeg (i, x) = 0) ∧
      K.swDeg (i, x0) ≤ (K.switches j).card := by
  have hzero : ∀ x ∈ K.ordClass i j, x ≠ y → K.swDeg (i, x) = 0 := by
    intro x hx hne
    unfold swDeg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hsw
    obtain ⟨hw1, _⟩ := nbr_of_ordClass_mem K hx hw
    have hw_adj : K.adj (j, w.2) (i, x) := by
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rw [this]; exact K.adj_symm _ _ ((mem_nbrs K _ _).1 hw)
    have hsw_j : w.2 ∈ K.switches j := by
      refine mem_filter.2 ⟨(K.adj_mem _ _ hw_adj).1, ?_⟩
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rwa [this]
    have ht := hcomm w.2 hsw_j
    have hxy : x = y := switch_unique_nbr_in_part hK (mem_filter.1 hsw_j).2 hw_adj (ht.2 i hact.1)
    exact hne hxy
  by_cases hy : y ∈ K.ordClass i j
  · refine ⟨y, hy, hzero, ?_⟩
    exact le_trans
      (Finset.single_le_sum (f := fun z => K.swDeg (i, z)) (fun _ _ => Nat.zero_le _) hy)
      (sum_swDeg_le_switches hK hact.1)
  · obtain ⟨x0, hx0⟩ := hact.2.1
    have hne : x0 ≠ y := fun h => hy (h ▸ hx0)
    refine ⟨x0, hx0, fun x hx _ => hzero x hx (fun h => hy (h ▸ hx)), ?_⟩
    rw [hzero x0 hx0 hne]; exact Nat.zero_le _

lemma not_hasSixCycle_swEdgeCount_zero {K : TriGraph V} (hK : K.IsExact)
    (hno6 : ¬ K.HasSixCycle) {i j : Fin 3}
    (h2 : 2 ≤ (K.switches i).card ∨ 2 ≤ (K.switches j).card) :
    K.swEdgeCount i j = 0 := by
  by_contra hne
  have hpos : 0 < (K.swMatched i j).card := Nat.pos_of_ne_zero hne
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  obtain ⟨hxsw, y, hysw, hadj⟩ := mem_filter.1 hx
  rcases h2 with h2i | h2j
  · exact hno6 (lem_six_cycle hK h2i hxsw hysw hadj)
  · exact hno6 (lem_six_cycle hK h2j hysw hxsw (K.adj_symm _ _ hadj))

lemma inactive_not_sixCycle_switch_le {K : TriGraph V} (hK : K.IsExact)
    (hno6 : ¬ K.HasSixCycle) {i j : Fin 3} (hij : i ≠ j) (hin : ¬ K.isActive i j) :
    ¬ (2 ≤ (K.switches i).card ∧ 1 ≤ (K.switches j).card) := by
  rintro ⟨h2i, h1j⟩
  have hm := lem_inactive_matching hK hij hin
  have h0 := not_hasSixCycle_swEdgeCount_zero hK hno6 (j := j) (Or.inl h2i)
  omega

lemma hasSixCycle_swDeg_zero {K : TriGraph V} (h6 : K.HasSixCycle) {i j : Fin 3} {x : V}
    (hx : x ∈ K.ordClass i j) : K.swDeg (i, x) = 0 := by
  unfold swDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hsw
  have hwx : (i, x) ∈ K.nbrs w := (mem_nbrs K _ _).2 (K.adj_symm _ _ ((mem_nbrs K _ _).1 hw))
  have hwv : w ∈ K.verts := (mem_verts K w).2 (K.adj_mem _ _ ((mem_nbrs K _ _).1 hw)).2
  have hxsw : K.isSwitch (i, x) := h6.2 w hwv hsw (i, x) hwx
  have hxmem : x ∈ K.switches i := mem_filter.2 ⟨(mem_filter.1 hx).1, hxsw⟩
  exact Finset.disjoint_left.1 (disjoint_switches_ordClass K i j) hxmem hx

lemma hasSixCycle_ord_pair_ge_P {K : TriGraph V} (h6 : K.HasSixCycle) {i j : Fin 3} :
    P (K.ordClass i j).card (K.ordClass j i).card ≤
      (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) +
      (1 / 2 : ℚ) * ∑ y ∈ K.ordClass j i, (1 : ℚ) / (K.deg (j, y) + 1) := by
  have h1 := ordClass_zero_swDeg_bound K (i := i) (j := j) (fun x hx => hasSixCycle_swDeg_zero h6 hx)
  have h2 := ordClass_zero_swDeg_bound K (i := j) (j := i) (fun y hy => hasSixCycle_swDeg_zero h6 hy)
  unfold P
  have heq : (1 / 2 : ℚ) * (((K.ordClass i j).card : ℚ) / ((K.ordClass j i).card + 1) +
      ((K.ordClass j i).card : ℚ) / ((K.ordClass i j).card + 1)) =
      ((K.ordClass i j).card : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + 1)) +
      ((K.ordClass j i).card : ℚ) / (2 * (((K.ordClass i j).card : ℚ) + 1)) := by
    field_simp
  linarith

/-- If every switch in part `j` targets `v` and `(i, j)` is inactive with `switches i = ∅`
    and `switches j` nonempty, then `ordClass i j = {v}` and `deg (i, v) = (switches j).card`. -/
lemma inactive_ordClass_singleton_of_common_target {K : TriGraph V} (hK : K.IsExact)
    {i j : Fin 3} (hij : i ≠ j) (hin : ¬ K.isActive i j)
    (hsi : K.switches i = ∅) (hsj : (K.switches j).Nonempty) {v : V}
    (hcomm : ∀ s ∈ K.switches j, K.isSwitchTarget j s v) :
    K.ordClass i j = {v} ∧ K.deg (i, v) = (K.switches j).card := by
  have hlt : (K.switches i).card < (K.switches j).card := by
    rw [hsi, card_empty]; exact Finset.card_pos.2 hsj
  obtain ⟨hji_emp, hcard_pos, _, _⟩ := (lem_inactive_structure hK hij hin).2 hlt
  have hsub : K.ordClass i j ⊆ {v} := by
    intro x hx
    rw [mem_singleton]
    have hdeg_eq := ordClass_deg_eq_swDeg_of_empty K hx hji_emp
    have hdeg_pos : 0 < K.swDeg (i, x) := by
      rw [← hdeg_eq]; exact Finset.card_pos.2 (mem_filter.1 hx).2.2.2.1
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hdeg_pos
    have hw' := mem_filter.1 hw
    obtain ⟨hw1, _⟩ := nbr_of_ordClass_mem K hx hw'.1
    have hw_adj : K.adj (j, w.2) (i, x) := by
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rw [this]; exact K.adj_symm _ _ ((mem_nbrs K _ _).1 hw'.1)
    have hsw_j : w.2 ∈ K.switches j := by
      refine mem_filter.2 ⟨(K.adj_mem _ _ hw_adj).1, ?_⟩
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rw [this]; exact hw'.2
    exact switch_unique_nbr_in_part hK (mem_filter.1 hsw_j).2 hw_adj ((hcomm w.2 hsw_j).2 i hij)
  have heq : K.ordClass i j = {v} := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hcard_pos
    have hxv : x = v := mem_singleton.1 (hsub hx)
    subst hxv
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hx)
  have hdeg : K.deg (i, v) = (K.switches j).card := by
    have hv_mem : v ∈ K.ordClass i j := by rw [heq]; exact mem_singleton_self v
    rw [ordClass_deg_eq_swDeg_of_empty K hv_mem hji_emp]
    have hsum := sum_swDeg_ordClass hK hij
    rw [heq, Finset.sum_singleton] at hsum
    have hmatch := lem_inactive_matching hK hij hin
    rw [hsi, card_empty, min_eq_left (Nat.zero_le _)] at hmatch
    rw [hmatch, Nat.sub_zero] at hsum
    exact hsum
  exact ⟨heq, hdeg⟩

/- ### Lemma `lem_two_active` -/

/-- Special case of `lem_two_active` when all three pairs are active and `switches ≤ 2`. -/
private lemma lem_three_active_pruned {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hle2 : ∀ i : Fin 3, (K.switches i).card ≤ 2)
    (h01 : K.isActive 0 1) (h02 : K.isActive 0 2) (h12 : K.isActive 1 2) :
    (2 : ℚ) ≤ K.Phi := by
  set a01 := (K.ordClass 0 1).card
  set a10 := (K.ordClass 1 0).card
  set a02 := (K.ordClass 0 2).card
  set a20 := (K.ordClass 2 0).card
  set a12 := (K.ordClass 1 2).card
  set a21 := (K.ordClass 2 1).card
  set t0 := (K.switches 0).card
  set t1 := (K.switches 1).card
  set t2 := (K.switches 2).card
  set u1 := a01 + a10
  set u2 := a02 + a20
  set u3 := a12 + a21
  set U := u1 + u2 + u3
  set T := t0 + t1 + t2
  have hu1 : 2 ≤ u1 := by
    have := Finset.card_pos.2 h01.2.1; have := Finset.card_pos.2 h01.2.2; omega
  have hu2 : 2 ≤ u2 := by
    have := Finset.card_pos.2 h02.2.1; have := Finset.card_pos.2 h02.2.2; omega
  have hu3 : 2 ≤ u3 := by
    have := Finset.card_pos.2 h12.2.1; have := Finset.card_pos.2 h12.2.2; omega
  have hU6 : 6 ≤ U := by omega
  have hT6 : T ≤ 6 := by have := hle2 0; have := hle2 1; have := hle2 2; omega
  have hP01 := active_pair_port_bound K h01
  have hP02 := active_pair_port_bound K h02
  have hP12 := active_pair_port_bound K h12
  have hs01 : ((∑ x ∈ K.ordClass 0 1, K.swDeg (0, x) : ℕ) : ℚ) ≤ t1 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 1)
  have hs10 : ((∑ x ∈ K.ordClass 1 0, K.swDeg (1, x) : ℕ) : ℚ) ≤ t0 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 0)
  have hs02 : ((∑ x ∈ K.ordClass 0 2, K.swDeg (0, x) : ℕ) : ℚ) ≤ t2 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 2)
  have hs20 : ((∑ x ∈ K.ordClass 2 0, K.swDeg (2, x) : ℕ) : ℚ) ≤ t0 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (2 : Fin 3) ≠ 0)
  have hs12 : ((∑ x ∈ K.ordClass 1 2, K.swDeg (1, x) : ℕ) : ℚ) ≤ t2 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 2)
  have hs21 : ((∑ x ∈ K.ordClass 2 1, K.swDeg (2, x) : ℕ) : ℚ) ≤ t1 := by
    exact_mod_cast sum_swDeg_le_switches hK (by decide : (2 : Fin 3) ≠ 1)
  have hPhi := Phi_eq_noIsolates hK hni
  have hsumP :
      P a01 a10 + P a02 a20 + P a12 a21 ≤
        (((t0 : ℚ) + t1 + t2) / 6) +
        ((1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 1, (1 : ℚ) / (K.deg (0, x) + 1) +
         (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1)) +
        ((1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 2, (1 : ℚ) / (K.deg (0, x) + 1) +
         (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1)) +
        ((1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) +
         (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1)) := by
    linarith
  have hb1 : (u1 : ℚ) / ((u1 : ℚ) + 2) ≤ P a01 a10 := by
    have := P_ge_balance a01 a10; push_cast [u1]; linarith
  have hb2 : (u2 : ℚ) / ((u2 : ℚ) + 2) ≤ P a02 a20 := by
    have := P_ge_balance a02 a20; push_cast [u2]; linarith
  have hb3 : (u3 : ℚ) / ((u3 : ℚ) + 2) ≤ P a12 a21 := by
    have := P_ge_balance a12 a21; push_cast [u3]; linarith
  have hconc := three_active_concavity u1 u2 u3 hu1 hu2 hu3
  have hparts_sum :
      ((K.parts 0).card : ℚ) + 1 + (((K.parts 1).card : ℚ) + 1) + (((K.parts 2).card : ℚ) + 1) =
        (U : ℚ) + T + 3 := by
    have hp0 := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
    have hp1 := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
    have hp2 := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
    have hnat : (K.parts 0).card + (K.parts 1).card + (K.parts 2).card = U + T := by omega
    have hq : ((K.parts 0).card : ℚ) + (K.parts 1).card + (K.parts 2).card = (U : ℚ) + T := by
      exact_mod_cast hnat
    linarith
  have hcauchy : (9 : ℚ) / ((U : ℚ) + T + 3) ≤
      1 / (((K.parts 0).card : ℚ) + 1) +
      1 / (((K.parts 1).card : ℚ) + 1) +
      1 / (((K.parts 2).card : ℚ) + 1) := by
    have h := cauchy_inv_sum_div (Finset.univ : Finset (Fin 3))
      (fun i => ((K.parts i).card : ℚ) + 1) (fun i _ => Nat.cast_add_one_pos _) Finset.univ_nonempty
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, hparts_sum] at h
    have h9 : ((3 : ℕ) : ℚ) ^ 2 = 9 := by norm_num
    rw [h9] at h
    exact h
  have hU_eq : (u1 : ℚ) + u2 + u3 - 2 = (U : ℚ) - 2 := by push_cast [U]; ring
  rw [hU_eq] at hconc
  have hU6' : (6 : ℚ) ≤ U := by exact_mod_cast hU6
  have hT6' : (T : ℚ) ≤ 6 := by exact_mod_cast hT6
  have hfin : (2 : ℚ) / ((U : ℚ) - 2) ≤ 9 / ((U : ℚ) + T + 3) := by
    have hT0 : (0 : ℚ) ≤ T := Nat.cast_nonneg T
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith

/-- Special case of `lem_two_active`: `{0, 1}` and `{0, 2}` active, `{1, 2}` inactive,
    `switches ≤ 2`, and `(switches 2).card ≤ (switches 1).card`. -/
private lemma lem_two_active_exact_ordered {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hle2 : ∀ i : Fin 3, (K.switches i).card ≤ 2)
    (h01 : K.isActive 0 1) (h02 : K.isActive 0 2) (h12 : ¬ K.isActive 1 2)
    (ht21 : (K.switches 2).card ≤ (K.switches 1).card) :
    (2 : ℚ) ≤ K.Phi := by
  set a := (K.ordClass 0 1).card
  set c := (K.ordClass 1 0).card
  set b := (K.ordClass 0 2).card
  set e := (K.ordClass 2 0).card
  set r1 := (K.ordClass 1 2).card
  set r2 := (K.ordClass 2 1).card
  set t0 := (K.switches 0).card
  set t1 := (K.switches 1).card
  set t2 := (K.switches 2).card
  have ha : 1 ≤ a := Finset.card_pos.2 h01.2.1
  have hc : 1 ≤ c := Finset.card_pos.2 h01.2.2
  have hb : 1 ≤ b := Finset.card_pos.2 h02.2.1
  have he : 1 ≤ e := Finset.card_pos.2 h02.2.2
  have ht0_le : t0 ≤ 2 := hle2 0
  have ht1_le : t1 ≤ 2 := hle2 1
  have ht2_le : t2 ≤ 2 := hle2 2
  have hPhi := Phi_eq_noIsolates hK hni
  by_cases h6 : K.HasSixCycle
  · have ht0' : (K.switches 0).card = 2 := h6.1 0
    have ht1' : (K.switches 1).card = 2 := h6.1 1
    have ht2' : (K.switches 2).card = 2 := h6.1 2
    have hP01 := hasSixCycle_ord_pair_ge_P h6 (i := 0) (j := 1)
    have hP02 := hasSixCycle_ord_pair_ge_P h6 (i := 0) (j := 2)
    have h1 := P_ge_half a c ha hc
    have h2 := P_ge_half b e hb he
    have hp0 : (0 : ℚ) ≤ 1 / (((K.parts 0).card : ℚ) + 1) :=
      div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
    have hp1 : (0 : ℚ) ≤ 1 / (((K.parts 1).card : ℚ) + 1) :=
      div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
    have hp2 : (0 : ℚ) ≤ 1 / (((K.parts 2).card : ℚ) + 1) :=
      div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
    have hnn1 := sum_ord_nonneg K 1 2
    have hnn2 := sum_ord_nonneg K 2 1
    rw [ht0', ht1', ht2'] at hPhi
    have hsw_val : (((2 : ℕ) : ℚ) + (2 : ℕ) + (2 : ℕ)) / 6 = 1 := by norm_num
    rw [hsw_val] at hPhi
    linarith
  · -- Not a six-cycle; so `(t1, t2) ∈ {(0, 0), (1, 0), (2, 0), (1, 1)}`.
    have hforb := inactive_not_sixCycle_switch_le hK h6 (by decide : (1 : Fin 3) ≠ 2) h12
    have hp0_card : (K.parts 0).card = a + b + t0 := by
      have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide); omega
    have hp1_card : (K.parts 1).card = c + t1 + r1 := by
      have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide); omega
    have hp2_card : (K.parts 2).card = e + t2 + r2 := by
      have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide); omega
    have hP01 := active_pair_port_bound K h01
    have hP02 := active_pair_port_bound K h02
    have hs01 : ((∑ x ∈ K.ordClass 0 1, K.swDeg (0, x) : ℕ) : ℚ) ≤ t1 := by
      exact_mod_cast sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 1)
    have hs10 : ((∑ x ∈ K.ordClass 1 0, K.swDeg (1, x) : ℕ) : ℚ) ≤ t0 := by
      exact_mod_cast sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 0)
    have hs02 : ((∑ x ∈ K.ordClass 0 2, K.swDeg (0, x) : ℕ) : ℚ) ≤ t2 := by
      exact_mod_cast sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 2)
    have hs20 : ((∑ x ∈ K.ordClass 2 0, K.swDeg (2, x) : ℕ) : ℚ) ≤ t0 := by
      exact_mod_cast sum_swDeg_le_switches hK (by decide : (2 : Fin 3) ≠ 0)
    have hP_ac := P_add_inv_eq a c
    have hP_be := P_add_inv_eq b e
    have hg_ac := g_nonneg a c
    have hg_be := g_nonneg b e
    have hnn12 := sum_ord_nonneg K 1 2
    have hnn21 := sum_ord_nonneg K 2 1
    -- General port-combined bound for the first 4 cases:
    have hmain :
        (2 : ℚ) + 1 / (((a + b + t0 : ℕ) : ℚ) + 1) + g a c + g b e +
        ((t1 : ℚ) + t2) / 12 +
        (1 / (((c + t1 + r1 : ℕ) : ℚ) + 1) - 1 / ((c : ℚ) + 1)) +
        (1 / (((e + t2 + r2 : ℕ) : ℚ) + 1) - 1 / ((e : ℚ) + 1)) +
        (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) +
        (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1) ≤ K.Phi := by
      rw [hp0_card, hp1_card, hp2_card] at hPhi
      linarith
    have hcases : (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 ∧ t2 = 0) ∨ (t1 = 1 ∧ t2 = 1) ∨ (t1 = 2 ∧ t2 = 0) := by
      omega
    rcases hcases with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · -- Case (0, 0)
      obtain ⟨he1, he2⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).1 (by omega)
      have hr1 : r1 = 0 := by simp [r1, he1]
      have hr2 : r2 = 0 := by simp [r2, he2]
      rw [ht1, ht2, hr1, hr2] at hmain
      simp only [add_zero, Nat.cast_zero, zero_div] at hmain
      have hp0_nn : (0 : ℚ) ≤ 1 / (((a + b + t0 : ℕ) : ℚ) + 1) :=
        div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
      linarith
    · -- Case (1, 0)
      have h21_in : ¬ K.isActive 2 1 := fun h => h12 ((isActive_symm K).1 h)
      obtain ⟨he1, hr2_lo, hr2_hi, hr2_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 1) h21_in).2 (by omega)
      have hr1 : r1 = 0 := by simp [r1, he1]
      have hr2 : r2 = 1 := by omega
      have hc_in : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hr2 (by omega) hr2_c (by norm_num)
      have ho1 := outer_part_loss_bound c 1 hc
      have ho2 := outer_part_loss_bound e 1 he
      rw [ht1, ht2, hr1, hr2] at hmain
      simp only [add_zero] at hmain
      have hc_cast : (((c + 1 : ℕ) : ℚ) + 1) = (c : ℚ) + (1 : ℕ) + 1 := by push_cast; ring
      have he_cast : (((e + 1 : ℕ) : ℚ) + 1) = (e : ℚ) + (1 : ℕ) + 1 := by push_cast; ring
      have ht_val : (((1 : ℕ) : ℚ) + (0 : ℕ)) / 12 = 1 / 12 := by norm_num
      have ho1_val : (1 / 2 : ℚ) - 1 / (((1 : ℕ) : ℚ) + 2) = 1 / 6 := by norm_num
      rw [hc_cast, he_cast, ht_val] at hmain
      rw [ho1_val] at ho1 ho2
      have hp0_nn : (0 : ℚ) ≤ 1 / (((a + b + t0 : ℕ) : ℚ) + 1) :=
        div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
      linarith
    · -- Case (1, 1)
      obtain ⟨he1, he2⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).1 (by omega)
      have hr1 : r1 = 0 := by simp [r1, he1]
      have hr2 : r2 = 0 := by simp [r2, he2]
      rw [ht1, ht2, hr1, hr2] at hmain
      simp only [add_zero, Nat.cast_one] at hmain
      have hLc : 1 / ((c : ℚ) + 1) - 1 / (((c + 1 : ℕ) : ℚ) + 1) = L c := by
        unfold L; push_cast; field_simp; ring
      have hLe : 1 / ((e : ℚ) + 1) - 1 / (((e + 1 : ℕ) : ℚ) + 1) = L e := by
        unfold L; push_cast; field_simp; ring
      have hp0_le : 1 / ((a : ℚ) + b + 3) ≤ 1 / (((a + b + t0 : ℕ) : ℚ) + 1) := by
        have ht0' : (t0 : ℚ) ≤ 2 := by exact_mod_cast ht0_le
        have hpos1 : (0 : ℚ) < (a : ℚ) + b + 3 := by
          have : (0 : ℚ) ≤ a := Nat.cast_nonneg _; have : (0 : ℚ) ≤ b := Nat.cast_nonneg _; linarith
        rw [div_le_div_iff₀ hpos1 (Nat.cast_add_one_pos _)]
        push_cast; linarith
      have hnum1 := lem_numerical_L a c ha hc
      have hnum2 := lem_numerical_L b e hb he
      have hsum1 := lem_numerical_sum1 a b ha hb
      linarith
    · -- Case (2, 0)
      have h21_in : ¬ K.isActive 2 1 := fun h => h12 ((isActive_symm K).1 h)
      obtain ⟨he1, hr2_lo, hr2_hi, hr2_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 1) h21_in).2 (by omega)
      have hr1 : r1 = 0 := by simp [r1, he1]
      have hr2_cases : r2 = 2 ∨ r2 = 1 := by omega
      rcases hr2_cases with hr2 | hr2
      · -- Subcase r2 = 2
        have hc_in : (1 / 2 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1) :=
          inactive_cauchy_val 2 2 (1 / 2) hr2 (by omega) hr2_c (by norm_num)
        have ho1 := outer_part_loss_bound c 2 hc
        have ho2 := outer_part_loss_bound e 2 he
        rw [ht1, ht2, hr1, hr2] at hmain
        simp only [add_zero] at hmain
        have hc_cast : (((c + 2 : ℕ) : ℚ) + 1) = (c : ℚ) + (2 : ℕ) + 1 := by push_cast; ring
        have he_cast : (((e + 2 : ℕ) : ℚ) + 1) = (e : ℚ) + (2 : ℕ) + 1 := by push_cast; ring
        have ht_val : (((2 : ℕ) : ℚ) + (0 : ℕ)) / 12 = 1 / 6 := by norm_num
        have ho2_val : (1 / 2 : ℚ) - 1 / (((2 : ℕ) : ℚ) + 2) = 1 / 4 := by norm_num
        rw [hc_cast, he_cast, ht_val] at hmain
        rw [ho2_val] at ho1 ho2
        have hp0_nn : (0 : ℚ) ≤ 1 / (((a + b + t0 : ℕ) : ℚ) + 1) :=
          div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
        linarith
      · -- Subcase r2 = 1: both switches in part 1 share the same target w ∈ ordClass 2 1 and w ∈ ordClass 0 1
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hr2
        obtain ⟨s1, hs1, s2, hs2, h12_ne⟩ := Finset.one_lt_card.1 (by omega : 1 < (K.switches 1).card)
        have hsw2_emp : K.switches 2 = ∅ := Finset.card_eq_zero.1 ht2
        have hsw_to_w : ∀ s ∈ K.switches 1, K.isSwitchTarget 1 s w := by
          intro s hs
          obtain ⟨y, hty⟩ := (isSwitch_iff_exists_target hK 1 s).1 (mem_filter.1 hs).2
          have hadj2 : K.adj (1, s) (2, y) := hty.2 2 (by decide)
          have hy_not_sw : y ∉ K.switches 2 := by rw [hsw2_emp]; exact notMem_empty _
          have hy_ord : y ∈ K.ordClass 2 1 := by
            have hy_mem : y ∈ K.parts 2 := (K.adj_mem _ _ hadj2).2
            refine mem_filter.2 ⟨hy_mem, by decide, hy_mem, ⟨(1, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj2)⟩, ?_⟩
            intro z hz
            by_contra hz1
            exact hy_not_sw (mem_filter.2 ⟨hy_mem, (mem_verts K _).2 hy_mem, z, hz,
              (1, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj2), hz1⟩)
          rw [hw_eq, mem_singleton] at hy_ord
          rwa [← hy_ord]
        -- Contribution of ordClass 0 1: w has swDeg ≤ 2, all others have swDeg = 0
        have hconc01 := hconc_of_common_target hK h01 hsw_to_w
        have hord01_b := ordClass_single_target_bound K h01 2 (by
          obtain ⟨x0, hx0, hrest, hle⟩ := hconc01
          exact ⟨x0, hx0, hrest, by omega⟩)
        -- Contribution of ordClass 1 0 via port bound with swDeg ≤ t0
        have hord10_b :
            ((c : ℚ) / (2 * ((a : ℚ) + 1))) - ((t0 : ℚ) / 12) ≤
              (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1) := by
          have h1 : ∀ y ∈ K.ordClass 1 0,
              (1 : ℚ) / (2 * ((a : ℚ) + 1)) ≤
                (1 : ℚ) / (2 * ((K.deg (1, y) : ℚ) + 1)) + (K.swDeg (1, y) : ℚ) / 12 := by
            intro y hy
            have hd := ordClass_deg_le K hy
            have hle : (1 : ℚ) / (2 * ((a : ℚ) + (K.swDeg (1, y) : ℚ) + 1)) ≤
                (1 : ℚ) / (2 * ((K.deg (1, y) : ℚ) + 1)) := by
              have hd' : (K.deg (1, y) : ℚ) ≤ a + K.swDeg (1, y) := by exact_mod_cast hd
              have hp1 : (0 : ℚ) < 2 * ((a : ℚ) + (K.swDeg (1, y) : ℚ) + 1) := by
                have : (0 : ℚ) ≤ a := Nat.cast_nonneg _
                have : (0 : ℚ) ≤ K.swDeg (1, y) := Nat.cast_nonneg _; linarith
              have hp2 : (0 : ℚ) < 2 * ((K.deg (1, y) : ℚ) + 1) := by
                have : (0 : ℚ) < (K.deg (1, y) : ℚ) + 1 := Nat.cast_add_one_pos _
                linarith
              rw [div_le_div_iff₀ hp1 hp2]; linarith
            have hloss := port_active_loss_k a (K.swDeg (1, y)) ha
            linarith
          have hs := Finset.sum_le_sum h1
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum] at hs
          have heq : ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (2 * ((K.deg (1, y) : ℚ) + 1)) =
              (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / ((K.deg (1, y) : ℚ) + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by field_simp
          rw [heq] at hs
          have : (c : ℚ) * (1 / (2 * ((a : ℚ) + 1))) = (c : ℚ) / (2 * ((a : ℚ) + 1)) := by field_simp
          linarith
        -- Contribution of ordClass 2 1 = {w}: deg (2, w) = 2, contrib ≥ 1/6
        have hord21_b : (1 / 6 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1) :=
          inactive_cauchy_val 1 2 (1 / 6) hr2 (by omega) hr2_c (by norm_num)
        -- Combine: ordClass 0 1 + ordClass 1 0 ≥ P a c - 1/((c+1)*(c+3)) - t0/12
        have hord01_rew :
            ((a : ℚ) - 1) / (2 * ((c : ℚ) + 1)) + 1 / (2 * ((c : ℚ) + (2 : ℕ) + 1)) +
              (c : ℚ) / (2 * ((a : ℚ) + 1)) =
            P a c - 1 / (((c : ℚ) + 1) * ((c : ℚ) + 3)) := by
          unfold P; push_cast; field_simp; ring
        have hpart1_rew :
            1 / (((c + 2 : ℕ) : ℚ) + 1) - 1 / ((c : ℚ) + 1) - 1 / (((c : ℚ) + 1) * ((c : ℚ) + 3)) =
            - B c := by
          unfold B; push_cast; field_simp; ring
        have hpart2_rew :
            1 / (((e + 1 : ℕ) : ℚ) + 1) - 1 / ((e : ℚ) + 1) = - L e := by
          unfold L; push_cast; field_simp; ring
        -- Now assemble Phi
        have ht1' : (K.switches 1).card = 2 := ht1
        have ht2' : (K.switches 2).card = 0 := ht2
        rw [hp0_card, hp1_card, hp2_card, ht1', ht2'] at hPhi
        rw [ht1, ht2, hr1, hr2] at hPhi
        simp only [add_zero] at hPhi
        have hs02_zero : ((∑ x ∈ K.ordClass 0 2, K.swDeg (0, x) : ℕ) : ℚ) = 0 := by
          have : (∑ x ∈ K.ordClass 0 2, K.swDeg (0, x)) = 0 := by
            have := sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 2); omega
          exact_mod_cast this
        have hP02' : P b e - (t0 : ℚ) / 12 ≤
            (1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 2, (1 : ℚ) / (K.deg (0, x) + 1) +
            (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1) := by
          rw [hs02_zero] at hP02; linarith
        have hp0_le : 1 / ((a : ℚ) + b + 3) ≤ 1 / (((a + b + t0 : ℕ) : ℚ) + 1) := by
          have ht0' : (t0 : ℚ) ≤ 2 := by exact_mod_cast ht0_le
          have hpos1 : (0 : ℚ) < (a : ℚ) + b + 3 := by
            have : (0 : ℚ) ≤ a := Nat.cast_nonneg _; have : (0 : ℚ) ≤ b := Nat.cast_nonneg _; linarith
          rw [div_le_div_iff₀ hpos1 (Nat.cast_add_one_pos _)]
          push_cast; linarith
        have hsw_rew : (((K.switches 0).card : ℚ) + ((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ)) / 6 =
            (t0 : ℚ) / 6 + 1 / 3 := by push_cast; ring
        rw [hsw_rew] at hPhi
        have hnumB := lem_numerical_B a c ha hc
        have hnumL := lem_numerical_L b e hb he
        have hsum2 := lem_numerical_sum2 a b ha hb
        linarith

lemma lem_two_active {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (h2act : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ K.isActive i j ∧ K.isActive i k) :
    (2 : ℚ) ≤ K.Phi := by
  obtain ⟨K', hEx', hPhi', hle2', hni', hord', _⟩ := lem_pruning hK
  have hniK' : K'.NoIsolates := hni' hni
  have hact' : ∀ p q, K'.isActive p q ↔ K.isActive p q := by
    intro p q; simp only [isActive, hord']
  obtain ⟨i, j, k, hij, hik, hjk, hact_ij, hact_ik⟩ := h2act
  have hact'_ij : K'.isActive i j := (hact' i j).2 hact_ij
  have hact'_ik : K'.isActive i k := (hact' i k).2 hact_ik
  suffices (2 : ℚ) ≤ K'.Phi by linarith
  by_cases hact'_jk : K'.isActive j k
  · set σ := permOfTriple hij hik hjk
    have hEq := permute_Phi K' σ
    rw [← hEq]
    refine lem_three_active_pruned (permute_isExact hEx' σ) ((permute_noIsolates K' σ).2 hniK')
      (fun p => by rw [permute_switches]; exact hle2' (σ p)) ?_ ?_ ?_
    · rw [permute_isActive]; simpa [σ] using hact'_ij
    · rw [permute_isActive]; simpa [σ] using hact'_ik
    · rw [permute_isActive]; simpa [σ] using hact'_jk
  · rcases le_total (K'.switches k).card (K'.switches j).card with hkj | hjk_le
    · set σ := permOfTriple hij hik hjk
      rw [← permute_Phi K' σ]
      refine lem_two_active_exact_ordered (permute_isExact hEx' σ) ((permute_noIsolates K' σ).2 hniK')
        (fun p => by rw [permute_switches]; exact hle2' (σ p)) ?_ ?_ ?_ ?_
      · rw [permute_isActive]; simpa [σ] using hact'_ij
      · rw [permute_isActive]; simpa [σ] using hact'_ik
      · rw [permute_isActive]; simpa [σ] using hact'_jk
      · rw [permute_switches, permute_switches]; simpa [σ] using hkj
    · set σ := permOfTriple hik hij hjk.symm
      rw [← permute_Phi K' σ]
      refine lem_two_active_exact_ordered (permute_isExact hEx' σ) ((permute_noIsolates K' σ).2 hniK')
        (fun p => by rw [permute_switches]; exact hle2' (σ p)) ?_ ?_ ?_ ?_
      · rw [permute_isActive]; simpa [σ] using hact'_ik
      · rw [permute_isActive]; simpa [σ] using hact'_ij
      · rw [permute_isActive]; simpa [σ, isActive_symm] using hact'_jk
      · rw [permute_switches, permute_switches]; simpa [σ] using hjk_le

/- ### Lemma `lem_no_active` -/

private lemma lem_no_switch_ge2 (K : TriGraph V) (hns : K.NoSwitches) : (2 : ℚ) ≤ K.Phi := by
  have h := lem_no_switch K hns
  have h0 : (0 : ℚ) ≤ (K.parts 0).card := Nat.cast_nonneg _
  have hm : (0 : ℚ) ≤ max ((K.parts 0).card : ℚ) (max ((K.parts 1).card : ℚ) ((K.parts 2).card : ℚ)) :=
    le_trans h0 (le_max_left _ _)
  have hpos : (0 : ℚ) ≤ 1 / ((max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) : ℚ) + 1) :=
    div_nonneg (by norm_num) (by linarith)
  linarith

private lemma lem_no_active_ordered {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hle2 : ∀ i : Fin 3, (K.switches i).card ≤ 2)
    (hno : ∀ i j, ¬ K.isActive i j)
    (h01 : (K.switches 1).card ≤ (K.switches 0).card)
    (h12 : (K.switches 2).card ≤ (K.switches 1).card) :
    (2 : ℚ) ≤ K.Phi := by
  have hPhi := Phi_eq_noIsolates hK hni
  by_cases h6 : K.HasSixCycle
  · have ht0 : (K.switches 0).card = 2 := h6.1 0
    have ht1 : (K.switches 1).card = 2 := h6.1 1
    have ht2 : (K.switches 2).card = 2 := h6.1 2
    obtain ⟨e01, e10⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 1) (hno 0 1)).1 (by omega)
    obtain ⟨e02, e20⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) (hno 0 2)).1 (by omega)
    obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) (hno 1 2)).1 (by omega)
    have hp0 : (K.parts 0).card = 2 := by
      have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
      simp only [e01, e02, card_empty, add_zero] at this; omega
    have hp1 : (K.parts 1).card = 2 := by
      have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
      simp only [e10, e12, card_empty, add_zero] at this; omega
    have hp2 : (K.parts 2).card = 2 := by
      have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
      simp only [e20, e21, card_empty, add_zero] at this; omega
    rw [hp0, hp1, hp2, ht0, ht1, ht2, e01, e10, e02, e20, e12, e21] at hPhi
    norm_num at hPhi
    linarith
  · have hf01 := inactive_not_sixCycle_switch_le hK h6 (by decide : (0 : Fin 3) ≠ 1) (hno 0 1)
    have ht0_le : (K.switches 0).card ≤ 2 := hle2 0
    have hcases :
        ((K.switches 0).card = 0 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 0) ∨
        ((K.switches 0).card = 1 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 0) ∨
        ((K.switches 0).card = 2 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 0) ∨
        ((K.switches 0).card = 1 ∧ (K.switches 1).card = 1 ∧ (K.switches 2).card = 0) ∨
        ((K.switches 0).card = 1 ∧ (K.switches 1).card = 1 ∧ (K.switches 2).card = 1) := by omega
    rcases hcases with ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
    · -- (0, 0, 0): no switches
      have hns : K.NoSwitches := by
        intro ⟨i, x⟩ hu hsw
        have hm : x ∈ K.switches i := mem_filter.2 ⟨(mem_verts K (i, x)).1 hu, hsw⟩
        have hpos : 0 < (K.switches i).card := Finset.card_pos.2 ⟨x, hm⟩
        fin_cases i <;> dsimp at hpos <;> omega
      exact lem_no_switch_ge2 K hns
    · -- (1, 0, 0)
      obtain ⟨e01, h10_lo, h10_hi, h10_c⟩ :=
        (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 0) (hno 1 0)).2 (by omega)
      obtain ⟨e02, h20_lo, h20_hi, h20_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) (hno 2 0)).2 (by omega)
      obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) (hno 1 2)).1 (by omega)
      have hc10 : (K.ordClass 1 0).card = 1 := by omega
      have hc20 : (K.ordClass 2 0).card = 1 := by omega
      have hp0 : (K.parts 0).card = 1 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
        simp only [e01, e02, card_empty, add_zero] at this; omega
      have hp1 : (K.parts 1).card = 1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
        simp only [e12, card_empty, add_zero] at this; omega
      have hp2 : (K.parts 2).card = 1 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e21, card_empty, add_zero] at this; omega
      have hd10 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc10 (by omega) h10_c (by norm_num)
      have hd20 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc20 (by omega) h20_c (by norm_num)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e01, e02, e12, e21] at hPhi
      simp only [sum_empty, mul_zero, zero_add, add_zero] at hPhi
      have hc_val :
          (1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1)) +
          (((1 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 = 5 / 3 := by norm_num
      linarith
    · -- (2, 0, 0)
      obtain ⟨e01, h10_lo, h10_hi, h10_c⟩ :=
        (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 0) (hno 1 0)).2 (by omega)
      obtain ⟨e02, h20_lo, h20_hi, h20_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) (hno 2 0)).2 (by omega)
      obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) (hno 1 2)).1 (by omega)
      set r1 := (K.ordClass 1 0).card
      set r2 := (K.ordClass 2 0).card
      have hp0 : (K.parts 0).card = 2 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
        simp only [e01, e02, card_empty, add_zero] at this; omega
      have hp1 : (K.parts 1).card = r1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
        simp only [e12, card_empty, add_zero] at this; omega
      have hp2 : (K.parts 2).card = r2 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e21, card_empty, add_zero] at this; omega
      have hb1 : (2 / 3 : ℚ) ≤ 1 / ((r1 : ℚ) + 1) +
          (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1) := by
        have hr1_cases : r1 = 1 ∨ r1 = 2 := by omega
        rcases hr1_cases with h | h
        · have hv := inactive_cauchy_val 1 2 (1 / 6) h (by omega) h10_c (by norm_num)
          rw [h]
          have h12 : (1 : ℚ) / (((1 : ℕ) : ℚ) + 1) = 1 / 2 := by norm_num
          linarith
        · have hv := inactive_cauchy_val 2 2 (1 / 2) h (by omega) h10_c (by norm_num)
          rw [h]
          have h13 : (1 : ℚ) / (((2 : ℕ) : ℚ) + 1) = 1 / 3 := by norm_num
          linarith
      have hb2 : (2 / 3 : ℚ) ≤ 1 / ((r2 : ℚ) + 1) +
          (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1) := by
        have hr2_cases : r2 = 1 ∨ r2 = 2 := by omega
        rcases hr2_cases with h | h
        · have hv := inactive_cauchy_val 1 2 (1 / 6) h (by omega) h20_c (by norm_num)
          rw [h]
          have h12 : (1 : ℚ) / (((1 : ℕ) : ℚ) + 1) = 1 / 2 := by norm_num
          linarith
        · have hv := inactive_cauchy_val 2 2 (1 / 2) h (by omega) h20_c (by norm_num)
          rw [h]
          have h13 : (1 : ℚ) / (((2 : ℕ) : ℚ) + 1) = 1 / 3 := by norm_num
          linarith
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e01, e02, e12, e21] at hPhi
      simp only [sum_empty, mul_zero, zero_add, add_zero] at hPhi
      have hc_val : (1 : ℚ) / (((2 : ℕ) : ℚ) + 1) + (((2 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 = 2 / 3 := by
        norm_num
      linarith
    · -- (1, 1, 0)
      obtain ⟨e01, e10⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 1) (hno 0 1)).1 (by omega)
      obtain ⟨e02, h20_lo, h20_hi, h20_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) (hno 2 0)).2 (by omega)
      obtain ⟨e12, h21_lo, h21_hi, h21_c⟩ :=
        (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 1) (hno 2 1)).2 (by omega)
      have hc20 : (K.ordClass 2 0).card = 1 := by omega
      have hc21 : (K.ordClass 2 1).card = 1 := by omega
      have hp0 : (K.parts 0).card = 1 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
        simp only [e01, e02, card_empty, add_zero] at this; omega
      have hp1 : (K.parts 1).card = 1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
        simp only [e10, e12, card_empty, add_zero] at this; omega
      have hp2 : (K.parts 2).card = 2 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide); omega
      have hd20 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 0, (1 : ℚ) / (K.deg (2, z) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc20 (by omega) h20_c (by norm_num)
      have hd21 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ K.ordClass 2 1, (1 : ℚ) / (K.deg (2, z) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc21 (by omega) h21_c (by norm_num)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e01, e10, e02, e12] at hPhi
      simp only [sum_empty, mul_zero, zero_add, add_zero] at hPhi
      have hc_val :
          (1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((2 : ℕ) : ℚ) + 1)) +
          (((1 : ℕ) : ℚ) + (1 : ℕ) + (0 : ℕ)) / 6 = 5 / 3 := by norm_num
      linarith
    · -- (1, 1, 1): impossible!
      exfalso
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.1 ht0
      obtain ⟨x1, hx1⟩ := Finset.card_eq_one.1 ht1
      obtain ⟨x2, hx2⟩ := Finset.card_eq_one.1 ht2
      have hm01 := lem_inactive_matching hK (by decide : (0 : Fin 3) ≠ 1) (hno 0 1)
      have hm02 := lem_inactive_matching hK (by decide : (0 : Fin 3) ≠ 2) (hno 0 2)
      have hm12 := lem_inactive_matching hK (by decide : (1 : Fin 3) ≠ 2) (hno 1 2)
      have hadj01 : K.adj (0, x0) (1, x1) := by
        have hpos : 0 < (K.swMatched 0 1).card := by unfold swEdgeCount at hm01; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
        obtain ⟨ha0, b, hb1, hab⟩ := mem_filter.1 ha
        rw [hx0, mem_singleton] at ha0; rw [hx1, mem_singleton] at hb1
        rwa [ha0, hb1] at hab
      have hadj02 : K.adj (0, x0) (2, x2) := by
        have hpos : 0 < (K.swMatched 0 2).card := by unfold swEdgeCount at hm02; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
        obtain ⟨ha0, b, hb2, hab⟩ := mem_filter.1 ha
        rw [hx0, mem_singleton] at ha0; rw [hx2, mem_singleton] at hb2
        rwa [ha0, hb2] at hab
      have hadj12 : K.adj (1, x1) (2, x2) := by
        have hpos : 0 < (K.swMatched 1 2).card := by unfold swEdgeCount at hm12; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
        obtain ⟨ha1, b, hb2, hab⟩ := mem_filter.1 ha
        rw [hx1, mem_singleton] at ha1; rw [hx2, mem_singleton] at hb2
        rwa [ha1, hb2] at hab
      have h12_eq : x1 = x2 :=
        (hK.switch_targets (0, x0) (1, x1) (2, x2) hadj01 hadj02 (by decide : (1 : Fin 3) ≠ 2)).1
      exact hK.adj_label_ne (1, x1) (2, x2) hadj12 h12_eq

lemma lem_no_active {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hno : ∀ i j, ¬ K.isActive i j) : (2 : ℚ) ≤ K.Phi := by
  obtain ⟨K', hEx', hPhi', hle2', hni', hord', _⟩ := lem_pruning hK
  have hniK' : K'.NoIsolates := hni' hni
  have hno' : ∀ p q, ¬ K'.isActive p q := by
    intro p q h; exact hno p q ⟨h.1, hord' p q ▸ h.2.1, hord' q p ▸ h.2.2⟩
  suffices (2 : ℚ) ≤ K'.Phi by linarith
  have hsort : ∃ σ : Equiv.Perm (Fin 3),
      (K'.switches (σ 1)).card ≤ (K'.switches (σ 0)).card ∧
      (K'.switches (σ 2)).card ≤ (K'.switches (σ 1)).card := by
    set c0 := (K'.switches 0).card
    set c1 := (K'.switches 1).card
    set c2 := (K'.switches 2).card
    rcases le_total c1 c0 with h10 | h01
    · rcases le_total c2 c1 with h21 | h12
      · exact ⟨permOfTriple (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), h10, h21⟩
      · rcases le_total c2 c0 with h20 | h02
        · exact ⟨permOfTriple (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide), h20, h12⟩
        · exact ⟨permOfTriple (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide), h02, h10⟩
    · rcases le_total c2 c0 with h20 | h02
      · exact ⟨permOfTriple (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide), h01, h20⟩
      · rcases le_total c2 c1 with h21 | h12
        · exact ⟨permOfTriple (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide), h21, h02⟩
        · exact ⟨permOfTriple (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide), h12, h01⟩
  obtain ⟨σ, hs01, hs12⟩ := hsort
  rw [← permute_Phi K' σ]
  refine lem_no_active_ordered (permute_isExact hEx' σ) ((permute_noIsolates K' σ).2 hniK')
    (fun p => by rw [permute_switches]; exact hle2' (σ p))
    (fun p q => by rw [permute_isActive]; exact hno' (σ p) (σ q)) ?_ ?_
  · rw [permute_switches, permute_switches]; exact hs01
  · rw [permute_switches, permute_switches]; exact hs12

/- ### Lemma `lem_one_active` -/

/-- When `¬ HasSixCycle` and both parts `0` and `1` contain switches, all switches
    in part `0` share a common target label. -/
private lemma switches_common_target_of_both_nonempty {K : TriGraph V} (hK : K.IsExact)
    (hno6 : ¬ K.HasSixCycle)
    (h0 : (K.switches 0).Nonempty) (h1 : (K.switches 1).Nonempty) :
    ∃ y : V, ∀ s ∈ K.switches 0, K.isSwitchTarget 0 s y := by
  obtain ⟨s0, hs0⟩ := h0
  obtain ⟨y0, ht0⟩ := (isSwitch_iff_exists_target hK 0 s0).1 (mem_filter.1 hs0).2
  refine ⟨y0, fun s hs => ?_⟩
  obtain ⟨ys, hts⟩ := (isSwitch_iff_exists_target hK 0 s).1 (mem_filter.1 hs).2
  by_cases heq : ys = y0
  · rwa [← heq]
  · exfalso
    obtain ⟨hs_eq, hs0_eq⟩ := lem_labels_diff_targets hK hts ht0 heq
    have hss0 : s ≠ s0 := fun h => heq (switchTarget_unique hK (h ▸ hts) ht0)
    have h2 : 2 ≤ (K.switches 0).card :=
      Finset.one_lt_card.2 ⟨s, hs, s0, hs0, hss0⟩
    have hy0_ns : y0 ∉ K.switches 1 := fun hm =>
      hno6 (lem_six_cycle hK h2 hs0 hm (ht0.2 1 (by decide)))
    have hys_ns : ys ∉ K.switches 1 := fun hm =>
      hno6 (lem_six_cycle hK h2 hs hm (hts.2 1 (by decide)))
    obtain ⟨z, hz⟩ := h1
    obtain ⟨w, htw⟩ := (isSwitch_iff_exists_target hK 1 z).1 (mem_filter.1 hz).2
    have h1_y0 := hK.label_inter 1 0 2 z w y0 (by decide) (by decide) (by decide)
      (htw.2 0 (by decide)) (htw.2 2 (by decide))
      (hs_eq ▸ (mem_filter.1 hs).1) (K.adj_mem _ _ (ht0.2 2 (by decide))).2
    have h1_ys := hK.label_inter 1 0 2 z w ys (by decide) (by decide) (by decide)
      (htw.2 0 (by decide)) (htw.2 2 (by decide))
      (hs0_eq ▸ (mem_filter.1 hs0).1) (K.adj_mem _ _ (hts.2 2 (by decide))).2
    rcases h1_y0 with rfl | hwy0
    · exact hy0_ns hz
    · rcases h1_ys with rfl | hwys
      · exact hys_ns hz
      · exact heq (hwys.trans hwy0.symm)

/-- Special case of `lem_one_active` on normalized indices `{0, 1}` active, `{0, 2}` and `{1, 2}`
    inactive, `switches ≤ 2`, and `(switches 1).card ≤ (switches 0).card`. -/
private lemma lem_one_active_pruned_ordered {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hle2 : ∀ i : Fin 3, (K.switches i).card ≤ 2)
    (h01 : K.isActive 0 1) (h02 : ¬ K.isActive 0 2) (h12 : ¬ K.isActive 1 2)
    (ht10 : (K.switches 1).card ≤ (K.switches 0).card) :
    (23 / 12 : ℚ) < K.Phi ∧
    (K.Phi < 2 →
      K.switches 2 = ∅ ∧ K.switches 1 = ∅ ∧
      ∃ s v : V,
        K.switches 0 = {s} ∧
        K.isSwitchTarget 0 s v ∧
        v ∈ K.ordClass 1 0 ∧
        K.parts 2 = {v} ∧
        K.ordClass 2 0 = {v} ∧
        K.ordClass 2 1 = ∅ ∧
        (23 / 12 : ℚ) + ((K.ordClass 0 1).card : ℚ) /
          (2 * (((K.ordClass 0 1).card : ℚ) + 1) * (((K.ordClass 0 1).card : ℚ) + 2)) ≤
        K.Phi - 1 / (2 * ((K.deg (1, v) : ℚ) + 1))) := by
  set a := (K.ordClass 0 1).card
  set b := (K.ordClass 1 0).card
  have ha : 1 ≤ a := Finset.card_pos.2 h01.2.1
  have hb : 1 ≤ b := Finset.card_pos.2 h01.2.2
  have ht0_le : (K.switches 0).card ≤ 2 := hle2 0
  have ht1_le : (K.switches 1).card ≤ 2 := hle2 1
  have ht2_le : (K.switches 2).card ≤ 2 := hle2 2
  have hPhi := Phi_eq_noIsolates hK hni
  have h20 : ¬ K.isActive 2 0 := fun h => h02 ((isActive_symm K).1 h)
  have h21 : ¬ K.isActive 2 1 := fun h => h12 ((isActive_symm K).1 h)
  have close_ge2 : (2 : ℚ) ≤ K.Phi →
      (23 / 12 : ℚ) < K.Phi ∧
      (K.Phi < 2 →
        K.switches 2 = ∅ ∧ K.switches 1 = ∅ ∧
        ∃ s v : V, K.switches 0 = {s} ∧ K.isSwitchTarget 0 s v ∧ v ∈ K.ordClass 1 0 ∧
          K.parts 2 = {v} ∧ K.ordClass 2 0 = {v} ∧ K.ordClass 2 1 = ∅ ∧
          (23 / 12 : ℚ) + (a : ℚ) / (2 * ((a : ℚ) + 1) * ((a : ℚ) + 2)) ≤
          K.Phi - 1 / (2 * ((K.deg (1, v) : ℚ) + 1))) :=
    fun h => ⟨by linarith, fun hlt => absurd hlt (not_lt.2 h)⟩
  -- Case 0: HasSixCycle
  by_cases h6 : K.HasSixCycle
  · apply close_ge2
    have ht0' : (K.switches 0).card = 2 := h6.1 0
    have ht1' : (K.switches 1).card = 2 := h6.1 1
    have ht2' : (K.switches 2).card = 2 := h6.1 2
    obtain ⟨e02, e20⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) h02).1 (by omega)
    obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).1 (by omega)
    have hp0 : (K.parts 0).card = a + 2 := by
      have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
      simp only [e02, card_empty, add_zero] at this; omega
    have hp1 : (K.parts 1).card = b + 2 := by
      have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
      simp only [e12, card_empty, add_zero] at this; omega
    have hP01 := hasSixCycle_ord_pair_ge_P h6 (i := 0) (j := 1)
    have hbase := eq_one_pair_baseline a b 2 2 ha hb le_rfl le_rfl
    have hp2_nn : (0 : ℚ) ≤ 1 / (((K.parts 2).card : ℚ) + 1) :=
      div_nonneg (by norm_num) (le_of_lt (Nat.cast_add_one_pos _))
    rw [hp0, hp1, ht0', ht1', ht2', e02, e20, e12, e21] at hPhi
    simp only [sum_empty, mul_zero, add_zero] at hPhi
    push_cast at hPhi hbase
    linarith
  -- Now ¬ HasSixCycle
  by_cases ht2_pos : 0 < (K.switches 2).card
  · -- Case 1: t2 > 0
    apply close_ge2
    have hf20 := inactive_not_sixCycle_switch_le hK h6 (by decide : (2 : Fin 3) ≠ 0) h20
    have hf21 := inactive_not_sixCycle_switch_le hK h6 (by decide : (2 : Fin 3) ≠ 1) h21
    have hf02 := inactive_not_sixCycle_switch_le hK h6 (by decide : (0 : Fin 3) ≠ 2) h02
    have hf12 := inactive_not_sixCycle_switch_le hK h6 (by decide : (1 : Fin 3) ≠ 2) h12
    have hcases :
        ((K.switches 0).card = 0 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 1) ∨
        ((K.switches 0).card = 0 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 2) ∨
        ((K.switches 0).card = 1 ∧ (K.switches 1).card = 0 ∧ (K.switches 2).card = 1) ∨
        ((K.switches 0).card = 1 ∧ (K.switches 1).card = 1 ∧ (K.switches 2).card = 1) := by omega
    rcases hcases with ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
    · -- (0, 0, 1)
      obtain ⟨e20, h02_lo, h02_hi, h02_c⟩ :=
        (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) h02).2 (by omega)
      obtain ⟨e21, h12_lo, h12_hi, h12_c⟩ :=
        (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).2 (by omega)
      have hc02 : (K.ordClass 0 2).card = 1 := by omega
      have hc12 : (K.ordClass 1 2).card = 1 := by omega
      have hp0 : (K.parts 0).card = a + 1 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide); omega
      have hp1 : (K.parts 1).card = b + 1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide); omega
      have hp2 : (K.parts 2).card = 1 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e20, e21, card_empty, add_zero] at this; omega
      have hP01 := active_pair_port_bound K h01
      have hs01 : (∑ x ∈ K.ordClass 0 1, K.swDeg (0, x)) = 0 := by
        have := sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 1); omega
      have hs10 : (∑ y ∈ K.ordClass 1 0, K.swDeg (1, y)) = 0 := by
        have := sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 0); omega
      rw [hs01, hs10] at hP01
      have hbase := eq_one_pair_baseline a b 1 1 ha hb (by omega) (by omega)
      have hd02 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 2, (1 : ℚ) / (K.deg (0, x) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc02 (by omega) h02_c (by norm_num)
      have hd12 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc12 (by omega) h12_c (by norm_num)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e20, e21] at hPhi
      simp only [sum_empty, mul_zero, add_zero] at hPhi
      push_cast at hPhi hbase hP01
      linarith
    · -- (0, 0, 2)
      obtain ⟨e20, h02_lo, h02_hi, h02_c⟩ :=
        (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) h02).2 (by omega)
      obtain ⟨e21, h12_lo, h12_hi, h12_c⟩ :=
        (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).2 (by omega)
      set r0 := (K.ordClass 0 2).card
      set r1 := (K.ordClass 1 2).card
      have hr0_le : r0 ≤ 2 := by omega
      have hr1_le : r1 ≤ 2 := by omega
      have hp0 : (K.parts 0).card = a + r0 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide); omega
      have hp1 : (K.parts 1).card = b + r1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide); omega
      have hp2 : (K.parts 2).card = 2 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e20, e21, card_empty, add_zero] at this; omega
      have hP01 := active_pair_port_bound K h01
      have hs01 : (∑ x ∈ K.ordClass 0 1, K.swDeg (0, x)) = 0 := by
        have := sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 1); omega
      have hs10 : (∑ y ∈ K.ordClass 1 0, K.swDeg (1, y)) = 0 := by
        have := sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 0); omega
      rw [hs01, hs10] at hP01
      have hbase := eq_one_pair_baseline a b r0 r1 ha hb hr0_le hr1_le
      have hd02 : (1 / 6 : ℚ) ≤ (1 / 2 : ℚ) * ∑ x ∈ K.ordClass 0 2, (1 : ℚ) / (K.deg (0, x) + 1) := by
        have hrc : r0 = 1 ∨ r0 = 2 := by omega
        rcases hrc with h | h
        · exact inactive_cauchy_val 1 2 (1 / 6) h (by omega) h02_c (by norm_num)
        · exact inactive_cauchy_val 2 2 (1 / 6) h (by omega) h02_c (by norm_num)
      have hd12 : (1 / 6 : ℚ) ≤ (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) := by
        have hrc : r1 = 1 ∨ r1 = 2 := by omega
        rcases hrc with h | h
        · exact inactive_cauchy_val 1 2 (1 / 6) h (by omega) h12_c (by norm_num)
        · exact inactive_cauchy_val 2 2 (1 / 6) h (by omega) h12_c (by norm_num)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e20, e21] at hPhi
      simp only [sum_empty, mul_zero, add_zero] at hPhi
      push_cast at hPhi hbase hP01
      linarith
    · -- (1, 0, 1)
      obtain ⟨e02, e20⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) h02).1 (by omega)
      obtain ⟨e21, h12_lo, h12_hi, h12_c⟩ :=
        (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).2 (by omega)
      have hc12 : (K.ordClass 1 2).card = 1 := by omega
      have hp0 : (K.parts 0).card = a + 1 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
        simp only [e02, card_empty, add_zero] at this; omega
      have hp1 : (K.parts 1).card = b + 1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide); omega
      have hp2 : (K.parts 2).card = 1 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e20, e21, card_empty, add_zero] at this; omega
      have hP01 := active_pair_port_bound K h01
      have hs01 : (∑ x ∈ K.ordClass 0 1, K.swDeg (0, x)) = 0 := by
        have := sum_swDeg_le_switches hK (by decide : (0 : Fin 3) ≠ 1); omega
      have hs10 : ((∑ y ∈ K.ordClass 1 0, K.swDeg (1, y) : ℕ) : ℚ) ≤ 1 := by
        have := sum_swDeg_le_switches hK (by decide : (1 : Fin 3) ≠ 0)
        exact_mod_cast (by omega : ∑ y ∈ K.ordClass 1 0, K.swDeg (1, y) ≤ 1)
      rw [hs01] at hP01
      have hbase := eq_one_pair_baseline a b 1 1 ha hb (by omega) (by omega)
      have hd12 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 2, (1 : ℚ) / (K.deg (1, y) + 1) :=
        inactive_cauchy_val 1 1 (1 / 4) hc12 (by omega) h12_c (by norm_num)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e02, e20, e21] at hPhi
      simp only [sum_empty, mul_zero, add_zero] at hPhi
      change P a b ≤ _ at hP01
      push_cast at hPhi hbase hP01 hs10
      linarith
    · -- (1, 1, 1)
      obtain ⟨e02, e20⟩ := (lem_inactive_structure hK (by decide : (0 : Fin 3) ≠ 2) h02).1 (by omega)
      obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).1 (by omega)
      have hp0 : (K.parts 0).card = a + 1 := by
        have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
        simp only [e02, card_empty, add_zero] at this; omega
      have hp1 : (K.parts 1).card = b + 1 := by
        have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
        simp only [e12, card_empty, add_zero] at this; omega
      have hp2 : (K.parts 2).card = 1 := by
        have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
        simp only [e20, e21, card_empty, add_zero] at this; omega
      have hord01 := ordClass_single_target_bound K h01 1
        (hconc_of_switches_le_one hK h01 (by omega))
      have hord10 := ordClass_single_target_bound K ((isActive_symm K).1 h01) 1
        (hconc_of_switches_le_one hK ((isActive_symm K).1 h01) (by omega))
      have hsg := eq_switch_groups a b 1 1
      have hf1a := fT_one_nonneg ((a : ℚ) + 1) (by exact_mod_cast (by omega : 2 ≤ a + 1))
      have hf1b := fT_one_nonneg ((b : ℚ) + 1) (by exact_mod_cast (by omega : 2 ≤ b + 1))
      have hsq : (0 : ℚ) ≤ ((a : ℚ) - b) ^ 2 / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1)) :=
        div_nonneg (sq_nonneg _) (by
          have h1 : (0 : ℚ) < (a : ℚ) + 1 := Nat.cast_add_one_pos a
          have h2 : (0 : ℚ) < (b : ℚ) + 1 := Nat.cast_add_one_pos b
          nlinarith)
      rw [hp0, hp1, hp2, ht0, ht1, ht2, e02, e20, e12, e21] at hPhi
      simp only [sum_empty, mul_zero, add_zero] at hPhi
      have ha_rew : (1 : ℚ) / (((a + 1 : ℕ) : ℚ) + 1) + 1 / (2 * ((a : ℚ) + (1 : ℕ) + 1)) =
          3 / (2 * ((a : ℚ) + (1 : ℕ) + 1)) := by push_cast; field_simp; ring
      have hb_rew : (1 : ℚ) / (((b + 1 : ℕ) : ℚ) + 1) + 1 / (2 * ((b : ℚ) + (1 : ℕ) + 1)) =
          3 / (2 * ((b : ℚ) + (1 : ℕ) + 1)) := by push_cast; field_simp; ring
      have hc_val : (1 : ℚ) / (((1 : ℕ) : ℚ) + 1) + (((1 : ℕ) : ℚ) + (1 : ℕ) + (1 : ℕ)) / 6 = 1 := by
        norm_num
      linarith
  · -- Case 2: t2 = 0
    have ht2 : (K.switches 2).card = 0 := by omega
    have hsw2_emp : K.switches 2 = ∅ := Finset.card_eq_zero.1 ht2
    by_cases ht0_zero : (K.switches 0).card = 0
    · -- (0, 0, 0): no switches
      apply close_ge2
      have ht1 : (K.switches 1).card = 0 := by omega
      have hns : K.NoSwitches := by
        intro ⟨i, x⟩ hu hsw
        have hm : x ∈ K.switches i := mem_filter.2 ⟨(mem_verts K (i, x)).1 hu, hsw⟩
        have hpos : 0 < (K.switches i).card := Finset.card_pos.2 ⟨x, hm⟩
        fin_cases i <;> dsimp at hpos <;> omega
      exact lem_no_switch_ge2 K hns
    · by_cases ht1_pos : 0 < (K.switches 1).card
      · -- Case 2a: (m, n, 0) with m, n ∈ {1, 2}
        apply close_ge2
        have hsw0_ne : (K.switches 0).Nonempty := Finset.card_pos.1 (by omega)
        have hsw1_ne : (K.switches 1).Nonempty := Finset.card_pos.1 ht1_pos
        obtain ⟨u, hu_comm⟩ := switches_common_target_of_both_nonempty hK h6 hsw0_ne hsw1_ne
        have hsw1_comm : ∃ v : V, ∀ s ∈ K.switches 1, K.isSwitchTarget 1 s v := by
          set σ := permOfTriple (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
          have hno6' : ¬ (K.permute σ).HasSixCycle := by
            rintro ⟨hc, hnb⟩
            apply h6
            refine ⟨fun i => by
              have := hc (σ.symm i); rw [permute_switches, σ.apply_symm_apply] at this; exact this,
              fun u hu hsw w hw => ?_⟩
            have h1 := hnb (σ.symm u.1, u.2)
              (by rw [mem_verts]; simpa [permute] using (mem_verts K u).1 hu)
              (by rw [permute_isSwitch]; simpa using hsw)
              (σ.symm w.1, w.2)
              (by rw [mem_nbrs]; simpa [permute] using (mem_nbrs K u w).1 hw)
            rw [permute_isSwitch] at h1; simpa using h1
          obtain ⟨v, hv⟩ := switches_common_target_of_both_nonempty (permute_isExact hK σ) hno6'
            (by rw [permute_switches]; exact hsw1_ne) (by rw [permute_switches]; exact hsw0_ne)
          refine ⟨v, fun s hs => ?_⟩
          have ht := hv s (by rw [permute_switches]; exact hs)
          refine ⟨ht.1, fun q hq => ?_⟩
          have h2 := ht.2 (σ.symm q) (fun h => hq (by simpa [σ] using congrArg σ h))
          simpa [permute, σ] using h2
        obtain ⟨v, hv_comm⟩ := hsw1_comm
        obtain ⟨h20_eq, h20_deg⟩ :=
          inactive_ordClass_singleton_of_common_target hK (by decide : (2 : Fin 3) ≠ 0) h20
            hsw2_emp hsw0_ne hu_comm
        obtain ⟨h21_eq, h21_deg⟩ :=
          inactive_ordClass_singleton_of_common_target hK (by decide : (2 : Fin 3) ≠ 1) h21
            hsw2_emp hsw1_ne hv_comm
        obtain ⟨e02, _, _, _⟩ :=
          (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) h20).2 (by omega)
        obtain ⟨e12, _, _, _⟩ :=
          (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 1) h21).2 (by omega)
        set t0 := (K.switches 0).card
        set t1 := (K.switches 1).card
        have hp0 : (K.parts 0).card = a + t0 := by
          have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
          simp only [e02, card_empty, add_zero] at this; omega
        have hp1 : (K.parts 1).card = b + t1 := by
          have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
          simp only [e12, card_empty, add_zero] at this; omega
        have hp2 : (K.parts 2).card = 2 := by
          have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
          rw [h20_eq, h21_eq, card_singleton, card_singleton] at this; omega
        have hord01 := ordClass_single_target_bound K h01 t1
          (hconc_of_common_target hK h01 hv_comm)
        have hord10 := ordClass_single_target_bound K ((isActive_symm K).1 h01) t0
          (hconc_of_common_target hK ((isActive_symm K).1 h01) hu_comm)
        have hsg := eq_switch_groups a b t0 t1
        have hsq : (0 : ℚ) ≤ ((a : ℚ) - b) ^ 2 / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1)) :=
          div_nonneg (sq_nonneg _) (by
            have h1 : (0 : ℚ) < (a : ℚ) + 1 := Nat.cast_add_one_pos a
            have h2 : (0 : ℚ) < (b : ℚ) + 1 := Nat.cast_add_one_pos b
            nlinarith)
        have hft_bound : ∀ (t : ℕ) (x : ℚ), 2 ≤ x → (t = 1 ∨ t = 2) →
            (3 / 8 : ℚ) ≤ fT t x + (t : ℚ) / 6 + 1 / (2 * ((t : ℚ) + 1)) := by
          intro t x hx ht
          rcases ht with rfl | rfl
          · have := fT_one_nonneg x hx; norm_num; linarith
          · have := fT_two_ge x hx; norm_num; linarith
        have hft0 := hft_bound t0 ((a : ℚ) + 1) (by exact_mod_cast (by omega : 2 ≤ a + 1)) (by omega)
        have hft1 := hft_bound t1 ((b : ℚ) + 1) (by exact_mod_cast (by omega : 2 ≤ b + 1)) (by omega)
        rw [hp0, hp1, hp2, ht2, e02, e12, h20_eq, h21_eq] at hPhi
        simp only [sum_empty, mul_zero, Finset.sum_singleton, h20_deg, h21_deg] at hPhi
        have ha_rew : (1 : ℚ) / (((a + t0 : ℕ) : ℚ) + 1) + 1 / (2 * ((a : ℚ) + t0 + 1)) =
            3 / (2 * ((a : ℚ) + t0 + 1)) := by push_cast; field_simp; ring
        have hb_rew : (1 : ℚ) / (((b + t1 : ℕ) : ℚ) + 1) + 1 / (2 * ((b : ℚ) + t1 + 1)) =
            3 / (2 * ((b : ℚ) + t1 + 1)) := by push_cast; field_simp; ring
        have hv0_rew : (1 / 2 : ℚ) * ((1 : ℚ) / ((t0 : ℚ) + 1)) = 1 / (2 * ((t0 : ℚ) + 1)) := by field_simp
        have hv1_rew : (1 / 2 : ℚ) * ((1 : ℚ) / ((t1 : ℚ) + 1)) = 1 / (2 * ((t1 : ℚ) + 1)) := by field_simp
        have hsw_rew : (((t0 : ℚ) + t1 + ((0 : ℕ) : ℚ)) / 6) = (t0 : ℚ) / 6 + (t1 : ℚ) / 6 := by
          push_cast; ring
        have hp2_val : (1 : ℚ) / (((2 : ℕ) : ℚ) + 1) = 1 / 3 := by norm_num
        linarith
      · -- Case 2b / 2c: t1 = 0, t2 = 0, t0 ∈ {1, 2}
        have ht1 : (K.switches 1).card = 0 := by omega
        have hsw1_emp : K.switches 1 = ∅ := Finset.card_eq_zero.1 ht1
        obtain ⟨e12, e21⟩ := (lem_inactive_structure hK (by decide : (1 : Fin 3) ≠ 2) h12).1 (by omega)
        obtain ⟨e02, _, _, _⟩ := (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) h20).2 (by omega)
        have hord01 := ordClass_zero_swDeg_bound K (i := 0) (j := 1)
          (fun x hx => swDeg_zero_of_switches_empty hsw1_emp hx)
        have ht0_cases : (K.switches 0).card = 2 ∨ (K.switches 0).card = 1 := by omega
        rcases ht0_cases with ht0 | ht0
        · -- Case 2b: (2, 0, 0)
          apply close_ge2
          obtain ⟨s1, hs1, s2, hs2, h12_ne⟩ := Finset.one_lt_card.1 (by omega : 1 < (K.switches 0).card)
          have hsw0_eq : K.switches 0 = {s1, s2} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · rw [card_pair h12_ne, ht0]
          obtain ⟨y1, ht_s1⟩ := (isSwitch_iff_exists_target hK 0 s1).1 (mem_filter.1 hs1).2
          obtain ⟨y2, ht_s2⟩ := (isSwitch_iff_exists_target hK 0 s2).1 (mem_filter.1 hs2).2
          by_cases hy_eq : y1 = y2
          · -- Same target label y1
            subst hy_eq
            have hcomm : ∀ s ∈ K.switches 0, K.isSwitchTarget 0 s y1 := by
              intro s hs; rw [hsw0_eq, mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl <;> assumption
            obtain ⟨h20_eq, h20_deg⟩ :=
              inactive_ordClass_singleton_of_common_target hK (by decide : (2 : Fin 3) ≠ 0) h20
                hsw2_emp (Finset.card_pos.1 (by omega)) hcomm
            have hp0 : (K.parts 0).card = a + 2 := by
              have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
              simp only [e02, card_empty, add_zero] at this; omega
            have hp1 : (K.parts 1).card = b := by
              have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
              simp only [e12, card_empty, add_zero] at this; omega
            have hp2 : (K.parts 2).card = 1 := by
              have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
              rw [h20_eq, card_singleton, e21, card_empty] at this; omega
            have hord10 := ordClass_single_target_bound K ((isActive_symm K).1 h01) 2 (by
              obtain ⟨x0, hx0, hrest, hle⟩ := hconc_of_common_target hK ((isActive_symm K).1 h01) hcomm
              exact ⟨x0, hx0, hrest, by omega⟩)
            have hid := eq_integer_identity (a + 1) (b + 1) (by omega) (by omega)
            rw [hp0, hp1, hp2, ht0, ht1, ht2, e02, e12, e21, h20_eq] at hPhi
            simp only [sum_empty, mul_zero, add_zero, Finset.sum_singleton, h20_deg, ht0] at hPhi
            have hrem : (1 : ℚ) / (2 * ((a : ℚ) + 1)) ≤ 3 / (2 * ((a : ℚ) + 3)) := by
              have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
            have hcomb : 1 / (((a + 2 : ℕ) : ℚ) + 1) + 1 / ((b : ℚ) + 1) +
                (a : ℚ) / (2 * ((b : ℚ) + 1)) +
                ((b : ℚ) - 1) / (2 * ((a : ℚ) + 1)) +
                1 / (2 * ((a : ℚ) + (2 : ℕ) + 1)) =
                3 / (2 * ((a : ℚ) + 3)) +
                (1 / 2 : ℚ) * ((((a + 1 : ℕ) : ℚ) + 1) / ((b + 1 : ℕ) : ℚ) +
                  (((b + 1 : ℕ) : ℚ) - 2) / ((a + 1 : ℕ) : ℚ)) := by
              push_cast; field_simp; ring
            have hrem_c :
                (1 : ℚ) / (((1 : ℕ) : ℚ) + 1) + (((2 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 +
                (1 / 2 : ℚ) * (1 / (((2 : ℕ) : ℚ) + 1)) = 1 := by norm_num
            have hid' : (1 : ℚ) - 1 / (2 * ((a : ℚ) + 1)) ≤
                (1 / 2 : ℚ) * ((((a + 1 : ℕ) : ℚ) + 1) / ((b + 1 : ℕ) : ℚ) +
                  (((b + 1 : ℕ) : ℚ) - 2) / ((a + 1 : ℕ) : ℚ)) := by
              have hdiv : (1 : ℚ) / (2 * ((a : ℚ) + 1)) = (1 / 2 : ℚ) * (1 / ((a + 1 : ℕ) : ℚ)) := by
                push_cast; field_simp
              linarith
            linarith
          · -- Different target labels y1 ≠ y2
            have hy_ne : y1 ≠ y2 := hy_eq
            have hy_ord : ∀ (p : Fin 3) (hp : p ≠ 0) (s y : V),
                K.isSwitchTarget 0 s y → K.switches p = ∅ → y ∈ K.ordClass p 0 := by
              intro p hp s y hts hsp
              have hadj := hts.2 p hp
              have hy_mem : y ∈ K.parts p := (K.adj_mem _ _ hadj).2
              refine mem_filter.2 ⟨hy_mem, hp, hy_mem, ⟨(0, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj)⟩, ?_⟩
              intro z hz
              by_contra hz0
              have : y ∈ K.switches p := mem_filter.2 ⟨hy_mem, (mem_verts K _).2 hy_mem, z, hz,
                (0, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj), hz0⟩
              rw [hsp] at this; exact notMem_empty _ this
            have hy1_10 : y1 ∈ K.ordClass 1 0 := hy_ord 1 (by decide) s1 y1 ht_s1 hsw1_emp
            have hy2_10 : y2 ∈ K.ordClass 1 0 := hy_ord 1 (by decide) s2 y2 ht_s2 hsw1_emp
            have hy1_20 : y1 ∈ K.ordClass 2 0 := hy_ord 2 (by decide) s1 y1 ht_s1 hsw2_emp
            have hy2_20 : y2 ∈ K.ordClass 2 0 := hy_ord 2 (by decide) s2 y2 ht_s2 hsw2_emp
            have hb2 : 2 ≤ b := Finset.one_lt_card.2 ⟨y1, hy1_10, y2, hy2_10, hy_ne⟩
            have h20_eq : K.ordClass 2 0 = {y1, y2} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              · obtain ⟨_, _, hle_card, _⟩ :=
                  (lem_inactive_structure hK (by decide : (2 : Fin 3) ≠ 0) h20).2 (by omega)
                rw [card_pair hy_ne]; omega
            have hswDeg_p : ∀ (p : Fin 3) (hp : p ≠ 0), ∀ x ∈ K.ordClass p 0,
                K.swDeg (p, x) = (if x = y1 then 1 else 0) + (if x = y2 then 1 else 0) := by
              intro p hp x hx
              have hsub : (K.nbrs (p, x)).filter K.isSwitch =
                  ((K.switches 0).filter fun s => K.adj (0, s) (p, x)).image (0, ·) := by
                ext w
                simp only [mem_filter, mem_nbrs, mem_image]
                constructor
                · rintro ⟨hadj, hsw⟩
                  obtain ⟨hw1, _⟩ := nbr_of_ordClass_mem K hx ((mem_nbrs K _ _).2 hadj)
                  refine ⟨w.2, ⟨mem_filter.2 ⟨(K.adj_mem _ _ hadj).2 |> fun h => hw1 ▸ h, ?_⟩, ?_⟩,
                    Prod.ext hw1.symm rfl⟩
                  · have : (0, w.2) = w := Prod.ext hw1.symm rfl; rwa [this]
                  · have : (0, w.2) = w := Prod.ext hw1.symm rfl; rw [this]; exact K.adj_symm _ _ hadj
                · rintro ⟨s, ⟨hsw, hadj⟩, rfl⟩
                  exact ⟨K.adj_symm _ _ hadj, (mem_filter.1 hsw).2⟩
              unfold swDeg
              rw [hsub, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hsw0_eq]
              have ha1 : K.adj (0, s1) (p, x) ↔ x = y1 :=
                ⟨fun h => switch_unique_nbr_in_part hK (mem_filter.1 hs1).2 h (ht_s1.2 p hp),
                 fun h => h ▸ ht_s1.2 p hp⟩
              have ha2 : K.adj (0, s2) (p, x) ↔ x = y2 :=
                ⟨fun h => switch_unique_nbr_in_part hK (mem_filter.1 hs2).2 h (ht_s2.2 p hp),
                 fun h => h ▸ ht_s2.2 p hp⟩
              rw [Finset.filter_insert, Finset.filter_singleton]
              simp only [ha1, ha2]
              split_ifs with h1 h2
              · exfalso; exact hy_ne (h1.symm.trans h2)
              · simp
              · simp
              · simp
            have hdeg20_1 : K.deg (2, y1) = 1 := by
              rw [ordClass_deg_eq_swDeg_of_empty K hy1_20 e02, hswDeg_p 2 (by decide) y1 hy1_20]
              simp [hy_ne]
            have hdeg20_2 : K.deg (2, y2) = 1 := by
              rw [ordClass_deg_eq_swDeg_of_empty K hy2_20 e02, hswDeg_p 2 (by decide) y2 hy2_20]
              simp [hy_ne.symm]
            have hord10_b :
                ((b : ℚ) - 2) / (2 * ((a : ℚ) + 1)) + 1 / ((a : ℚ) + 2) ≤
                  (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1) := by
              set R := (K.ordClass 1 0).erase y1 |>.erase y2
              have hy2_in : y2 ∈ (K.ordClass 1 0).erase y1 := mem_erase.2 ⟨hy_ne.symm, hy2_10⟩
              rw [← Finset.add_sum_erase _ _ hy1_10, ← Finset.add_sum_erase _ _ hy2_in]
              have hd1 : (K.deg (1, y1) : ℚ) ≤ a + 1 := by
                have h := ordClass_deg_le K hy1_10
                rw [hswDeg_p 1 (by decide) y1 hy1_10] at h; simp [hy_ne] at h
                exact_mod_cast h
              have hd2 : (K.deg (1, y2) : ℚ) ≤ a + 1 := by
                have h := ordClass_deg_le K hy2_10
                rw [hswDeg_p 1 (by decide) y2 hy2_10] at h; simp [hy_ne.symm] at h
                exact_mod_cast h
              have ha2_pos : (0 : ℚ) < (a : ℚ) + 2 := by
                have : (0 : ℚ) ≤ a := Nat.cast_nonneg _; linarith
              have hb_y1 : (1 : ℚ) / ((a : ℚ) + 2) ≤ 1 / (K.deg (1, y1) + 1) := by
                rw [div_le_div_iff₀ ha2_pos (Nat.cast_add_one_pos _)]; linarith
              have hb_y2 : (1 : ℚ) / ((a : ℚ) + 2) ≤ 1 / (K.deg (1, y2) + 1) := by
                rw [div_le_div_iff₀ ha2_pos (Nat.cast_add_one_pos _)]; linarith
              have hb_R : ∑ y ∈ R, (1 : ℚ) / ((a : ℚ) + 1) ≤ ∑ y ∈ R, (1 : ℚ) / (K.deg (1, y) + 1) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hy2_ne := (mem_erase.1 hy).1
                have hy1_ne := (mem_erase.1 (mem_erase.1 hy).2).1
                have hy_mem := (mem_erase.1 (mem_erase.1 hy).2).2
                have h := ordClass_deg_le K hy_mem
                rw [hswDeg_p 1 (by decide) y hy_mem] at h
                simp [hy1_ne, hy2_ne] at h
                have h' : (K.deg (1, y) : ℚ) ≤ a := by exact_mod_cast h
                rw [div_le_div_iff₀ (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)]; linarith
              rw [Finset.sum_const, nsmul_eq_mul] at hb_R
              have hR_card : R.card = b - 2 := by
                rw [card_erase_of_mem hy2_in, card_erase_of_mem hy1_10]; omega
              rw [hR_card, Nat.cast_sub hb2] at hb_R
              push_cast at hb_R
              have hrew : ((b : ℚ) - 2) / (2 * ((a : ℚ) + 1)) =
                  (1 / 2 : ℚ) * (((b : ℚ) - 2) * (1 / ((a : ℚ) + 1))) := by field_simp
              linarith
            have hp0 : (K.parts 0).card = a + 2 := by
              have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
              simp only [e02, card_empty, add_zero] at this; omega
            have hp1 : (K.parts 1).card = b := by
              have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
              simp only [e12, card_empty, add_zero] at this; omega
            have hp2 : (K.parts 2).card = 2 := by
              have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
              rw [h20_eq, card_pair hy_ne, e21, card_empty] at this; omega
            rw [hp0, hp1, hp2, ht0, ht1, ht2, e02, e12, e21, h20_eq, Finset.sum_pair hy_ne,
              hdeg20_1, hdeg20_2] at hPhi
            simp only [sum_empty, mul_zero, add_zero] at hPhi
            have hid := eq_integer_identity (a + 1) (b + 1) (by omega) (by omega)
            set x : ℚ := (a : ℚ) + 1
            have hx2 : 2 ≤ x := by
              have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
              linarith
            have hx_ineq : (0 : ℚ) ≤ -(1 / x) + 1 / (x + 1) + 1 / (x + 2) := by
              have heq : -(1 / x) + 1 / (x + 1) + 1 / (x + 2) =
                  (x ^ 2 - 2) / (x * (x + 1) * (x + 2)) := by
                have h1 : x ≠ 0 := by linarith
                have h2 : x + 1 ≠ 0 := by linarith
                have h3 : x + 2 ≠ 0 := by linarith
                field_simp; ring
              rw [heq]
              exact div_nonneg (by nlinarith) (by nlinarith)
            have hcomb :
                1 / (((a + 2 : ℕ) : ℚ) + 1) + 1 / ((b : ℚ) + 1) +
                (a : ℚ) / (2 * ((b : ℚ) + 1)) +
                ((b : ℚ) - 2) / (2 * ((a : ℚ) + 1)) + 1 / ((a : ℚ) + 2) =
                (1 / 2 : ℚ) * ((((a + 1 : ℕ) : ℚ) + 1) / ((b + 1 : ℕ) : ℚ) +
                  (((b + 1 : ℕ) : ℚ) - 2) / ((a + 1 : ℕ) : ℚ)) -
                1 / (2 * x) + 1 / (x + 1) + 1 / (x + 2) := by
              simp only [x]; push_cast; field_simp; ring
            have hid' : 1 - 1 / (2 * x) ≤
                (1 / 2 : ℚ) * ((((a + 1 : ℕ) : ℚ) + 1) / ((b + 1 : ℕ) : ℚ) +
                  (((b + 1 : ℕ) : ℚ) - 2) / ((a + 1 : ℕ) : ℚ)) := by
              have hdiv : (1 : ℚ) / (2 * x) = (1 / 2 : ℚ) * (1 / ((a + 1 : ℕ) : ℚ)) := by
                simp only [x]; push_cast; field_simp
              linarith
            have hrem_c :
                (1 : ℚ) / (((2 : ℕ) : ℚ) + 1) + (((2 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 +
                (1 / 2 : ℚ) * (1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1)) = 7 / 6 := by
              norm_num
            have h2x : (1 : ℚ) / (2 * x) + 1 / (2 * x) = 1 / x := by
              have h1 : x ≠ 0 := by linarith
              field_simp; ring
            linarith
        · -- Case 2c: (1, 0, 0) — the unique potentially deficient configuration!
          obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.1 ht0
          have hs_mem : s ∈ K.switches 0 := by rw [hs_eq]; exact mem_singleton_self s
          obtain ⟨v, htv⟩ := (isSwitch_iff_exists_target hK 0 s).1 (mem_filter.1 hs_mem).2
          have hcomm : ∀ z ∈ K.switches 0, K.isSwitchTarget 0 z v := by
            intro z hz; rw [hs_eq, mem_singleton] at hz; rwa [hz]
          obtain ⟨h20_eq, h20_deg⟩ :=
            inactive_ordClass_singleton_of_common_target hK (by decide : (2 : Fin 3) ≠ 0) h20
              hsw2_emp (Finset.card_pos.1 (by omega)) hcomm
          have hv_ord10 : v ∈ K.ordClass 1 0 := by
            have hadj := htv.2 1 (by decide)
            have hv_mem : v ∈ K.parts 1 := (K.adj_mem _ _ hadj).2
            refine mem_filter.2 ⟨hv_mem, by decide, hv_mem, ⟨(0, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj)⟩, ?_⟩
            intro z hz
            by_contra hz0
            have : v ∈ K.switches 1 := mem_filter.2 ⟨hv_mem, (mem_verts K _).2 hv_mem, z, hz,
              (0, s), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj), hz0⟩
            rw [hsw1_emp] at this; exact notMem_empty _ this
          have hparts2_eq : K.parts 2 = {v} := by
            rw [part_partition_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide),
              hsw2_emp, h20_eq, e21]
            simp
          have hp0 : (K.parts 0).card = a + 1 := by
            have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
            simp only [e02, card_empty, add_zero] at this; omega
          have hp1 : (K.parts 1).card = b := by
            have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
            simp only [e12, card_empty, add_zero] at this; omega
          have hp2 : (K.parts 2).card = 1 := by rw [hparts2_eq, card_singleton]
          have hord10_split :
              ((b : ℚ) - 1) / (2 * ((a : ℚ) + 1)) ≤
                (1 / 2 : ℚ) * (∑ y ∈ (K.ordClass 1 0).erase v, (1 : ℚ) / (K.deg (1, y) + 1)) := by
            have hrest : ∀ y ∈ (K.ordClass 1 0).erase v,
                (1 : ℚ) / ((a : ℚ) + 1) ≤ (1 : ℚ) / (K.deg (1, y) + 1) := by
              intro y hy
              have hyv := (mem_erase.1 hy).1
              have hym := (mem_erase.1 hy).2
              have hsw0 : K.swDeg (1, y) = 0 := by
                unfold swDeg
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw hsw
                obtain ⟨hw1, _⟩ := nbr_of_ordClass_mem K hym hw
                have hw_adj : K.adj (0, w.2) (1, y) := by
                  have : (0, w.2) = w := Prod.ext hw1.symm rfl
                  rw [this]; exact K.adj_symm _ _ ((mem_nbrs K _ _).1 hw)
                have hw_sw0 : w.2 ∈ K.switches 0 := by
                  refine mem_filter.2 ⟨(K.adj_mem _ _ hw_adj).1, ?_⟩
                  have : (0, w.2) = w := Prod.ext hw1.symm rfl
                  rwa [this]
                rw [hs_eq, mem_singleton] at hw_sw0
                subst hw_sw0
                exact hyv (switch_unique_nbr_in_part hK (mem_filter.1 hs_mem).2 hw_adj (htv.2 1 (by decide)))
              have hd := ordClass_deg_le K hym
              rw [hsw0, add_zero] at hd
              have hd' : (K.deg (1, y) : ℚ) ≤ a := by exact_mod_cast hd
              rw [div_le_div_iff₀ (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)]; linarith
            have hs := Finset.sum_le_sum hrest
            rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hv_ord10, Nat.cast_sub hb] at hs
            push_cast at hs
            have : ((b : ℚ) - 1) / (2 * ((a : ℚ) + 1)) =
                (1 / 2 : ℚ) * (((b : ℚ) - 1) * (1 / ((a : ℚ) + 1))) := by field_simp
            linarith
          have hord10_sum :
              (1 / 2 : ℚ) * ∑ y ∈ K.ordClass 1 0, (1 : ℚ) / (K.deg (1, y) + 1) =
              1 / (2 * ((K.deg (1, v) : ℚ) + 1)) +
              (1 / 2 : ℚ) * ∑ y ∈ (K.ordClass 1 0).erase v, (1 : ℚ) / (K.deg (1, y) + 1) := by
            rw [← Finset.add_sum_erase _ _ hv_ord10]
            have h1 : (1 / 2 : ℚ) * (1 / ((K.deg (1, v) : ℚ) + 1)) = 1 / (2 * ((K.deg (1, v) : ℚ) + 1)) := by
              field_simp
            linarith
          rw [hp0, hp1, hp2, ht0, ht1, ht2, e02, e12, e21, h20_eq, hord10_sum] at hPhi
          simp only [sum_empty, mul_zero, add_zero, Finset.sum_singleton, h20_deg, ht0] at hPhi
          have hid := eq_integer_identity (a + 1) (b + 1) (by omega) (by omega)
          have htarget_bound :
              (23 / 12 : ℚ) + (a : ℚ) / (2 * ((a : ℚ) + 1) * ((a : ℚ) + 2)) ≤
                K.Phi - 1 / (2 * ((K.deg (1, v) : ℚ) + 1)) := by
            have halg :
                (11 / 12 : ℚ) + 1 / (((a + 1 : ℕ) : ℚ) + 1) + 1 / ((b : ℚ) + 1) +
                (a : ℚ) / (2 * ((b : ℚ) + 1)) + ((b : ℚ) - 1) / (2 * ((a : ℚ) + 1)) -
                ((23 / 12 : ℚ) + (a : ℚ) / (2 * ((a : ℚ) + 1) * ((a : ℚ) + 2))) =
                (1 / 2 : ℚ) * ((((a + 1 : ℕ) : ℚ) + 1) / ((b + 1 : ℕ) : ℚ) +
                  (((b + 1 : ℕ) : ℚ) - 2) / ((a + 1 : ℕ) : ℚ) -
                  (2 - 1 / ((a + 1 : ℕ) : ℚ))) := by
              push_cast; field_simp; ring
            have hrem_c :
                (1 : ℚ) / (((1 : ℕ) : ℚ) + 1) + (((1 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 +
                (1 / 2 : ℚ) * (1 / (((1 : ℕ) : ℚ) + 1)) = 11 / 12 := by norm_num
            linarith
          have ha_pos : (0 : ℚ) < (a : ℚ) / (2 * ((a : ℚ) + 1) * ((a : ℚ) + 2)) := by
            have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
            exact div_pos (by linarith) (by nlinarith)
          have hw_pos : (0 : ℚ) < 1 / (2 * ((K.deg (1, v) : ℚ) + 1)) :=
            div_pos (by norm_num) (by
              have : (0 : ℚ) < (K.deg (1, v) : ℚ) + 1 := Nat.cast_add_one_pos _
              linarith)
          refine ⟨by linarith, fun _ => ⟨hsw2_emp, hsw1_emp, s, v, hs_eq, htv, hv_ord10,
            hparts2_eq, h20_eq, e21, htarget_bound⟩⟩

/-- Pruned version of `lem_one_active` for arbitrary distinct `i, j, k`. -/
private lemma lem_one_active_pruned {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    (hle2 : ∀ p : Fin 3, (K.switches p).card ≤ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hact : K.isActive i j) (hni1 : ¬ K.isActive i k) (hni2 : ¬ K.isActive j k) :
    (23 / 12 : ℚ) < K.Phi ∧
    (K.Phi < 2 →
      K.switches k = ∅ ∧
      (K.switches i).card + (K.switches j).card = 1 ∧
      (K.parts k).card = 1 ∧
      ∃ p q : Fin 3, ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) ∧
        ∃ s v : V,
          K.switches p = {s} ∧
          K.switches q = ∅ ∧
          K.isSwitchTarget p s v ∧
          v ∈ K.ordClass q p ∧
          K.parts k = {v} ∧
          (23 / 12 : ℚ) + ((K.ordClass p q).card : ℚ) /
            (2 * (((K.ordClass p q).card : ℚ) + 1) * (((K.ordClass p q).card : ℚ) + 2)) ≤
          K.Phi - 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) ∧
          2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) ∧
          6 ≤ K.deg (q, v)) := by
  have helper : ∀ {p q : Fin 3} (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k),
      ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) →
      K.isActive p q → ¬ K.isActive p k → ¬ K.isActive q k →
      (K.switches q).card ≤ (K.switches p).card →
      (23 / 12 : ℚ) < K.Phi ∧
      (K.Phi < 2 →
        K.switches k = ∅ ∧
        (K.switches i).card + (K.switches j).card = 1 ∧
        (K.parts k).card = 1 ∧
        ∃ p' q' : Fin 3, ((p' = i ∧ q' = j) ∨ (p' = j ∧ q' = i)) ∧
          ∃ s v : V,
            K.switches p' = {s} ∧ K.switches q' = ∅ ∧
            K.isSwitchTarget p' s v ∧ v ∈ K.ordClass q' p' ∧ K.parts k = {v} ∧
            (23 / 12 : ℚ) + ((K.ordClass p' q').card : ℚ) /
              (2 * (((K.ordClass p' q').card : ℚ) + 1) * (((K.ordClass p' q').card : ℚ) + 2)) ≤
            K.Phi - 1 / (2 * ((K.deg (q', v) : ℚ) + 1)) ∧
            2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (q', v) : ℚ) + 1)) ∧
            6 ≤ K.deg (q', v)) := by
    intro p q hpq hpk hqk hor hact_pq hni_pk hni_qk hsw_le
    set σ := permOfTriple hpq hpk hqk
    have hres := lem_one_active_pruned_ordered
      (permute_isExact hK σ) ((permute_noIsolates K σ).2 hni)
      (fun t => by rw [permute_switches]; exact hle2 (σ t))
      (by rw [permute_isActive]; simpa [σ] using hact_pq)
      (by rw [permute_isActive]; simpa [σ] using hni_pk)
      (by rw [permute_isActive]; simpa [σ] using hni_qk)
      (by rw [permute_switches, permute_switches]; simpa [σ] using hsw_le)
    rw [permute_Phi] at hres
    refine ⟨hres.1, fun hlt => ?_⟩
    obtain ⟨hsw2, hsw1, s, v, hsw0, htv, hv_ord, hparts2, _, _, hbound⟩ := hres.2 hlt
    rw [permute_switches] at hsw2 hsw1 hsw0
    rw [permute_ordClass] at hv_ord hbound
    rw [permute_deg] at hbound
    simp only [σ, permOfTriple_zero, permOfTriple_one, permOfTriple_two] at hsw2 hsw1 hsw0 hv_ord hbound
    have hparts_k : K.parts k = {v} := hparts2
    have htv' : K.isSwitchTarget p s v := by
      refine ⟨htv.1, fun t ht => ?_⟩
      have h2 := htv.2 (σ.symm t) (fun h => ht (by simpa [σ] using congrArg σ h))
      simpa [permute, σ] using h2
    have hsum1 : (K.switches i).card + (K.switches j).card = 1 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hsw0, hsw1]
    have ha_pos : (0 : ℚ) < ((K.ordClass p q).card : ℚ) /
        (2 * (((K.ordClass p q).card : ℚ) + 1) * (((K.ordClass p q).card : ℚ) + 2)) := by
      have ha1 : (1 : ℚ) ≤ (K.ordClass p q).card := by exact_mod_cast Finset.card_pos.2 hact_pq.2.1
      exact div_pos (by linarith) (by nlinarith)
    have hdef_lt : 2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) := by linarith
    have hdeg6 : 6 ≤ K.deg (q, v) := by
      have hw : 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) < 1 / 12 := by linarith
      have hd_pos : (0 : ℚ) < 2 * ((K.deg (q, v) : ℚ) + 1) := by
        have : (0 : ℚ) < (K.deg (q, v) : ℚ) + 1 := Nat.cast_add_one_pos _
        linarith
      rw [div_lt_div_iff₀ hd_pos (by norm_num)] at hw
      have hq : (5 : ℚ) < K.deg (q, v) := by linarith
      have hnat : 5 < K.deg (q, v) := by exact_mod_cast hq
      omega
    exact ⟨hsw2, hsum1, by rw [hparts_k, card_singleton],
      p, q, hor, s, v, hsw0, hsw1, htv', hv_ord, hparts_k, hbound, hdef_lt, hdeg6⟩
  rcases le_total (K.switches j).card (K.switches i).card with hji | hij_le
  · exact helper hij hik hjk (Or.inl ⟨rfl, rfl⟩) hact hni1 hni2 hji
  · exact helper hij.symm hjk hik (Or.inr ⟨rfl, rfl⟩) ((isActive_symm K).1 hact) hni2 hni1 hij_le

lemma lem_one_active {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hact : K.isActive i j) (hni1 : ¬ K.isActive i k) (hni2 : ¬ K.isActive j k) :
    (23 / 12 : ℚ) < K.Phi ∧
    (K.Phi < 2 →
      K.switches k = ∅ ∧
      (K.switches i).card + (K.switches j).card = 1 ∧
      (K.parts k).card = 1 ∧
      ∃ p q : Fin 3, ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) ∧
        ∃ s v : V,
          K.switches p = {s} ∧
          K.switches q = ∅ ∧
          K.isSwitchTarget p s v ∧
          v ∈ K.ordClass q p ∧
          K.parts k = {v} ∧
          (23 / 12 : ℚ) + ((K.ordClass p q).card : ℚ) /
            (2 * (((K.ordClass p q).card : ℚ) + 1) * (((K.ordClass p q).card : ℚ) + 2)) ≤
          K.Phi - 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) ∧
          2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (q, v) : ℚ) + 1)) ∧
          6 ≤ K.deg (q, v)) := by
  obtain ⟨K', hEx', hPhi', hle2', hni', hord', hge2'⟩ := lem_pruning hK
  have hact' : ∀ p q, K'.isActive p q ↔ K.isActive p q := fun p q => by
    simp only [isActive, hord']
  have hres' := lem_one_active_pruned hEx' (hni' hni) hle2' hij hik hjk
    ((hact' i j).2 hact) (fun h => hni1 ((hact' i k).1 h)) (fun h => hni2 ((hact' j k).1 h))
  refine ⟨lt_of_lt_of_le hres'.1 hPhi', fun hlt => ?_⟩
  have hlt' : K'.Phi < 2 := lt_of_le_of_lt hPhi' hlt
  obtain ⟨hswk', hsum1', _⟩ := hres'.2 hlt'
  have hle2_orig : ∀ t : Fin 3, (K.switches t).card ≤ 2 := by
    intro t
    by_contra hgt
    push Not at hgt
    have h2' := hge2' t (by omega)
    rcases fin3_trichotomy i j k hjk hij hik t with rfl | rfl | rfl
    · omega
    · omega
    · rw [hswk', card_empty] at h2'; omega
  exact (lem_one_active_pruned hK hni hle2_orig hij hik hjk hact hni1 hni2).2 hlt

/- ### Lemma `lem_deficient` -/

/-- Helper: any exact graph with no isolates satisfies `23/12 < K.Phi`. -/
private lemma Phi_gt_23_12_noIsolates {K : TriGraph V} (hK : K.IsExact) (hni : K.NoIsolates) :
    (23 / 12 : ℚ) < K.Phi := by
  by_cases h01 : K.isActive 0 1 <;> by_cases h02 : K.isActive 0 2 <;> by_cases h12 : K.isActive 1 2
  · have := lem_two_active hK hni ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩; linarith
  · have := lem_two_active hK hni ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩; linarith
  · have := lem_two_active hK hni ⟨1, 0, 2, by decide, by decide, by decide, (isActive_symm K).1 h01, h12⟩; linarith
  · exact (lem_one_active hK hni (by decide) (by decide) (by decide) h01 h02 h12).1
  · have := lem_two_active hK hni ⟨2, 0, 1, by decide, by decide, by decide, (isActive_symm K).1 h02, (isActive_symm K).1 h12⟩; linarith
  · exact (lem_one_active hK hni (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      h02 h01 (fun h => h12 ((isActive_symm K).1 h))).1
  · exact (lem_one_active hK hni (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      h12 (fun h => h01 ((isActive_symm K).1 h)) (fun h => h02 ((isActive_symm K).1 h))).1
  · have hno : ∀ p q, ¬ K.isActive p q := by
      intro p q
      fin_cases p <;> fin_cases q
      · exact not_isActive_self K 0
      · exact h01
      · exact h02
      · exact fun h => h01 ((isActive_symm K).1 h)
      · exact not_isActive_self K 1
      · exact h12
      · exact fun h => h02 ((isActive_symm K).1 h)
      · exact fun h => h12 ((isActive_symm K).1 h)
      · exact not_isActive_self K 2
    have := lem_no_active hK hni hno; linarith

lemma card_allIsolates (K : TriGraph V) :
    (K.allIsolates).card = ∑ i : Fin 3, (K.isolates i).card := by
  have heq : K.allIsolates = Finset.univ.biUnion fun i => (K.isolates i).image (i, ·) := by
    ext ⟨i, x⟩
    simp [allIsolates, isolates, mem_verts]
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective]
    intro a b hab; exact (Prod.mk.inj hab).2
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hij (Prod.mk.inj h).1.symm

lemma lem_deficient {K : TriGraph V} (hK : K.IsExact) :
    (23 / 12 : ℚ) < K.Phi ∧
    (K.Phi < 2 →
      K.NoIsolates ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        K.isActive i j ∧ ¬ K.isActive i k ∧ ¬ K.isActive j k ∧
        (K.switches i).card = 1 ∧ K.switches j = ∅ ∧ K.switches k = ∅ ∧
        ∃ s v : V,
          K.switches i = {s} ∧
          K.isSwitchTarget i s v ∧
          K.parts k = {v} ∧
          v ∈ K.ordClass j i ∧
          2 ≤ (K.parts j).card ∧
          2 ≤ (K.parts i).card ∧
          6 ≤ K.deg (j, v) ∧
          2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (j, v) : ℚ) + 1))) := by
  set K' := K.delete K.allIsolates
  have hEx' : K'.IsExact := delete_isExact hK K.allIsolates
  have hni' : K'.NoIsolates := delete_allIsolates_noIsolates K
  have hPhi_le : K'.Phi ≤ K.Phi := delete_allIsolates_Phi_le K
  have hgt' : (23 / 12 : ℚ) < K'.Phi := Phi_gt_23_12_noIsolates hEx' hni'
  refine ⟨lt_of_lt_of_le hgt' hPhi_le, fun hlt => ?_⟩
  -- Step 1: K has no isolated vertices
  have hni : K.NoIsolates := by
    by_contra hnot
    have hpos_iso : 1 ≤ (K.allIsolates).card := by
      unfold NoIsolates at hnot; push Not at hnot
      obtain ⟨u, hu, hdeg0⟩ := hnot
      exact Finset.card_pos.2 ⟨u, mem_filter.2 ⟨hu, hdeg0⟩⟩
    have hex_sw : ∃ u ∈ K'.verts, K'.isSwitch u := by
      by_contra hns
      push Not at hns
      have := lem_no_switch_ge2 K' hns
      linarith
    obtain ⟨⟨p, x⟩, _, hsw⟩ := hex_sw
    obtain ⟨y, hty⟩ := (isSwitch_iff_exists_target hEx' p x).1 hsw
    have hne : ∀ t : Fin 3, (K'.parts t).Nonempty := by
      intro t
      by_cases htp : t = p
      · subst htp; exact ⟨x, hty.1⟩
      · exact ⟨y, (K'.adj_mem _ _ (hty.2 t htp)).2⟩
    have hadd := delete_allIsolates_Phi_add_third K hne
    have hpos' : (1 : ℚ) ≤ (K.allIsolates).card := by exact_mod_cast hpos_iso
    linarith
  -- Step 2: K has exactly one active pair
  have hex_one : ∃ i0 j0 k0 : Fin 3, i0 ≠ j0 ∧ i0 ≠ k0 ∧ j0 ≠ k0 ∧
      K.isActive i0 j0 ∧ ¬ K.isActive i0 k0 ∧ ¬ K.isActive j0 k0 := by
    by_cases h01 : K.isActive 0 1 <;> by_cases h02 : K.isActive 0 2 <;> by_cases h12 : K.isActive 1 2
    · exfalso; have := lem_two_active hK hni ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩; linarith
    · exfalso; have := lem_two_active hK hni ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩; linarith
    · exfalso; have := lem_two_active hK hni ⟨1, 0, 2, by decide, by decide, by decide, (isActive_symm K).1 h01, h12⟩; linarith
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02, h12⟩
    · exfalso; have := lem_two_active hK hni ⟨2, 0, 1, by decide, by decide, by decide, (isActive_symm K).1 h02, (isActive_symm K).1 h12⟩; linarith
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h01, fun h => h12 ((isActive_symm K).1 h)⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, fun h => h01 ((isActive_symm K).1 h), fun h => h02 ((isActive_symm K).1 h)⟩
    · exfalso
      have hno : ∀ p q, ¬ K.isActive p q := by
        intro p q
        fin_cases p <;> fin_cases q
        · exact not_isActive_self K 0
        · exact h01
        · exact h02
        · exact fun h => h01 ((isActive_symm K).1 h)
        · exact not_isActive_self K 1
        · exact h12
        · exact fun h => h02 ((isActive_symm K).1 h)
        · exact fun h => h12 ((isActive_symm K).1 h)
        · exact not_isActive_self K 2
      have := lem_no_active hK hni hno; linarith
  obtain ⟨i0, j0, k, hi0j0, hi0k, hj0k, hact0, hni10, hni20⟩ := hex_one
  obtain ⟨hswk, _, _, i, j, hor, s, v, hswi, hswj, htv, hv_ord, hpartsk, _, hdef_lt, hdeg6⟩ :=
    (lem_one_active hK hni hi0j0 hi0k hj0k hact0 hni10 hni20).2 hlt
  have hij : i ≠ j := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hi0j0; exact hi0j0.symm
  have hik : i ≠ k := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hi0k; exact hj0k
  have hjk : j ≠ k := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hj0k; exact hi0k
  have hact : K.isActive i j := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hact0; exact (isActive_symm K).1 hact0
  have hni1 : ¬ K.isActive i k := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hni10; exact hni20
  have hni2 : ¬ K.isActive j k := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hni20; exact hni10
  have hswi_card : (K.switches i).card = 1 := by rw [hswi, card_singleton]
  have hpi2 : 2 ≤ (K.parts i).card := by
    have := card_part_noIsolates K hni i j k hij hik hjk
    have ha1 : 1 ≤ (K.ordClass i j).card := Finset.card_pos.2 hact.2.1
    omega
  -- Show 2 ≤ (K.parts j).card (if (K.parts j).card = 1, then Phi > 2!)
  have hpj2 : 2 ≤ (K.parts j).card := by
    have hcard_j := card_part_noIsolates K hni j i k hij.symm hjk hik
    have hb1 : 1 ≤ (K.ordClass j i).card := Finset.card_pos.2 hact.2.2
    by_contra hlt2
    have hbj : (K.parts j).card = 1 := by omega
    have hb_eq1 : (K.ordClass j i).card = 1 := by omega
    set σ := permOfTriple hij hik hjk
    set M := K.permute σ
    have hM_Ex : M.IsExact := permute_isExact hK σ
    have hM_ni : M.NoIsolates := (permute_noIsolates K σ).2 hni
    have hM_Phi := Phi_eq_noIsolates hM_Ex hM_ni
    have hM_sw0 : (M.switches 0).card = 1 := by rw [permute_switches]; simpa [σ] using hswi_card
    have hM_sw1 : M.switches 1 = ∅ := by rw [permute_switches]; simpa [σ] using hswj
    have hM_sw2 : M.switches 2 = ∅ := by rw [permute_switches]; simpa [σ] using hswk
    have hM_02 : ¬ M.isActive 0 2 := by rw [permute_isActive]; simpa [σ] using hni1
    have hM_12 : ¬ M.isActive 1 2 := by rw [permute_isActive]; simpa [σ] using hni2
    have hM_20 : ¬ M.isActive 2 0 := fun h => hM_02 ((isActive_symm M).1 h)
    obtain ⟨e12, e21⟩ := (lem_inactive_structure hM_Ex (by decide : (1 : Fin 3) ≠ 2) hM_12).1 (by simp [hM_sw1, hM_sw2])
    obtain ⟨e02, h20_lo, h20_hi, h20_c⟩ :=
      (lem_inactive_structure hM_Ex (by decide : (2 : Fin 3) ≠ 0) hM_20).2 (by simp [hM_sw0, hM_sw2])
    set a := (M.ordClass 0 1).card
    have ha1 : 1 ≤ a := by
      show 1 ≤ ((K.permute σ).ordClass 0 1).card
      rw [permute_ordClass]; exact Finset.card_pos.2 hact.2.1
    have hM_b1 : (M.ordClass 1 0).card = 1 := by
      rw [permute_ordClass]; simpa [σ] using hb_eq1
    have hM_p0 : (M.parts 0).card = a + 1 := by
      have := card_part_noIsolates M hM_ni 0 1 2 (by decide) (by decide) (by decide)
      simp only [e02, card_empty, add_zero] at this; omega
    have hM_p1 : (M.parts 1).card = 1 := by exact hbj
    have hM_p2 : (M.parts 2).card = 1 := by
      show (K.parts k).card = 1; rw [hpartsk, card_singleton]
    have hM_ord01 := ordClass_zero_swDeg_bound M (i := 0) (j := 1)
      (fun x hx => swDeg_zero_of_switches_empty hM_sw1 hx)
    rw [hM_b1] at hM_ord01
    have hM_ord10 : (1 : ℚ) / (2 * ((a : ℚ) + 2)) ≤
        (1 / 2 : ℚ) * ∑ y ∈ M.ordClass 1 0, (1 : ℚ) / (M.deg (1, y) + 1) := by
      obtain ⟨y0, hy0⟩ := Finset.card_eq_one.1 hM_b1
      rw [hy0, Finset.sum_singleton]
      have hy0_mem : y0 ∈ M.ordClass 1 0 := by rw [hy0]; exact mem_singleton_self y0
      have hd := ordClass_deg_le M hy0_mem
      have hsw_le : M.swDeg (1, y0) ≤ 1 := by
        have hsum := sum_swDeg_le_switches hM_Ex (by decide : (1 : Fin 3) ≠ 0)
        rw [hy0, Finset.sum_singleton, hM_sw0] at hsum; exact hsum
      have hd' : (M.deg (1, y0) : ℚ) ≤ a + 1 := by exact_mod_cast le_trans hd (Nat.add_le_add_left hsw_le _)
      have ha2_pos : (0 : ℚ) < (a : ℚ) + 2 := by
        have : (0 : ℚ) ≤ a := Nat.cast_nonneg _; linarith
      have h1 : (1 : ℚ) / ((a : ℚ) + 2) ≤ 1 / (M.deg (1, y0) + 1) := by
        rw [div_le_div_iff₀ ha2_pos (Nat.cast_add_one_pos _)]; linarith
      have : (1 : ℚ) / (2 * ((a : ℚ) + 2)) = (1 / 2 : ℚ) * (1 / ((a : ℚ) + 2)) := by field_simp
      linarith
    have hM_ord20 : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * ∑ z ∈ M.ordClass 2 0, (1 : ℚ) / (M.deg (2, z) + 1) := by
      have hc20 : (M.ordClass 2 0).card = 1 := by simp [hM_sw0, hM_sw2] at h20_hi; omega
      exact inactive_cauchy_val 1 1 (1 / 4) hc20 (by simp [hM_sw0, hM_sw2]) h20_c (by norm_num)
    rw [hM_p0, hM_p1, hM_p2, hM_sw0, hM_sw1, hM_sw2, e02, e12, e21] at hM_Phi
    simp only [card_empty, sum_empty, mul_zero, add_zero] at hM_Phi
    have hM_eq : M.Phi = K.Phi := permute_Phi K σ
    have ha1' : (1 : ℚ) ≤ a := by exact_mod_cast ha1
    have hge2 : (2 : ℚ) ≤
        1 / (((a + 1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) +
        (((1 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 +
        (a : ℚ) / (2 * (((1 : ℕ) : ℚ) + 1)) + 1 / (2 * ((a : ℚ) + 2)) + 1 / 4 := by
      have heq :
          (1 / (((a + 1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) + 1 / (((1 : ℕ) : ℚ) + 1) +
            (((1 : ℕ) : ℚ) + (0 : ℕ) + (0 : ℕ)) / 6 +
            (a : ℚ) / (2 * (((1 : ℕ) : ℚ) + 1)) + 1 / (2 * ((a : ℚ) + 2)) + 1 / 4) - 2 =
          (3 * (a : ℚ) ^ 2 - a + 4) / (12 * ((a : ℚ) + 2)) := by
        push_cast; field_simp; ring
      have hnn : 0 ≤ (3 * (a : ℚ) ^ 2 - a + 4) / (12 * ((a : ℚ) + 2)) :=
        div_nonneg (by nlinarith) (by linarith)
      linarith
    linarith
  exact ⟨hni, i, j, k, hij, hik, hjk, hact, hni1, hni2, hswi_card, hswj, hswk,
    s, v, hswi, htv, hpartsk, hv_ord, hpj2, hpi2, hdeg6, hdef_lt⟩

/- ### Lemma `lem_isolate_surplus` -/

lemma lem_isolate_surplus {K : TriGraph V} (hK : K.IsExact)
    (h2 : ∀ i : Fin 3, 2 ≤ (K.parts i).card) :
    (2 : ℚ) + ((∑ i : Fin 3, (K.isolates i).card : ℕ) : ℚ) / 6 ≤ K.Phi := by
  set I := ∑ i : Fin 3, (K.isolates i).card
  rcases eq_or_ne I 0 with hI0 | hI_pos
  · -- No isolates: if Phi < 2, lem_deficient yields a part of size 1, contradicting h2
    rw [hI0]; norm_num
    by_contra hlt
    push Not at hlt
    obtain ⟨_, _, _, k, _, _, _, _, _, _, _, _, _, _, v, _, _, hpk, _⟩ := (lem_deficient hK).2 hlt
    have h1 := h2 k
    rw [hpk, card_singleton] at h1
    omega
  · -- At least one isolate
    set K' := K.delete K.allIsolates
    have hEx' : K'.IsExact := delete_isExact hK K.allIsolates
    by_cases hne : ∀ i : Fin 3, (K'.parts i).Nonempty
    · have hadd := delete_allIsolates_Phi_add_third K hne
      rw [card_allIsolates] at hadd
      have hgt := (lem_deficient hEx').1
      have hI1 : (1 : ℚ) ≤ I := by exact_mod_cast Nat.pos_of_ne_zero hI_pos
      linarith
    · -- Some part of K' is empty → K' has no switches → K'.Phi ≥ 2
      push Not at hne
      obtain ⟨i0, hi0⟩ := hne
      have hns' : K'.NoSwitches := by
        intro ⟨p, x⟩ _ hsw
        obtain ⟨y, hty⟩ := (isSwitch_iff_exists_target hEx' p x).1 hsw
        by_cases hp0 : p = i0
        · subst hp0
          have hx := hty.1
          rw [hi0] at hx; exact notMem_empty _ hx
        · have hy := (K'.adj_mem _ _ (hty.2 i0 (Ne.symm hp0))).2
          rw [hi0] at hy; exact notMem_empty _ hy
      have hK'_ge2 : (2 : ℚ) ≤ K'.Phi := lem_no_switch_ge2 K' hns'
      have hsub := delete_allIsolates_Phi_sub K
      have hsum_ge : ∑ i : Fin 3, ((K.isolates i).card : ℚ) / 6 ≤
          ∑ i : Fin 3, (((K.isolates i).card : ℚ) / 2 +
            (1 / (((K.parts i).card : ℚ) + 1) - 1 / (((K'.parts i).card : ℚ) + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsplit := part_card_eq_delete_allIsolates_add K i
        rw [hsplit]
        set h := (K'.parts i).card
        set k := (K.isolates i).card
        rcases eq_or_ne h 0 with hh0 | hh_ne
        · have hk2 : 2 ≤ k := by
            have := h2 i
            have hsp : (K.parts i).card = h + k := hsplit
            omega
          have hgain := isolate_empty_part_gain k hk2
          rw [hh0]; simp only [zero_add, Nat.cast_zero, div_one]; linarith
        · rcases eq_or_ne k 0 with hk0 | hk_ne
          · simp [hk0]
          · have hh1 : (1 : ℚ) ≤ h := by exact_mod_cast Nat.pos_of_ne_zero hh_ne
            have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
            have heq : ((k : ℚ) / 2 + (1 / (((h + k : ℕ) : ℚ) + 1) - 1 / ((h : ℚ) + 1))) -
                (k : ℚ) / 3 =
                (k : ℚ) * (((h : ℚ) + 1) * ((h : ℚ) + k + 1) - 6) /
                  (6 * ((h : ℚ) + 1) * ((h : ℚ) + k + 1)) := by
              push_cast; field_simp; ring
            have hnn : 0 ≤ (k : ℚ) * (((h : ℚ) + 1) * ((h : ℚ) + k + 1) - 6) /
                (6 * ((h : ℚ) + 1) * ((h : ℚ) + k + 1)) := by
              apply div_nonneg
              · have : (6 : ℚ) ≤ ((h : ℚ) + 1) * ((h : ℚ) + k + 1) := by nlinarith
                nlinarith
              · nlinarith
            linarith
      have hcast : ((I : ℕ) : ℚ) / 6 = ∑ i : Fin 3, ((K.isolates i).card : ℚ) / 6 := by
        simp only [I, Nat.cast_sum, Finset.sum_div]
      linarith

end TriGraph

end Erdos643Rank3
end Mod_Rank3Sec3

end Erdos643
