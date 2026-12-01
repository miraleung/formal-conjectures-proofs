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

public import Erdos643PartsI.Defs
public import Mathlib

/-!
# Ranks t = 1 and t = 2 (Projective Plane Construction and Kővári–Sós–Turán)
-/

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace Erdos643

open Filter Asymptotics

/- === Module: Case12 === -/
section Mod_Case12
namespace Erdos643Case12

open Filter Asymptotics

/- ### General helper lemmas -/

lemma card_add_one_le_forcingThreshold {n t : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H.IsUniform t) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    H.card + 1 ≤ Erdos643.forcingThreshold n t := by
  by_contra hlt
  have hle : Erdos643.forcingThreshold n t ≤ H.card := by omega
  exact hfree ((Erdos643.forcingThreshold_le_iff n t H.card).mp hle H hH le_rfl)

lemma mapFamily_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (H : Finset (Finset α)) :
    (H.image (Finset.map f)).card = H.card := by
  refine Finset.card_image_of_injective H ?_
  intro s t hst
  ext x
  have h := Finset.ext_iff.mp hst (f x)
  simpa using h

lemma mapFamily_isUniform {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {H : Finset (Finset α)} {t : ℕ} (hH : H.IsUniform t) :
    (H.image (Finset.map f)).IsUniform t := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
  rw [Finset.card_map]
  exact hH s hs

lemma mapFamily_not_hasRepeatedDisjointUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {H : Finset (Finset α)} (hfree : ¬ H.HasRepeatedDisjointUnion) :
    ¬ (H.image (Finset.map f)).HasRepeatedDisjointUnion := by
  rintro ⟨A', hA', B', hB', C', hC', D', hD', hAB, hCD, hU, hneAB, hneCD, hneAC, hneAD, hneBC, hneBD⟩
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  rcases Finset.mem_image.mp hD' with ⟨D, hD, rfl⟩
  have hmap_inj : Function.Injective (Finset.map f) := by
    intro s t hst
    ext x
    have h := Finset.ext_iff.mp hst (f x)
    simpa using h
  refine hfree ⟨A, hA, B, hB, C, hC, D, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left] at hAB ⊢
    intro x hxA hxB
    exact hAB (Finset.mem_map.mpr ⟨x, hxA, rfl⟩) (Finset.mem_map.mpr ⟨x, hxB, rfl⟩)
  · rw [Finset.disjoint_left] at hCD ⊢
    intro x hxC hxD
    exact hCD (Finset.mem_map.mpr ⟨x, hxC, rfl⟩) (Finset.mem_map.mpr ⟨x, hxD, rfl⟩)
  · apply hmap_inj
    rw [Finset.map_union, Finset.map_union, hU]
  · exact fun h => hneAB (congrArg _ h)
  · exact fun h => hneCD (congrArg _ h)
  · exact fun h => hneAC (congrArg _ h)
  · exact fun h => hneAD (congrArg _ h)
  · exact fun h => hneBC (congrArg _ h)
  · exact fun h => hneBD (congrArg _ h)

/- ### Part 1: `t = 1` -/

lemma not_hasRepeatedDisjointUnion_of_isUniform_one {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.IsUniform 1) : ¬ H.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, _hD, _, _, hU, _, _, hAC, _, hBC, _⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hH A hA)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hH B hB)
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (hH C hC)
  have hc : c ∈ ({a} : Finset V) ∪ {b} := by
    rw [hU]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self c)
  rcases Finset.mem_union.mp hc with hca | hcb
  · exact hAC (by rw [Finset.mem_singleton.mp hca])
  · exact hBC (by rw [Finset.mem_singleton.mp hcb])

theorem forcingThreshold_one (n : ℕ) : Erdos643.forcingThreshold n 1 = n + 1 := by
  apply le_antisymm
  · obtain ⟨H, hH, _, hcard⟩ := Erdos643.exists_avoiding_maximizer n 1
    have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 1 := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hH e he⟩
    have hle : H.card ≤ n := by
      calc H.card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 1).card := Finset.card_le_card hsub
        _ = n.choose 1 := by simp
        _ = n := Nat.choose_one_right n
    omega
  · let H := (Finset.univ : Finset (Fin n)).powersetCard 1
    have hH : H.IsUniform 1 := fun e he => (Finset.mem_powersetCard.mp he).2
    have hfree : ¬ H.HasRepeatedDisjointUnion := not_hasRepeatedDisjointUnion_of_isUniform_one hH
    have hcard : H.card = n := by simp [H]
    have hge := card_add_one_le_forcingThreshold H hH hfree
    omega

theorem forcingThreshold_one_isEquivalent :
    (fun n => (Erdos643.forcingThreshold n 1 : ℝ)) ~[Filter.atTop] (fun n => (n : ℝ)) := by
  have heq : (fun n : ℕ => (Erdos643.forcingThreshold n 1 : ℝ)) = (fun n : ℕ => (n : ℝ) + 1) := by
    ext n
    rw [forcingThreshold_one n]
    push_cast
    rfl
  rw [heq]
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp only [Pi.div_apply]
    field_simp
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)

/- ### Part 2: `t = 2` upper bound (Kővári–Sós–Turán) -/

def nbr {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (v : V) : Finset V :=
  Finset.univ.filter fun u => ({u, v} : Finset V) ∈ H

lemma ne_of_mem_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.IsUniform 2) {u v : V} (hu : u ∈ nbr H v) : u ≠ v := by
  intro heq
  subst heq
  have hmem : ({u, u} : Finset V) ∈ H := (Finset.mem_filter.mp hu).2
  have hcard := hH _ hmem
  simp at hcard

lemma sum_nbr_card_eq_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.IsUniform 2) :
    ∑ v : V, (nbr H v).card = 2 * H.card := by
  have hdeg : ∀ v : V, (nbr H v).card = (H.filter fun e => v ∈ e).card := by
    intro v
    refine Finset.card_bij (fun u _ => ({u, v} : Finset V)) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by simp⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne₁ : u₁ ≠ v := ne_of_mem_nbr hH hu₁
      have hmem : u₁ ∈ ({u₂, v} : Finset V) := by
        rw [← heq]
        simp
      rcases Finset.mem_insert.mp hmem with rfl | hv
      · rfl
      · exact (hne₁ (Finset.mem_singleton.mp hv)).elim
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
      have hcard : (e.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hve, hH e heH]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      have he_eq : ({u, v} : Finset V) = e := by
        rw [← Finset.insert_erase hve, hu, Finset.pair_comm]
      refine ⟨u, ?_, he_eq⟩
      rw [nbr, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he_eq.symm ▸ heH⟩
  simp_rw [hdeg]
  have hswap : ∑ v : V, (H.filter fun e => v ∈ e).card = ∑ e ∈ H, e.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  rw [hswap]
  calc ∑ e ∈ H, e.card
      = ∑ _e ∈ H, 2 := Finset.sum_congr rfl fun e he => hH e he
    _ = H.card * 2 := by simp
    _ = 2 * H.card := Nat.mul_comm _ _

lemma not_common_two_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.IsUniform 2) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {x y v₁ v₂ : V} (hxy : x ≠ y) (hv : v₁ ≠ v₂)
    (hx₁ : x ∈ nbr H v₁) (hy₁ : y ∈ nbr H v₁)
    (hx₂ : x ∈ nbr H v₂) (hy₂ : y ∈ nbr H v₂) : False := by
  have hxv₁ : x ≠ v₁ := ne_of_mem_nbr hH hx₁
  have hyv₁ : y ≠ v₁ := ne_of_mem_nbr hH hy₁
  have hxv₂ : x ≠ v₂ := ne_of_mem_nbr hH hx₂
  have hyv₂ : y ≠ v₂ := ne_of_mem_nbr hH hy₂
  have hA : ({x, v₁} : Finset V) ∈ H := (Finset.mem_filter.mp hx₁).2
  have hB : ({y, v₂} : Finset V) ∈ H := (Finset.mem_filter.mp hy₂).2
  have hC : ({x, v₂} : Finset V) ∈ H := (Finset.mem_filter.mp hx₂).2
  have hD : ({y, v₁} : Finset V) ∈ H := (Finset.mem_filter.mp hy₁).2
  refine hfree ⟨{x, v₁}, hA, {y, v₂}, hB, {x, v₂}, hC, {y, v₁}, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> contradiction
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> contradiction
  · ext a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro h
    have hx : x ∈ ({y, v₂} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> contradiction
  · intro h
    have hx : x ∈ ({y, v₁} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> contradiction
  · intro h
    have hv₁' : v₁ ∈ ({x, v₂} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁'
    rcases hv₁' with rfl | rfl
    · exact hxv₁ rfl
    · exact hv rfl
  · intro h
    have hx : x ∈ ({y, v₁} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> contradiction
  · intro h
    have hy : y ∈ ({x, v₂} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hyv₂ rfl
  · intro h
    have hv₂' : v₂ ∈ ({y, v₁} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂'
    rcases hv₂' with rfl | rfl
    · exact hyv₂ rfl
    · exact hv rfl

lemma sum_choose_two_nbr_le {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H.IsUniform 2) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    ∑ v : Fin n, (nbr H v).card.choose 2 ≤ n.choose 2 := by
  let P2 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h1 : ∀ v : Fin n, (nbr H v).card.choose 2 = (P2.filter fun S => S ⊆ nbr H v).card := by
    intro v
    rw [← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [P2, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  simp_rw [h1]
  have hswap : ∑ v : Fin n, (P2.filter fun S => S ⊆ nbr H v).card =
      ∑ S ∈ P2, (Finset.univ.filter fun v : Fin n => S ⊆ nbr H v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hle1 : ∀ S ∈ P2, (Finset.univ.filter fun v : Fin n => S ⊆ nbr H v).card ≤ 1 := by
    intro S hS
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    by_contra hne
    have hS1 : S ⊆ nbr H v₁ := (Finset.mem_filter.mp hv₁).2
    have hS2 : S ⊆ nbr H v₂ := (Finset.mem_filter.mp hv₂).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    exact not_common_two_nbrs hH hfree hxy hne
      (hS1 (by simp)) (hS1 (by simp)) (hS2 (by simp)) (hS2 (by simp))
  calc ∑ S ∈ P2, (Finset.univ.filter fun v : Fin n => S ⊆ nbr H v).card
      ≤ ∑ _S ∈ P2, 1 := Finset.sum_le_sum hle1
    _ = P2.card := by simp
    _ = n.choose 2 := by simp [P2]

lemma two_mul_choose_two_real (k : ℕ) : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

theorem forcingThreshold_two_upper (n : ℕ) :
    (Erdos643.forcingThreshold n 2 : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n + (n : ℝ) / 4 + 2 := by
  obtain ⟨H, hH, hfree, hmax⟩ := Erdos643.exists_avoiding_maximizer n 2
  have hsum_deg_nat := sum_nbr_card_eq_two_mul_card hH
  have hcherries_nat := sum_choose_two_nbr_le hH hfree
  have hsum_deg : ∑ v : Fin n, ((nbr H v).card : ℝ) = 2 * (H.card : ℝ) := by
    exact_mod_cast hsum_deg_nat
  have hcherries : ∑ v : Fin n, (((nbr H v).card : ℝ) ^ 2 - ((nbr H v).card : ℝ)) ≤
      (n : ℝ) ^ 2 - (n : ℝ) := by
    have h1 : (2 : ℝ) * ∑ v : Fin n, ((nbr H v).card.choose 2 : ℝ) ≤
        (2 : ℝ) * (n.choose 2 : ℝ) := by
      have hcast : (∑ v : Fin n, ((nbr H v).card.choose 2 : ℝ)) ≤ (n.choose 2 : ℝ) := by
        exact_mod_cast hcherries_nat
      linarith
    rw [Finset.mul_sum] at h1
    simp_rw [two_mul_choose_two_real] at h1
    exact h1
  have hsum_sq_le : ∑ v : Fin n, ((nbr H v).card : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 - (n : ℝ) + 2 * (H.card : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_deg] at hcherries
    linarith
  have hcs : (∑ v : Fin n, ((nbr H v).card : ℝ)) ^ 2 ≤
      (n : ℝ) * ∑ v : Fin n, ((nbr H v).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun v => ((nbr H v).card : ℝ))
    simpa using h
  rw [hsum_deg] at hcs
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquad : 4 * (H.card : ℝ) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) ^ 2 - (n : ℝ) + 2 * (H.card : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_sq_le hn0
    linarith
  have hsq : (2 * (H.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) * Real.sqrt n) ^ 2 := by
    have hsqrt_sq : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hn0]
      ring
    rw [hsqrt_sq]
    nlinarith [sq_nonneg (n : ℝ)]
  have hlin : 2 * (H.card : ℝ) - (n : ℝ) / 2 ≤ (n : ℝ) * Real.sqrt n := by
    have hrhs : 0 ≤ (n : ℝ) * Real.sqrt n := mul_nonneg hn0 (Real.sqrt_nonneg _)
    nlinarith
  have hm : (H.card : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n + (n : ℝ) / 4 := by
    linarith
  have hft : (Erdos643.forcingThreshold n 2 : ℝ) = (H.card : ℝ) + 1 := by
    exact_mod_cast hmax.symm
  linarith

/- ### Part 3: `t = 2` lower bound via Erdős–Rényi polarity graph on `PG(2, ZMod p)` -/

inductive PG2 (p : ℕ) : Type
  | aff (y z : ZMod p)
  | line (z : ZMod p)
  | pt
  deriving DecidableEq

def pg2Equiv (p : ℕ) : PG2 p ≃ (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit where
  toFun
    | .aff y z => Sum.inl (y, z)
    | .line z => Sum.inr (Sum.inl z)
    | .pt => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (y, z) => .aff y z
    | Sum.inr (Sum.inl z) => .line z
    | Sum.inr (Sum.inr ()) => .pt
  left_inv := by rintro (⟨y, z⟩ | z | ⟨⟩) <;> rfl
  right_inv := by rintro (⟨y, z⟩ | z | ⟨⟩) <;> rfl

instance instFintypePG2 (p : ℕ) [NeZero p] : Fintype (PG2 p) :=
  Fintype.ofEquiv _ (pg2Equiv p).symm

lemma card_pg2 (p : ℕ) [NeZero p] : Fintype.card (PG2 p) = p ^ 2 + p + 1 := by
  rw [Fintype.card_congr (pg2Equiv p)]
  simp [ZMod.card, sq, add_assoc]

def pg2Vec {p : ℕ} : PG2 p → ZMod p × ZMod p × ZMod p
  | .aff y z => (1, y, z)
  | .line z => (0, 1, z)
  | .pt => (0, 0, 1)

def vdot {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) : ZMod p :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def vcross {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def pg2Orth {p : ℕ} (u v : PG2 p) : Prop :=
  vdot (pg2Vec u) (pg2Vec v) = 0

instance instDecidablePG2Orth {p : ℕ} (u v : PG2 p) : Decidable (pg2Orth u v) :=
  inferInstanceAs (Decidable (vdot (pg2Vec u) (pg2Vec v) = 0))

lemma pg2Orth_symm {p : ℕ} {u v : PG2 p} (h : pg2Orth u v) : pg2Orth v u := by
  unfold pg2Orth vdot at h ⊢
  linear_combination h

lemma pg2Vec_ne_zero {p : ℕ} [Fact p.Prime] (u : PG2 p) :
    pg2Vec u ≠ (0, 0, 0) := by
  cases u with
  | aff y z => simp [pg2Vec]
  | line z => simp [pg2Vec]
  | pt => simp [pg2Vec]

lemma pg2Vec_eq_smul_imp_eq {p : ℕ} [Fact p.Prime] {u v : PG2 p} {s : ZMod p}
    (hs : s ≠ 0)
    (h1 : (pg2Vec u).1 = s * (pg2Vec v).1)
    (h2 : (pg2Vec u).2.1 = s * (pg2Vec v).2.1)
    (h3 : (pg2Vec u).2.2 = s * (pg2Vec v).2.2) : u = v := by
  cases u <;> cases v <;> simp only [pg2Vec] at h1 h2 h3
  · have hs1 : s = 1 := by linear_combination -h1
    subst hs1; simp at h2 h3; simp [h2, h3]
  · simp at h1
  · simp at h1
  · simp at h1; exact (hs h1.symm).elim
  · have hs1 : s = 1 := by linear_combination -h2
    subst hs1; simp at h3; simp [h3]
  · simp at h2
  · simp at h1; exact (hs h1.symm).elim
  · simp at h2; exact (hs h2.symm).elim
  · rfl

lemma vcross_pg2Vec_ne_zero {p : ℕ} [Fact p.Prime] {u v : PG2 p} (huv : u ≠ v) :
    vcross (pg2Vec u) (pg2Vec v) ≠ (0, 0, 0) := by
  intro h
  have h1 : (vcross (pg2Vec u) (pg2Vec v)).1 = 0 := congrArg Prod.fst h
  have h2 : (vcross (pg2Vec u) (pg2Vec v)).2.1 = 0 := congrArg (fun x => x.2.1) h
  have h3 : (vcross (pg2Vec u) (pg2Vec v)).2.2 = 0 := congrArg (fun x => x.2.2) h
  cases u <;> cases v <;> simp only [pg2Vec, vcross, mul_one, one_mul, mul_zero, zero_mul] at h1 h2 h3
  · apply huv
    have hz := sub_eq_zero.mp h2
    have hy := (sub_eq_zero.mp h3).symm
    rw [hy, hz]
  · simp at h3
  · simp at h2
  · simp at h3
  · apply huv
    have hz := (sub_eq_zero.mp h1).symm
    rw [hz]
  · simp at h1
  · simp at h2
  · simp at h1
  · exact huv rfl

lemma orth_eq_smul_vcross {p : ℕ} [Fact p.Prime]
    {u v w : ZMod p × ZMod p × ZMod p}
    (hc : vcross u v ≠ (0, 0, 0))
    (hw : w ≠ (0, 0, 0))
    (huw : vdot u w = 0) (hvw : vdot v w = 0) :
    ∃ s : ZMod p, s ≠ 0 ∧
      w.1 = s * (vcross u v).1 ∧
      w.2.1 = s * (vcross u v).2.1 ∧
      w.2.2 = s * (vcross u v).2.2 := by
  set c := vcross u v
  have hr1 : c.2.1 * w.2.2 - c.2.2 * w.2.1 = 0 := by
    have : c.2.1 * w.2.2 - c.2.2 * w.2.1 = v.1 * vdot u w - u.1 * vdot v w := by
      simp [c, vcross, vdot]; ring
    rw [this, huw, hvw]; ring
  have hr2 : c.2.2 * w.1 - c.1 * w.2.2 = 0 := by
    have : c.2.2 * w.1 - c.1 * w.2.2 = v.2.1 * vdot u w - u.2.1 * vdot v w := by
      simp [c, vcross, vdot]; ring
    rw [this, huw, hvw]; ring
  have hr3 : c.1 * w.2.1 - c.2.1 * w.1 = 0 := by
    have : c.1 * w.2.1 - c.2.1 * w.1 = v.2.2 * vdot u w - u.2.2 * vdot v w := by
      simp [c, vcross, vdot]; ring
    rw [this, huw, hvw]; ring
  have hcases : c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc
    rcases c with ⟨c1, c2, c3⟩
    simp only at hall
    rw [hall.1, hall.2.1, hall.2.2]
  rcases hcases with hc1 | hc2 | hc3
  · refine ⟨w.1 * c.1⁻¹, ?_, ?_, ?_, ?_⟩
    · intro hs
      have hw1 : w.1 = 0 := by
        have := mul_eq_zero.mp hs
        exact this.resolve_right (inv_ne_zero hc1)
      have hw2 : w.2.1 = 0 := by
        have : c.1 * w.2.1 = 0 := by linear_combination hr3 + c.2.1 * hw1
        exact (mul_eq_zero.mp this).resolve_left hc1
      have hw3 : w.2.2 = 0 := by
        have : c.1 * w.2.2 = 0 := by linear_combination -hr2 + c.2.2 * hw1
        exact (mul_eq_zero.mp this).resolve_left hc1
      apply hw
      rcases w with ⟨w1, w2, w3⟩
      simp only at hw1 hw2 hw3
      rw [hw1, hw2, hw3]
    · field_simp
    · apply mul_left_cancel₀ hc1
      calc c.1 * w.2.1 = c.2.1 * w.1 := sub_eq_zero.mp hr3
        _ = c.1 * (w.1 * c.1⁻¹ * c.2.1) := by field_simp
    · apply mul_left_cancel₀ hc1
      calc c.1 * w.2.2 = c.2.2 * w.1 := (sub_eq_zero.mp hr2).symm
        _ = c.1 * (w.1 * c.1⁻¹ * c.2.2) := by field_simp
  · refine ⟨w.2.1 * c.2.1⁻¹, ?_, ?_, ?_, ?_⟩
    · intro hs
      have hw2 : w.2.1 = 0 := (mul_eq_zero.mp hs).resolve_right (inv_ne_zero hc2)
      have hw1 : w.1 = 0 := by
        have : c.2.1 * w.1 = 0 := by linear_combination -hr3 + c.1 * hw2
        exact (mul_eq_zero.mp this).resolve_left hc2
      have hw3 : w.2.2 = 0 := by
        have : c.2.1 * w.2.2 = 0 := by linear_combination hr1 + c.2.2 * hw2
        exact (mul_eq_zero.mp this).resolve_left hc2
      apply hw
      rcases w with ⟨w1, w2, w3⟩
      simp only at hw1 hw2 hw3
      rw [hw1, hw2, hw3]
    · apply mul_left_cancel₀ hc2
      calc c.2.1 * w.1 = c.1 * w.2.1 := (sub_eq_zero.mp hr3).symm
        _ = c.2.1 * (w.2.1 * c.2.1⁻¹ * c.1) := by field_simp
    · field_simp
    · apply mul_left_cancel₀ hc2
      calc c.2.1 * w.2.2 = c.2.2 * w.2.1 := sub_eq_zero.mp hr1
        _ = c.2.1 * (w.2.1 * c.2.1⁻¹ * c.2.2) := by field_simp
  · refine ⟨w.2.2 * c.2.2⁻¹, ?_, ?_, ?_, ?_⟩
    · intro hs
      have hw3 : w.2.2 = 0 := (mul_eq_zero.mp hs).resolve_right (inv_ne_zero hc3)
      have hw1 : w.1 = 0 := by
        have : c.2.2 * w.1 = 0 := by linear_combination hr2 + c.1 * hw3
        exact (mul_eq_zero.mp this).resolve_left hc3
      have hw2 : w.2.1 = 0 := by
        have : c.2.2 * w.2.1 = 0 := by linear_combination -hr1 + c.2.1 * hw3
        exact (mul_eq_zero.mp this).resolve_left hc3
      apply hw
      rcases w with ⟨w1, w2, w3⟩
      simp only at hw1 hw2 hw3
      rw [hw1, hw2, hw3]
    · apply mul_left_cancel₀ hc3
      calc c.2.2 * w.1 = c.1 * w.2.2 := sub_eq_zero.mp hr2
        _ = c.2.2 * (w.2.2 * c.2.2⁻¹ * c.1) := by field_simp
    · apply mul_left_cancel₀ hc3
      calc c.2.2 * w.2.1 = c.2.1 * w.2.2 := (sub_eq_zero.mp hr1).symm
        _ = c.2.2 * (w.2.2 * c.2.2⁻¹ * c.2.1) := by field_simp
    · field_simp

lemma pg2Orth_common_unique {p : ℕ} [Fact p.Prime] {u v w₁ w₂ : PG2 p}
    (huv : u ≠ v)
    (hu₁ : pg2Orth u w₁) (hv₁ : pg2Orth v w₁)
    (hu₂ : pg2Orth u w₂) (hv₂ : pg2Orth v w₂) : w₁ = w₂ := by
  have hc := vcross_pg2Vec_ne_zero huv
  obtain ⟨s₁, hs₁, h11, h12, h13⟩ := orth_eq_smul_vcross hc (pg2Vec_ne_zero w₁) hu₁ hv₁
  obtain ⟨s₂, hs₂, h21, h22, h23⟩ := orth_eq_smul_vcross hc (pg2Vec_ne_zero w₂) hu₂ hv₂
  apply pg2Vec_eq_smul_imp_eq (s := s₁ * s₂⁻¹) (mul_ne_zero hs₁ (inv_ne_zero hs₂))
  · rw [h11, h21]; field_simp
  · rw [h12, h22]; field_simp
  · rw [h13, h23]; field_simp

lemma card_pg2Orth_ge {p : ℕ} [Fact p.Prime] (u : PG2 p) :
    p + 1 ≤ (Finset.univ.filter fun v : PG2 p => pg2Orth u v).card := by
  cases u with
  | pt =>
    have hcard : (Finset.univ.image (fun x : Option (ZMod p) =>
        match x with
        | none => PG2.line 0
        | some y => PG2.aff y 0)).card = p + 1 := by
      rw [Finset.card_image_of_injective]
      · simp [ZMod.card]
      · rintro (a | a) (b | b) h <;> simp at h ⊢; exact h
    rw [← hcard]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    rw [Finset.mem_filter]
    cases x with
    | none => exact ⟨Finset.mem_univ _, by simp [pg2Orth, pg2Vec, vdot]⟩
    | some y => exact ⟨Finset.mem_univ _, by simp [pg2Orth, pg2Vec, vdot]⟩
  | line c =>
    let f : Option (ZMod p) → PG2 p := fun x =>
      match x with
      | none => if c = 0 then PG2.pt else PG2.line (-c⁻¹)
      | some z => PG2.aff (-(c * z)) z
    have hf_inj : Function.Injective f := by
      rintro (a | a) (b | b) h
      · rfl
      · dsimp [f] at h; split_ifs at h
      · dsimp [f] at h; split_ifs at h
      · exact congrArg Option.some (PG2.aff.inj h).2
    have hcard : (Finset.univ.image f).card = p + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj]
      simp [ZMod.card]
    rw [← hcard]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases x with
    | none =>
      dsimp [f]
      by_cases hc : c = 0
      · simp [hc, pg2Orth, pg2Vec, vdot]
      · simp only [hc, ite_false, pg2Orth, pg2Vec, vdot]
        field_simp
        ring
    | some z =>
      simp only [f, pg2Orth, pg2Vec, vdot]
      ring
  | aff b c =>
    by_cases hb : b = 0
    · by_cases hc : c = 0
      · let f : Option (ZMod p) → PG2 p := fun x =>
          match x with
          | none => PG2.pt
          | some z => PG2.line z
        have hf_inj : Function.Injective f := by
          rintro (a | a) (b | b) h <;> simp [f] at h ⊢; exact h
        have hcard : (Finset.univ.image f).card = p + 1 := by
          rw [Finset.card_image_of_injective _ hf_inj]
          simp [ZMod.card]
        rw [← hcard]
        refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases x <;> simp [f, hb, hc, pg2Orth, pg2Vec, vdot]
      · let f : Option (ZMod p) → PG2 p := fun x =>
          match x with
          | none => PG2.line 0
          | some y => PG2.aff y (-c⁻¹)
        have hf_inj : Function.Injective f := by
          rintro (a | a) (b | b) h <;> simp [f] at h ⊢; exact h
        have hcard : (Finset.univ.image f).card = p + 1 := by
          rw [Finset.card_image_of_injective _ hf_inj]
          simp [ZMod.card]
        rw [← hcard]
        refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases x with
        | none => simp [f, hb, pg2Orth, pg2Vec, vdot]
        | some y =>
          simp only [f, hb, pg2Orth, pg2Vec, vdot]
          field_simp
          ring
    · let f : Option (ZMod p) → PG2 p := fun x =>
        match x with
        | none => if c = 0 then PG2.pt else PG2.line (-(c⁻¹ * b))
        | some z => PG2.aff (-(b⁻¹ * (1 + c * z))) z
      have hf_inj : Function.Injective f := by
        rintro (a | a) (b | b) h
        · rfl
        · dsimp [f] at h; split_ifs at h
        · dsimp [f] at h; split_ifs at h
        · exact congrArg Option.some (PG2.aff.inj h).2
      have hcard : (Finset.univ.image f).card = p + 1 := by
        rw [Finset.card_image_of_injective _ hf_inj]
        simp [ZMod.card]
      rw [← hcard]
      refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases x with
      | none =>
        dsimp [f]
        by_cases hc : c = 0
        · simp [hc, pg2Orth, pg2Vec, vdot]
        · simp only [hc, ite_false, pg2Orth, pg2Vec, vdot]
          field_simp
          ring
      | some z =>
        simp only [f, pg2Orth, pg2Vec, vdot]
        field_simp
        ring

lemma not_hasRepeatedDisjointUnion_of_common_nbr_unique {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.IsUniform 2)
    (huniq : ∀ u v w₁ w₂ : V, u ≠ v →
      ({u, w₁} : Finset V) ∈ H → ({v, w₁} : Finset V) ∈ H →
      ({u, w₂} : Finset V) ∈ H → ({v, w₂} : Finset V) ∈ H → w₁ = w₂) :
    ¬ H.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hU, _hneAB, _hneCD, hneAC, _hneAD, hneBC, _hneBD⟩
  obtain ⟨c₁, c₂, hc12, rfl⟩ := Finset.card_eq_two.mp (hH C hC)
  have hc1_mem : c₁ ∈ A ∪ B := by
    rw [hU]
    exact Finset.mem_union_left _ (by simp)
  have hc2_mem : c₂ ∈ A ∪ B := by
    rw [hU]
    exact Finset.mem_union_left _ (by simp)
  -- Helper: given x ∈ A, y ∈ B with {x, y} = {c₁, c₂}
  have hcontra : ∀ x y : V, x ∈ A → y ∈ B → ({x, y} : Finset V) = {c₁, c₂} → False := by
    intro x y hxA hyB hxyC
    have hcardA' : (A.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxA, hH A hA]
    obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hcardA'
    have hAeq : A = {x, x'} := by
      rw [← Finset.insert_erase hxA, hx']
    have hcardB' : (B.erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hyB, hH B hB]
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hcardB'
    have hBeq : B = {y, y'} := by
      rw [← Finset.insert_erase hyB, hy']
    have hx'A : x' ∈ A := by rw [hAeq]; simp
    have hy'B : y' ∈ B := by rw [hBeq]; simp
    have hx_ne_x' : x ≠ x' := by
      intro h; subst h; have hc := hH A hA; rw [hAeq] at hc; simp at hc
    have hy_ne_y' : y ≠ y' := by
      intro h; subst h; have hc := hH B hB; rw [hBeq] at hc; simp at hc
    have hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
      Finset.disjoint_left.mp hAB ha (h ▸ hb)
    have hx_ne_y' : x ≠ y' := hdisj x hxA y' hy'B
    have hx'_ne_y : x' ≠ y := hdisj x' hx'A y hyB
    have hx'_ne_y' : x' ≠ y' := hdisj x' hx'A y' hy'B
    have hx'_notC : x' ∉ ({c₁, c₂} : Finset V) := by
      rw [← hxyC]
      simp [hx_ne_x'.symm, hx'_ne_y]
    have hy'_notC : y' ∉ ({c₁, c₂} : Finset V) := by
      rw [← hxyC]
      simp [hx_ne_y'.symm, hy_ne_y'.symm]
    have hx'D : x' ∈ D := by
      have hmem : x' ∈ ({c₁, c₂} : Finset V) ∪ D := by
        rw [← hU]
        exact Finset.mem_union_left _ hx'A
      exact (Finset.mem_union.mp hmem).resolve_left hx'_notC
    have hy'D : y' ∈ D := by
      have hmem : y' ∈ ({c₁, c₂} : Finset V) ∪ D := by
        rw [← hU]
        exact Finset.mem_union_right _ hy'B
      exact (Finset.mem_union.mp hmem).resolve_left hy'_notC
    have hDeq : D = {x', y'} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [hH D hD, Finset.card_pair hx'_ne_y']
    have heq : x' = y := huniq x y' x' y hx_ne_y'
      (hAeq ▸ hA)
      (by rw [Finset.pair_comm]; exact hDeq ▸ hD)
      (hxyC.symm ▸ hC)
      (by rw [Finset.pair_comm]; exact hBeq ▸ hB)
    exact hx'_ne_y heq
  rcases Finset.mem_union.mp hc1_mem with hc1A | hc1B <;>
  rcases Finset.mem_union.mp hc2_mem with hc2A | hc2B
  · apply hneAC
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hsub : ({c₁, c₂} : Finset V) ⊆ A := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hAC : ({c₁, c₂} : Finset V) = A :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hH A hA, Finset.card_pair hc12])
      exact hAC ▸ hz
    · rw [hH A hA, Finset.card_pair hc12]
  · exact hcontra c₁ c₂ hc1A hc2B rfl
  · exact hcontra c₂ c₁ hc2A hc1B (Finset.pair_comm _ _)
  · apply hneBC
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · rw [hH B hB, Finset.card_pair hc12]

def pg2Edges (p : ℕ) [Fact p.Prime] : Finset (Finset (PG2 p)) :=
  ((Finset.univ : Finset (PG2 p)).powersetCard 2).filter fun e =>
    ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ pg2Orth u v

lemma mem_pg2Edges_pair_iff {p : ℕ} [Fact p.Prime] {u v : PG2 p} :
    ({u, v} : Finset (PG2 p)) ∈ pg2Edges p ↔ u ≠ v ∧ pg2Orth u v := by
  simp only [pg2Edges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, x, hx, y, hy, hxy, horth⟩
    have huv : u ≠ v := by
      intro h; subst h; simp at hcard
    refine ⟨huv, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact horth
    · exact pg2Orth_symm horth
    · exact (hxy rfl).elim
  · rintro ⟨huv, horth⟩
    exact ⟨Finset.card_pair huv, u, by simp, v, by simp, huv, horth⟩

lemma pg2Edges_isUniform (p : ℕ) [Fact p.Prime] : (pg2Edges p).IsUniform 2 := by
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

lemma pg2Edges_not_hasRepeatedDisjointUnion (p : ℕ) [Fact p.Prime] :
    ¬ (pg2Edges p).HasRepeatedDisjointUnion := by
  apply not_hasRepeatedDisjointUnion_of_common_nbr_unique (pg2Edges_isUniform p)
  intro u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂
  exact pg2Orth_common_unique huv
    (mem_pg2Edges_pair_iff.mp hu₁).2
    (mem_pg2Edges_pair_iff.mp hv₁).2
    (mem_pg2Edges_pair_iff.mp hu₂).2
    (mem_pg2Edges_pair_iff.mp hv₂).2

lemma two_mul_card_pg2Edges_ge (p : ℕ) [Fact p.Prime] :
    p * (p ^ 2 + p + 1) ≤ 2 * (pg2Edges p).card := by
  rw [← sum_nbr_card_eq_two_mul_card (pg2Edges_isUniform p)]
  have hdeg : ∀ u : PG2 p, p ≤ (nbr (pg2Edges p) u).card := by
    intro u
    have heq : nbr (pg2Edges p) u = (Finset.univ.filter fun v : PG2 p => pg2Orth u v).erase u := by
      ext v
      simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        mem_pg2Edges_pair_iff]
      constructor
      · rintro ⟨hvu, horth⟩
        exact ⟨hvu, pg2Orth_symm horth⟩
      · rintro ⟨hvu, horth⟩
        exact ⟨hvu, pg2Orth_symm horth⟩
    rw [heq]
    have hge := card_pg2Orth_ge u
    have herase := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun v : PG2 p => pg2Orth u v) (a := u)
    omega
  calc p * (p ^ 2 + p + 1)
      = (p ^ 2 + p + 1) * p := Nat.mul_comm _ _
    _ = ∑ _u : PG2 p, p := by simp [card_pg2]
    _ ≤ ∑ u : PG2 p, (nbr (pg2Edges p) u).card := Finset.sum_le_sum fun u _ => hdeg u

lemma forcingThreshold_two_lower_of_prime_strong (n p : ℕ) (hp : p.Prime)
    (hpn : p ^ 2 + p + 1 ≤ n) :
    p * (p ^ 2 + p + 1) / 2 + 1 ≤ Erdos643.forcingThreshold n 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard_le : Fintype.card (PG2 p) ≤ n := by
    rw [card_pg2 p]
    exact hpn
  let emb : PG2 p ↪ Fin n := (Fintype.equivFin (PG2 p)).toEmbedding.trans (Fin.castLEEmb hcard_le)
  let H : Finset (Finset (Fin n)) := (pg2Edges p).image (Finset.map emb)
  have hH : H.IsUniform 2 := mapFamily_isUniform emb (pg2Edges_isUniform p)
  have hfree : ¬ H.HasRepeatedDisjointUnion :=
    mapFamily_not_hasRepeatedDisjointUnion emb (pg2Edges_not_hasRepeatedDisjointUnion p)
  have hcard : H.card = (pg2Edges p).card := mapFamily_card emb (pg2Edges p)
  have hge_edges := two_mul_card_pg2Edges_ge p
  have hge_ft := card_add_one_le_forcingThreshold H hH hfree
  omega

theorem forcingThreshold_two_lower_of_prime (n p : ℕ) (hp : p.Prime)
    (hpn : p ^ 2 + p + 1 ≤ n) :
    p * (p ^ 2 - 1) / 2 ≤ Erdos643.forcingThreshold n 2 := by
  have hstrong := forcingThreshold_two_lower_of_prime_strong n p hp hpn
  have hle : p * (p ^ 2 - 1) ≤ p * (p ^ 2 + p + 1) :=
    Nat.mul_le_mul_left p (by omega)
  have hdiv : p * (p ^ 2 - 1) / 2 ≤ p * (p ^ 2 + p + 1) / 2 :=
    Nat.div_le_div_right hle
  omega

/- ### Part 4: `t = 2` asymptotic equivalence given prime gap hypothesis -/

lemma rpow_three_halves_eq_mul_sqrt (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]

lemma one_sub_six_mul_le_pow_six {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - 6 * ε ≤ (1 - ε) ^ 6 := by
  have h2 : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith
  have h3 : 1 - 3 * ε ≤ (1 - ε) ^ 3 := by nlinarith
  have h4 : 1 - 4 * ε ≤ (1 - ε) ^ 4 := by nlinarith
  have h5 : 1 - 5 * ε ≤ (1 - ε) ^ 5 := by nlinarith
  nlinarith

theorem forcingThreshold_two_isEquivalent_of_prime_gap
    (hgap : ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ (1 - ε) * x ≤ p ∧ (p : ℝ) ≤ x) :
    (fun n => (Erdos643.forcingThreshold n 2 : ℝ)) ~[Filter.atTop]
      (fun n => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    -- Choose small ε > 0 so that (1 - ε)^6 > 1 - δ
    let ε : ℝ := min (δ / 12) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    have hε_le_δ : ε ≤ δ / 12 := min_le_left _ _
    -- From hgap ε, get threshold X₀ for prime existence
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hgap ε hε_pos)
    -- Choose N large enough for both upper bound and lower bound
    have hupper_tendsto : Filter.Tendsto
        (fun n : ℕ => 1 / (2 * Real.sqrt n) + 4 / ((n : ℝ) * Real.sqrt n))
        Filter.atTop (nhds (0 + 0)) := by
      have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * Real.sqrt n)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt)
      have h2 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) / ((n : ℝ) * Real.sqrt n)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hsqrt)
      exact h1.add h2
    rw [add_zero] at hupper_tendsto
    have hev_upper : ∀ᶠ n : ℕ in Filter.atTop,
        1 / (2 * Real.sqrt n) + 4 / ((n : ℝ) * Real.sqrt n) < δ :=
      hupper_tendsto.eventually (Iio_mem_nhds hδ)
    have hsqrt_tendsto : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hev_X0 : ∀ᶠ n : ℕ in Filter.atTop, X₀ + 1 ≤ Real.sqrt n :=
      hsqrt_tendsto.eventually (Filter.eventually_ge_atTop (X₀ + 1))
    have hev_eps : ∀ᶠ n : ℕ in Filter.atTop, 1 / ε ≤ Real.sqrt n :=
      hsqrt_tendsto.eventually (Filter.eventually_ge_atTop (1 / ε))
    have hev_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
      Filter.eventually_ge_atTop 1
    have hev_all := ((hev_upper.and hev_X0).and (hev_eps.and hev_pos))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨hup, hX⟩, ⟨heps, hn1⟩⟩ := hN n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hg_eq : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n := by
      rw [rpow_three_halves_eq_mul_sqrt n]
      ring
    have hg_pos : 0 < (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n := by positivity
    simp only [Pi.div_apply, Real.dist_eq, abs_lt, hg_eq]
    constructor
    · -- Lower bound: -δ < f(n) / g(n) - 1
      have hx_ge : X₀ ≤ Real.sqrt n - 1 := by linarith
      obtain ⟨p, hp, hp_lo, hp_hi⟩ := hX₀ (Real.sqrt n - 1) hx_ge
      have hp_le_n : p ^ 2 + p + 1 ≤ n := by
        have hreal : ((p ^ 2 + p + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast
          have h1 : (p : ℝ) + 1 ≤ Real.sqrt n := by linarith
          have h2 : ((p : ℝ) + 1) ^ 2 ≤ (Real.sqrt n) ^ 2 := by nlinarith
          rw [Real.sq_sqrt (le_of_lt hn_pos)] at h2
          nlinarith [Nat.cast_nonneg (α := ℝ) p]
        exact_mod_cast hreal
      have hft_lo_nat := forcingThreshold_two_lower_of_prime_strong n p hp hp_le_n
      have hft_lo : (p : ℝ) ^ 3 / 2 ≤ (Erdos643.forcingThreshold n 2 : ℝ) := by
        have hnat : p ^ 3 ≤ 2 * (p * (p ^ 2 + p + 1) / 2 + 1) := by
          have : p ^ 3 ≤ p * (p ^ 2 + p + 1) := by nlinarith
          omega
        have hnat2 : p ^ 3 ≤ 2 * Erdos643.forcingThreshold n 2 := by omega
        have hcast : ((p ^ 3 : ℕ) : ℝ) ≤ ((2 * Erdos643.forcingThreshold n 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat2
        push_cast at hcast
        linarith
      have h1_le : 1 ≤ ε * Real.sqrt n := by
        have := (div_le_iff₀ hε_pos).mp heps
        linarith
      have hsqrt_sub : (1 - ε) * Real.sqrt n ≤ Real.sqrt n - 1 := by linarith
      have hp_ge : (1 - ε) ^ 2 * Real.sqrt n ≤ (p : ℝ) := by
        have h1me : 0 ≤ 1 - ε := by linarith
        nlinarith
      have hp_cube : (1 - ε) ^ 6 * ((n : ℝ) * Real.sqrt n) ≤ (p : ℝ) ^ 3 := by
        have hnn : 0 ≤ (1 - ε) ^ 2 * Real.sqrt n := by positivity
        have hpow : ((1 - ε) ^ 2 * Real.sqrt n) ^ 3 ≤ (p : ℝ) ^ 3 :=
          pow_le_pow_left₀ hnn hp_ge 3
        have hrhs_eq : ((1 - ε) ^ 2 * Real.sqrt n) ^ 3 =
            (1 - ε) ^ 6 * ((n : ℝ) * Real.sqrt n) := by
          rw [mul_pow, ← pow_mul]
          have hsq3 : (Real.sqrt n) ^ 3 = (n : ℝ) * Real.sqrt n := by
            calc (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
              _ = (n : ℝ) * Real.sqrt n := by rw [Real.sq_sqrt (le_of_lt hn_pos)]
          rw [hsq3]
        linarith
      have hratio_lo : (1 - ε) ^ 6 ≤
          (Erdos643.forcingThreshold n 2 : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n) := by
        rw [le_div_iff₀ hg_pos]
        linarith
      have hbern : 1 - 6 * ε ≤ (1 - ε) ^ 6 :=
        one_sub_six_mul_le_pow_six (le_of_lt hε_pos) (by linarith)
      linarith
    · -- Upper bound: f(n) / g(n) - 1 < δ
      have hft_up := forcingThreshold_two_upper n
      have hdiv : (Erdos643.forcingThreshold n 2 : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n) ≤
          1 + (1 / (2 * Real.sqrt n) + 4 / ((n : ℝ) * Real.sqrt n)) := by
        rw [div_le_iff₀ hg_pos]
        have heq_rhs : (1 + (1 / (2 * Real.sqrt n) + 4 / ((n : ℝ) * Real.sqrt n))) *
            ((1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n) =
            (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt n + (n : ℝ) / 4 + 2 := by
          field_simp
          ring
        rw [heq_rhs]
        exact hft_up
      linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    exact ne_of_gt hpos

/- ### Part 5: `t ≥ 3` lower bound (star construction) -/

theorem forcingThreshold_ge_three_lower (t : ℕ) (ht : 3 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    (n - 1).choose (t - 1) + 1 ≤ Erdos643.forcingThreshold n t := by
  let v0 : Fin n := ⟨0, hn⟩
  let S : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard t).filter fun e => v0 ∈ e
  have hS_unif : S.IsUniform t := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hS_free : ¬ S.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, _, _, _, _, hdisj, _⟩
    have hvA : v0 ∈ A := (Finset.mem_filter.mp hA).2
    have hvB : v0 ∈ B := (Finset.mem_filter.mp hB).2
    exact Finset.disjoint_left.mp hdisj hvA hvB
  have hS_card : S.card = (n - 1).choose (t - 1) := by
    have hbij : S.card = ((Finset.univ.erase v0).powersetCard (t - 1)).card := by
      refine Finset.card_bij (fun e _ => e.erase v0) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨hmem, hv⟩
        rcases Finset.mem_powersetCard.mp hmem with ⟨_, hcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase v0 (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem hv, hcard]
      · intro e1 he1 e2 he2 heq
        have hv1 : v0 ∈ e1 := (Finset.mem_filter.mp he1).2
        have hv2 : v0 ∈ e2 := (Finset.mem_filter.mp he2).2
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      · intro f hf
        rcases Finset.mem_powersetCard.mp hf with ⟨hsub, hcard⟩
        have hnotmem : v0 ∉ f := fun hv => (Finset.mem_erase.mp (hsub hv)).1 rfl
        refine ⟨insert v0 f, ?_, Finset.erase_insert hnotmem⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hnotmem, hcard]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v0),
      Finset.card_univ, Fintype.card_fin]
  have hge := card_add_one_le_forcingThreshold S hS_unif hS_free
  omega

end Erdos643Case12
end Mod_Case12

end Erdos643
