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
public import Erdos60.Ws45.Ws45Base
public import Erdos60.Ws45.Ws45Deficiency1
public import Erdos60.Ws45.Ws45Deficiency2

/-!
# Deficiency Analysis Part 3 for Erdős Problem 60 Disproof (WS45)

Proves `growing_deficiency_low_deg` and Section 5 lemmas.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Section4

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cfPos_le_Fpos {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (l : V) :
    cfPos G q l ≤ Fpos G q := by
  unfold cfPos Fpos
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _

lemma sum_bv_subset_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) (T : Finset V) :
    ∑ v ∈ T, bv G q l v ≤ (posPartners G q l ∩ lowSet G q).card + T.card.choose 2 := by
  let B := posPartners G q l ∩ lowSet G q
  have hswap : ∑ v ∈ T, bv G q l v =
      ∑ y ∈ B, (G.neighborFinset y ∩ T).card := by
    have h1 : ∀ v ∈ T, bv G q l v = ∑ y ∈ B, if G.Adj y v then 1 else 0 := fun v _ => by
      unfold bv
      rw [← Finset.card_filter]
      congr 1; ext y; simp [B, adj_comm]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext v; simp; tauto
  rw [hswap]
  have hle_each : ∀ y ∈ B,
      (G.neighborFinset y ∩ T).card ≤ 1 + ((G.neighborFinset y ∩ T).card).choose 2 := by
    intro y _
    rcases h_eq : (G.neighborFinset y ∩ T).card with _ | _ | k
    · simp
    · simp
    · rw [Nat.choose_two_right, show k + 1 + 1 = k + 2 from rfl]
      have h_sub : k + 2 - 1 = k + 1 := by omega
      rw [h_sub]
      have hdiv : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) :=
        Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (k + 1)).two_dvd)
      have h2_le : 2 * (k + 2) ≤ 2 + (k + 2) * (k + 1) := by nlinarith
      omega
  have hsum1 : ∑ y ∈ B, (G.neighborFinset y ∩ T).card ≤
      B.card + ∑ y ∈ B, ((G.neighborFinset y ∩ T).card).choose 2 := by
    calc ∑ y ∈ B, (G.neighborFinset y ∩ T).card
        ≤ ∑ y ∈ B, (1 + ((G.neighborFinset y ∩ T).card).choose 2) :=
          Finset.sum_le_sum hle_each
      _ = B.card + ∑ y ∈ B, ((G.neighborFinset y ∩ T).card).choose 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hpair : ∑ y ∈ B, ((G.neighborFinset y ∩ T).card).choose 2 ≤ T.card.choose 2 := by
    let G_inc := B.biUnion fun y =>
      ((T.filter fun v => G.Adj y v).powersetCard 2).map
        ⟨fun e => (y, e), fun _ _ h => (Prod.mk.inj h).2⟩
    have hsum_eq : ∑ y ∈ B, ((G.neighborFinset y ∩ T).card).choose 2 = G_inc.card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_map, Finset.card_powersetCard]
        congr 2
        ext v; simp [Finset.mem_inter, mem_neighborFinset]; tauto
      · intro y1 _ y2 _ hne
        refine Finset.disjoint_left.mpr fun ⟨j, e⟩ h1 h2 => ?_
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, he1⟩
        rcases h2 with ⟨_, _, he2⟩
        exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
    have hinj : Set.InjOn Prod.snd (G_inc : Set (V × Finset V)) := by
      rintro ⟨y1, e1⟩ h1 ⟨y2, e2⟩ h2 heq
      simp only at heq
      subst heq
      by_contra hne
      have hy_ne : y1 ≠ y2 := fun h => hne (by rw [h])
      rcases Finset.mem_biUnion.mp h1 with ⟨j1, _, hj1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨j2, _, hj2⟩
      simp only [Finset.mem_map, Finset.mem_powersetCard] at hj1 hj2
      rcases hj1 with ⟨e1', he1', hpe1⟩
      rcases hj2 with ⟨e2', he2', hpe2⟩
      have h_e1 : e1' = e1 := (Prod.mk.inj hpe1).2
      have h_e2 : e2' = e1 := (Prod.mk.inj hpe2).2
      have h_y1 : j1 = y1 := (Prod.mk.inj hpe1).1
      have h_y2 : j2 = y2 := (Prod.mk.inj hpe2).1
      rw [h_e1] at he1'
      rw [h_e2] at he2'
      rw [h_y1] at he1'
      rw [h_y2] at he2'
      obtain ⟨v1, v2, hv12, he1_eq⟩ := Finset.card_eq_two.mp he1'.2
      have hv1_1 : G.Adj y1 v1 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
      have hv2_1 : G.Adj y1 v2 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
      have hv1_2 : G.Adj y2 v1 := (Finset.mem_filter.mp (he2'.1 (by rw [he1_eq]; simp))).2
      have hv2_2 : G.Adj y2 v2 := (Finset.mem_filter.mp (he2'.1 (by rw [he1_eq]; simp))).2
      have hm1 : y1 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
        mem_inter.mpr ⟨mem_nf_of_adj hv1_1.symm, mem_nf_of_adj hv2_1.symm⟩
      have hm2 : y2 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
        mem_inter.mpr ⟨mem_nf_of_adj hv1_2.symm, mem_nf_of_adj hv2_2.symm⟩
      have h2card := Finset.one_lt_card.mpr ⟨y1, hm1, y2, hm2, hy_ne⟩
      exact absurd (hfree v1 v2 hv12) (by omega)
    have himg : G_inc.image Prod.snd ⊆ T.powersetCard 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨y, e'⟩, hy, rfl⟩
      rcases Finset.mem_biUnion.mp hy with ⟨j, _, hj⟩
      simp only [Finset.mem_map, Finset.mem_powersetCard] at hj
      rcases hj with ⟨e1, he1, hpe⟩
      rw [← (Prod.mk.inj hpe).2]
      exact Finset.mem_powersetCard.mpr ⟨he1.1.trans (Finset.filter_subset _ _), he1.2⟩
    calc ∑ y ∈ B, ((G.neighborFinset y ∩ T).card).choose 2
        = G_inc.card := hsum_eq
      _ = (G_inc.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.powersetCard 2).card := Finset.card_le_card himg
      _ = T.card.choose 2 := Finset.card_powersetCard 2 T
  dsimp only [B] at *
  omega

lemma sum_bv_closedN_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) :
    ∑ v ∈ insert l (G.neighborFinset l), bv G q l v ≤
      2 * (posPartners G q l ∩ lowSet G q).card := by
  let B := posPartners G q l ∩ lowSet G q
  let Nl := insert l (G.neighborFinset l)
  have hswap : ∑ v ∈ Nl, bv G q l v = ∑ y ∈ B, (G.neighborFinset y ∩ Nl).card := by
    have h1 : ∀ v ∈ Nl, bv G q l v = ∑ y ∈ B, if G.Adj y v then 1 else 0 := fun v _ => by
      unfold bv
      rw [← Finset.card_filter]
      congr 1; ext y; simp [B, adj_comm]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext v; simp; tauto
  rw [hswap]
  calc ∑ y ∈ B, (G.neighborFinset y ∩ Nl).card
      ≤ ∑ _y ∈ B, 2 := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyl : y ≠ l := fun h => by
          subst h
          exact not_mem_posPartners_self q y (Finset.mem_inter.mp hy).1
        have hpart : G.neighborFinset y ∩ Nl ⊆ insert l (G.neighborFinset y ∩ G.neighborFinset l)
          := by
          intro v hv
          rw [mem_inter] at hv
          rcases Finset.mem_insert.mp hv.2 with rfl | hv2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (mem_inter.mpr ⟨hv.1, hv2⟩)
        have h1 : (G.neighborFinset y ∩ G.neighborFinset l).card ≤ 1 := hfree y l hyl
        have h2 := Finset.card_le_card hpart
        have h3 := Finset.card_insert_le l (G.neighborFinset y ∩ G.neighborFinset l)
        omega
    _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma Dv_ge_F1_of_not_closedN {G : SimpleGraph V} [DecidableRel G.Adj]
    (q : ℕ) {l v : V} (hv : v ∉ insert l (G.neighborFinset l)) :
    (deficiency G q l).toNat - 1 ≤ Dv G q l v := by
  have hne : v ≠ l := fun h => by subst h; exact hv (Finset.mem_insert_self _ _)
  have hnadj : ¬ G.Adj l v := fun h => hv (Finset.mem_insert_of_mem (mem_nf_of_adj h))
  unfold Dv
  rw [ite_eq_right hv]
  omega

private lemma hm_le_2kq_aux (m k' q' C_high : ℕ)
    (h1 : (m : ℚ) ≤ (k' : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ))
    (hCq : (C_high : ℚ) + 1 ≤ (q' : ℚ))
    (hk10 : (10 : ℚ) ≤ (k' : ℚ)) (hq100 : (100 : ℚ) ≤ (q' : ℚ)) :
    (m : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ) := by
  have hq_pos : (0 : ℚ) < (q' : ℚ) := by linarith only [hq100]
  have hk_pos : (0 : ℚ) < (k' : ℚ) := by linarith only [hk10]
  have hkq_10 : 10 * (q' : ℚ) ≤ (k' : ℚ) * (q' : ℚ) := by nlinarith only [hk10, hq_pos]
  have hk_2 : 2 * (k' : ℚ) ≤ (k' : ℚ) * (q' : ℚ) := by nlinarith only [hk_pos, hq100]
  linarith only [h1, hCq, hkq_10, hk_2]

private lemma hk_q_over_t2_aux (k' q' t : ℕ) (eps : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hq_pos : (0 : ℚ) < (q' : ℚ)) (hk_pos : (0 : ℚ) < (k' : ℚ)) (ht_pos : 0 < t)
    (hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (eps / 10000) ^ 4)
    (ht_ge_kq : (k' : ℚ) * (q' : ℚ) ^ 3 / 8 ≤ (t : ℚ) ^ 4) :
    (k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2 ≤ eps / 1000 := by
  have ht_q_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht_pos
  have ht4_pos : (0 : ℚ) < (t : ℚ) ^ 4 := pow_pos ht_q_pos 4
  have hpow : ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) ^ 2 ≤ (eps / 1000) ^ 2 := by
    have h1 : 8 * ((k' : ℚ) / (q' : ℚ)) ≤ (eps / 1000) ^ 2 := by
      have h01 : eps / 10000 ≤ 1 := by linarith only [heps_lt]
      have h0 : 0 ≤ eps / 10000 := by linarith only [heps_pos]
      have hsq1 : (eps / 10000) ^ 2 ≤ 1 := by nlinarith only [h01, h0]
      have h4 : (eps / 10000) ^ 4 ≤ (eps / 10000) ^ 2 := by
        calc (eps / 10000) ^ 4
            = (eps / 10000) ^ 2 * (eps / 10000) ^ 2 := by ring
          _ ≤ 1 * (eps / 10000) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
          _ = (eps / 10000) ^ 2 := one_mul _
      have h8 : 8 * ((k' : ℚ) / (q' : ℚ)) ≤ 8 * (eps / 10000) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_trans hk_q_small h4) (by norm_num)
      have h8_le : 8 * (eps / 10000) ^ 2 ≤ (eps / 1000) ^ 2 := by
        have hsq : 0 ≤ eps ^ 2 := sq_nonneg eps
        linarith only [hsq]
      exact le_trans h8 h8_le
    have hnum_nn : 0 ≤ (k' : ℚ) ^ 2 * (q' : ℚ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hden_pos : 0 < (k' : ℚ) * (q' : ℚ) ^ 3 / 8 :=
      div_pos (mul_pos hk_pos (pow_pos hq_pos 3)) (by norm_num)
    calc ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) ^ 2
        = (k' : ℚ) ^ 2 * (q' : ℚ) ^ 2 / (t : ℚ) ^ 4 := by ring
      _ ≤ (k' : ℚ) ^ 2 * (q' : ℚ) ^ 2 / ((k' : ℚ) * (q' : ℚ) ^ 3 / 8) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos ht_ge_kq
      _ = 8 * ((k' : ℚ) / (q' : ℚ)) := by
          have hq_ne : (q' : ℚ) ≠ 0 := hq_pos.ne'
          rw [div_div_eq_mul_div, mul_comm _ 8, mul_div_assoc]
          congr 1
          rw [div_eq_div_iff (mul_ne_zero hk_pos.ne' (pow_ne_zero 3 hq_ne)) hq_ne]
          ring
      _ ≤ (eps / 1000) ^ 2 := h1
  by_contra hgt; push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt (div_nonneg heps_pos.le (by norm_num)) (by norm_num : 2 ≠ 0)
  exact not_le_of_gt hlt hpow

private lemma ht_over_q_aux (k' q' t C_high : ℕ) (eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hq_pos : 0 < (q' : ℚ)) (ht_pos : 0 < t)
    (ht_hi : (t - 1) ^ 4 ≤ k' * q' ^ 3)
    (hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (eps / 10000) ^ 4)
    (hq_big : (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 < (q' : ℚ)) :
    (t : ℚ) / (q' : ℚ) ≤ eps / 5000 := by
  have htm1_q : ((t : ℚ) - 1) ^ 4 ≤ (eps / 10000 * (q' : ℚ)) ^ 4 := by
    have h1 : ((t - 1 : ℕ) : ℚ) ^ 4 ≤ (k' : ℚ) * (q' : ℚ) ^ 3 := by exact_mod_cast ht_hi
    have h2 : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
      rw [Nat.cast_sub ht_pos, Nat.cast_one]
    rw [h2] at h1
    have h3 : (k' : ℚ) ≤ (eps / 10000) ^ 4 * (q' : ℚ) := by
      rw [div_le_iff₀ hq_pos] at hk_q_small
      exact hk_q_small
    have hq3_nn : (0 : ℚ) ≤ (q' : ℚ) ^ 3 := pow_nonneg hq_pos.le 3
    calc ((t : ℚ) - 1) ^ 4 ≤ (k' : ℚ) * (q' : ℚ) ^ 3 := h1
      _ ≤ ((eps / 10000) ^ 4 * (q' : ℚ)) * (q' : ℚ) ^ 3 :=
          mul_le_mul_of_nonneg_right h3 hq3_nn
      _ = (eps / 10000 * (q' : ℚ)) ^ 4 := by ring
  have htm1_le : (t : ℚ) - 1 ≤ eps / 10000 * (q' : ℚ) := by
    by_contra hgt; push Not at hgt
    have hrhs_nn : 0 ≤ eps / 10000 * (q' : ℚ) :=
      mul_nonneg (div_nonneg heps_pos.le (by norm_num)) hq_pos.le
    have hlt := pow_lt_pow_left₀ hgt hrhs_nn (by norm_num : 4 ≠ 0)
    linarith only [hlt, htm1_q]
  have h1_le : (1 : ℚ) ≤ eps / 10000 * (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg C_high
    have hX : 10000 / eps ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
      gcongr; linarith only [hC_nn]
    have hX1 : 10000 / eps ≤ (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 := by
      have h10000 : (1 : ℚ) ≤ 10000 / eps := by
        rw [le_div_iff₀ heps_pos]; linarith only [heps_lt]
      have h1_X : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := le_trans h10000 hX
      nlinarith only [hX, h1_X]
    have h10000_q : 10000 / eps ≤ (q' : ℚ) := le_trans hX1 hq_big.le
    rw [div_le_iff₀ heps_pos] at h10000_q
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    linarith only [h10000_q]
  rw [div_le_iff₀ hq_pos]
  linarith only [htm1_le, h1_le]

private lemma hm_over_t2_aux (m k' q' t : ℕ) (eps : ℚ)
    (hm_le : (m : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ))
    (hk_q_over_t2 : (k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2 ≤ eps / 1000) :
    (m : ℚ) / (t : ℚ) ^ 2 ≤ eps / 500 := by
  have ht2_pos : (0 : ℚ) ≤ (t : ℚ) ^ 2 := sq_nonneg (t : ℚ)
  have hdiv : (m : ℚ) / (t : ℚ) ^ 2 ≤ (2 * (k' : ℚ) * (q' : ℚ)) / (t : ℚ) ^ 2 :=
    div_le_div_of_nonneg_right hm_le ht2_pos
  have heq : (2 * (k' : ℚ) * (q' : ℚ)) / (t : ℚ) ^ 2 =
      2 * ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) := by ring
  have hmul : 2 * ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) ≤ 2 * (eps / 1000) :=
    mul_le_mul_of_nonneg_left hk_q_over_t2 (by norm_num)
  linarith only [hdiv, heq, hmul]

private lemma hI_large_bd_aux (m k' q' t : ℕ) (eps : ℚ) (sum_mv : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hm_le : (m : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ))
    (hm_over_t2 : (m : ℚ) / (t : ℚ) ^ 2 ≤ eps / 500)
    (ht_pos : 0 < t)
    (hlarge_bd : sum_mv ≤ (m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2))
    (hm_lt_t2 : (m : ℚ) < (t : ℚ) ^ 2) :
    sum_mv ≤ (m : ℚ) + eps / 100 * (k' : ℚ) * (q' : ℚ) := by
  have ht2_pos : (0 : ℚ) < (t : ℚ) ^ 2 := pow_pos (by exact_mod_cast ht_pos) 2
  have h1 : (m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2) ≤
      (m : ℚ) + 2 * (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2) := by
    have hden_pos : 0 < 1 - (m : ℚ) / (t : ℚ) ^ 2 := by
      have : (m : ℚ) / (t : ℚ) ^ 2 < 1 := (div_lt_one ht2_pos).mpr hm_lt_t2
      linarith only [this]
    rw [div_le_iff₀ hden_pos]
    have hm0 : 0 ≤ (m : ℚ) := Nat.cast_nonneg _
    have h2x : (m : ℚ) / (t : ℚ) ^ 2 ≤ 1 / 2 := by linarith only [hm_over_t2, heps_lt]
    have hprod : 0 ≤ (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2) * (1 - 2 * ((m : ℚ) / (t : ℚ) ^ 2)) :=
      mul_nonneg (mul_nonneg hm0 (div_nonneg hm0 ht2_pos.le)) (by linarith only [h2x])
    have heq : ((m : ℚ) + 2 * (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2)) * (1 - (m : ℚ) / (t : ℚ) ^ 2) =
        (m : ℚ) + (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2) * (1 - 2 * ((m : ℚ) / (t : ℚ) ^ 2)) := by
      ring
    linarith only [hprod, heq]
  have h2 : 2 * (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2) ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) := by
    have hm_t2_nn : 0 ≤ (m : ℚ) / (t : ℚ) ^ 2 := div_nonneg (Nat.cast_nonneg _) ht2_pos.le
    have hkq_nn : 0 ≤ (k' : ℚ) * (q' : ℚ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc 2 * (m : ℚ) * ((m : ℚ) / (t : ℚ) ^ 2)
        ≤ 2 * (2 * (k' : ℚ) * (q' : ℚ)) * (eps / 500) := by
          gcongr
      _ ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) := by
          nlinarith only [hkq_nn, heps_pos]
  linarith only [hlarge_bd, h1, h2]

private lemma hm_lt_t2_aux (m t : ℕ) (eps : ℚ) (heps_lt : eps < 1) (ht_pos : 0 < t)
    (hm_over_t2 : (m : ℚ) / (t : ℚ) ^ 2 ≤ eps / 500) : (m : ℚ) < (t : ℚ) ^ 2 := by
  have h1 : (m : ℚ) / (t : ℚ) ^ 2 < 1 := by linarith only [hm_over_t2, heps_lt]
  have ht2_pos : 0 < (t : ℚ) ^ 2 := pow_pos (by exact_mod_cast ht_pos) 2
  rwa [div_lt_one ht2_pos] at h1

private lemma hr_bd_aux (m k' q' t r_card : ℕ) (eps sum_mv : ℚ)
    (hk_pos : 0 < (k' : ℚ)) (hq_pos : 0 < (q' : ℚ)) (ht_pos : 0 < t)
    (hm_le_2kq : (m : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ))
    (hk_q_over_t2 : (k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2 ≤ eps / 1000)
    (heps_lt : eps < 1) (heps_pos : 0 < eps)
    (hsum_ge : (r_card : ℚ) * (t : ℚ) ≤ sum_mv)
    (hI_large_bd : sum_mv ≤ (m : ℚ) + eps / 100 * (k' : ℚ) * (q' : ℚ)) :
    (r_card : ℚ) ^ 2 ≤ eps / 50 * (k' : ℚ) * (q' : ℚ) := by
  have hkq_nn : 0 ≤ (k' : ℚ) * (q' : ℚ) := mul_nonneg hk_pos.le hq_pos.le
  have hm_eps : (m : ℚ) + eps / 100 * (k' : ℚ) * (q' : ℚ) ≤ 3 * (k' : ℚ) * (q' : ℚ) := by
    nlinarith only [hm_le_2kq, heps_lt, hkq_nn]
  have hrt : (r_card : ℚ) * (t : ℚ) ≤ 3 * (k' : ℚ) * (q' : ℚ) :=
    le_trans hsum_ge (le_trans hI_large_bd hm_eps)
  have ht_pos_q : 0 < (t : ℚ) := by exact_mod_cast ht_pos
  have hr_le : (r_card : ℚ) ≤ 3 * (k' : ℚ) * (q' : ℚ) / (t : ℚ) :=
    (le_div_iff₀ ht_pos_q).mpr hrt
  have hr2 : (r_card : ℚ) ^ 2 ≤
      9 * (k' : ℚ) * (q' : ℚ) * ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) := by
    have h1 : (r_card : ℚ) ^ 2 ≤ (3 * (k' : ℚ) * (q' : ℚ) / (t : ℚ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
    have h2 : (3 * (k' : ℚ) * (q' : ℚ) / (t : ℚ)) ^ 2 =
        9 * (k' : ℚ) * (q' : ℚ) * ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) := by ring
    linarith only [h1, h2]
  calc (r_card : ℚ) ^ 2
      ≤ 9 * (k' : ℚ) * (q' : ℚ) * ((k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2) := hr2
    _ ≤ 9 * (k' : ℚ) * (q' : ℚ) * (eps / 1000) :=
        mul_le_mul_of_nonneg_left hk_q_over_t2 (by positivity : (0 : ℚ) ≤ 9 * (k' : ℚ) * (q' : ℚ))
    _ ≤ eps / 50 * (k' : ℚ) * (q' : ℚ) := by
        nlinarith only [hkq_nn, heps_pos]

private lemma hb_large_aux (b k' q' r_card : ℕ) (eps sum_bv : ℚ)
    (h1 : sum_bv ≤ (b : ℚ) + ((r_card.choose 2 : ℕ) : ℚ))
    (hr_bd : (r_card : ℚ) ^ 2 ≤ eps / 50 * (k' : ℚ) * (q' : ℚ)) :
    sum_bv ≤ (b : ℚ) + eps / 100 * (k' : ℚ) * (q' : ℚ) := by
  rw [choose_two_cast r_card] at h1
  have h2 : (r_card : ℚ) * ((r_card : ℚ) - 1) / 2 ≤ (r_card : ℚ) ^ 2 / 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℚ) r_card]
  linarith only [h1, h2, hr_bd]

private lemma hbv_small_ge_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (q' F1 k' b C_high t : ℕ) (eps : ℚ) (l' : V)
    (T_small T_large : Finset V)
    (hpart_V : Finset.univ = T_small ∪ T_large)
    (hdisj_V : Disjoint T_small T_large)
    (hbv_all : ((q' : ℚ) + 1 - ((highSet G' q').card : ℚ)) * (b : ℚ) - (Fpos G' q' : ℚ) ≤
        ∑ v ∈ Finset.univ \ highSet G' q', (bv G' q' l' v : ℚ))
    (hbv_Nl : ∑ v ∈ insert l' (G'.neighborFinset l'), (bv G' q' l' v : ℚ) ≤ 2 * (b : ℚ))
    (hFpos_le : Fpos G' q' ≤ 2 * q' + C_high) (hhigh_card : (highSet G' q').card ≤ C_high)
    (hb_large : ∑ v ∈ T_large, (bv G' q' l' v : ℚ) ≤ (b : ℚ) + eps / 100 * (k' : ℚ) * (q' : ℚ))
    (hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hF1_ge1 : 1 ≤ F1) (hF1_le_k : F1 ≤ k')
    (hq_big : (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 < (q' : ℚ))
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hDv_ge : ∀ v ∉ insert l' (G'.neighborFinset l'), F1 ≤ Dv G' q' l' v)
    (hT_small : ∀ v ∈ T_small, mv G' q' l' v < t)
    (hT_large : ∀ v ∈ T_large, t ≤ mv G' q' l' v) :
    ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) +
        5 * (C_high : ℚ) * (q' : ℚ)) ≤
      ∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) := by
  have _ := hT_small
  have _ := hT_large
  have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos_le
  have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh_card
  let Nl := insert l' (G'.neighborFinset l')
  have hbv_sub : ∑ v ∈ (T_small \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ) ≥
      (q' : ℚ) * (b : ℚ) - eps / 100 * (k' : ℚ) * (q' : ℚ) -
        (9 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) := by
    have hpart : Finset.univ \ highSet G' q' =
        (T_small \ highSet G' q') ∪ (T_large \ highSet G' q') := by
      rw [hpart_V, Finset.union_sdiff_distrib]
    have hdisj : Disjoint (T_small \ highSet G' q') (T_large \ highSet G' q') :=
      hdisj_V.mono Finset.sdiff_subset Finset.sdiff_subset
    have hsum_split : ∑ v ∈ Finset.univ \ highSet G' q', (bv G' q' l' v : ℚ) =
        (∑ v ∈ T_small \ highSet G' q', (bv G' q' l' v : ℚ)) +
        (∑ v ∈ T_large \ highSet G' q', (bv G' q' l' v : ℚ)) := by
      rw [hpart, Finset.sum_union hdisj]
    have hlarge_sub : ∑ v ∈ T_large \ highSet G' q', (bv G' q' l' v : ℚ) ≤
        ∑ v ∈ T_large, (bv G' q' l' v : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
    have hNl_sub : ∑ v ∈ (T_small \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ) ≤
        ∑ v ∈ Nl, (bv G' q' l' v : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.cast_nonneg _
    have hpart2 : T_small \ highSet G' q' =
        ((T_small \ highSet G' q') \ Nl) ∪ ((T_small \ highSet G' q') ∩ Nl) := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj2 : Disjoint ((T_small \ highSet G' q') \ Nl)
        ((T_small \ highSet G' q') ∩ Nl) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
      exact h1.2 h2.2
    have hsum_split2 : ∑ v ∈ T_small \ highSet G' q', (bv G' q' l' v : ℚ) =
        (∑ v ∈ (T_small \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ)) +
        (∑ v ∈ (T_small \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ)) := by
      conv_lhs => rw [hpart2]
      exact Finset.sum_union hdisj2
    have hbv_all_q : (q' : ℚ) * (b : ℚ) ≤
        (∑ v ∈ Finset.univ \ highSet G' q', (bv G' q' l' v : ℚ)) +
        ((highSet G' q').card : ℚ) * (b : ℚ) + (Fpos G' q' : ℚ) := by
      linarith only [hbv_all]
    have hq1 : (1 : ℚ) ≤ (q' : ℚ) := by
      have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
      have h100 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
        rw [le_div_iff₀ heps_pos]; linarith only [heps_lt, hC_nn]
      nlinarith only [hq_big, h100]
    have hhigh_b : ((highSet G' q').card : ℚ) * (b : ℚ) ≤ (C_high : ℚ) * (b : ℚ) :=
      mul_le_mul_of_nonneg_right hhigh_q (Nat.cast_nonneg _)
    have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
      have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
      have hX : (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
        have h1 : (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
        exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
      have hX1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
        have h1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
        exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
      have hsq : 10000 * ((C_high : ℚ) + 100) / eps ≤
          (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 := by nlinarith only [hX1]
      linarith only [hX, hsq, hq_big]
    have hC_q_eps : (C_high : ℚ) ≤ (q' : ℚ) / 10 := by
      have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
      have hX : 10 * (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
        have h1 : 10 * (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
        exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
      have hX1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
        have h1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
        exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
      have hsq : 10000 * ((C_high : ℚ) + 100) / eps ≤
          (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 := by nlinarith only [hX1]
      linarith only [hX, hsq, hq_big]
    have hC_sq : (C_high : ℚ) ^ 2 ≤ (C_high : ℚ) * (q' : ℚ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hC_q (Nat.cast_nonneg _)
    have hCb_bd : (C_high : ℚ) * (b : ℚ) ≤ 2 * (C_high : ℚ) * (q' : ℚ) + (C_high : ℚ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hb_le_2qC (Nat.cast_nonneg (α := ℚ) C_high)
      linarith only [h1]
    have h4C_q : 4 * (C_high : ℚ) ≤ (q' : ℚ) := by linarith only [hC_q_eps]
    have hC_qq : (C_high : ℚ) ≤ (C_high : ℚ) * (q' : ℚ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hq1
    linarith only [hbv_all_q, hsum_split, hlarge_sub, hb_large, hsum_split2, hNl_sub, hbv_Nl,
      hb_le_2qC, hFpos_q, hCb_bd, hhigh_b, hC_sq, h4C_q, hC_qq, Nat.cast_nonneg (α := ℚ) C_high]
  have hpart2 : T_small \ highSet G' q' =
      ((T_small \ highSet G' q') \ Nl) ∪ ((T_small \ highSet G' q') ∩ Nl) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisj2 : Disjoint ((T_small \ highSet G' q') \ Nl)
      ((T_small \ highSet G' q') ∩ Nl) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
    exact h1.2 h2.2
  rw [hpart2, Finset.sum_union hdisj2]
  have h_out : ∑ v ∈ (T_small \ highSet G' q') \ Nl,
        ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) ≥
      ((F1 : ℚ) - 1) * ∑ v ∈ (T_small \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv_not : v ∉ Nl := (Finset.mem_sdiff.mp hv).2
    have hDv := hDv_ge v hv_not
    have hDv_q : (F1 : ℚ) - 1 ≤ (Dv G' q' l' v : ℚ) - 1 := by
      have : (F1 : ℚ) ≤ (Dv G' q' l' v : ℚ) := by exact_mod_cast hDv
      linarith only [this]
    exact mul_le_mul_of_nonneg_right hDv_q (Nat.cast_nonneg _)
  have h_in : ∑ v ∈ (T_small \ highSet G' q') ∩ Nl,
        ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) ≥ - (2 * (b : ℚ)) := by
    have h1 : ∑ v ∈ (T_small \ highSet G' q') ∩ Nl, (-(bv G' q' l' v : ℚ)) ≤
        ∑ v ∈ (T_small \ highSet G' q') ∩ Nl,
          ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hDv0 : (0 : ℚ) ≤ (Dv G' q' l' v : ℚ) := Nat.cast_nonneg _
      have hbv0 : (0 : ℚ) ≤ (bv G' q' l' v : ℚ) := Nat.cast_nonneg _
      nlinarith only [hDv0, hbv0]
    have h2 : ∑ v ∈ (T_small \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ) ≤
        ∑ v ∈ Nl, (bv G' q' l' v : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => Nat.cast_nonneg _
    linarith only [h1, h2, hbv_Nl, Finset.sum_neg_distrib (s := (T_small \ highSet G' q') ∩ Nl)
      (f := fun v => (bv G' q' l' v : ℚ))]
  have hF1_ge1_q : (0 : ℚ) ≤ (F1 : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (F1 : ℚ) := by exact_mod_cast hF1_ge1
    linarith only [this]
  have hmul := mul_le_mul_of_nonneg_left hbv_sub hF1_ge1_q
  have hF1_le_k : (F1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast hF1_le_k
  have hCb_q : (b : ℚ) ≤ 3 * (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hX : (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
      have h1 : (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
    have hX1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
      have h1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans h1 (le_div_self (by linarith only [hC_nn]) heps_pos heps_lt.le)
    have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
      have hsq : 10000 * ((C_high : ℚ) + 100) / eps ≤
          (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 := by
        nlinarith only [hX1]
      linarith only [hX, hsq, hq_big]
    linarith only [hb_le_2qC, hC_q]
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hq_nn : (0 : ℚ) ≤ (q' : ℚ) := by
    have h1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
      have h := le_div_self (by linarith only [hC_nn] : 0 ≤ 10000 * ((C_high : ℚ) + 100))
        heps_pos heps_lt.le
      linarith only [h, hC_nn]
    nlinarith only [h1, hq_big]
  have h_lin : ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) + 5 * (C_high : ℚ) * (q' : ℚ)) ≤
      ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ) - eps / 100 * (k' : ℚ) * (q' : ℚ) -
        (9 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ))) - 2 * (b : ℚ) := by
    have h_ep : 0 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) := by positivity
    have h_cq : 0 ≤ (C_high : ℚ) * (q' : ℚ) := by positivity
    have h_fq : 0 ≤ (F1 : ℚ) * (q' : ℚ) := by positivity
    have h_fcq : 0 ≤ (F1 : ℚ) * (C_high : ℚ) * (q' : ℚ) := by positivity
    linarith only [hCb_q, h_ep, h_cq, h_fq, h_fcq, hq_nn]
  linarith only [h_out, h_in, hmul, h_lin]

private lemma case1_hnh_small_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {q' k' b t : ℕ}
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_toNat : (deficiency G' q' l').toNat = k')
    (hb_eq : b = (posPartners G' q' l' ∩ lowSet G' q').card)
    (T_small : Finset V) (hT_small : ∀ v ∈ T_small, mv G' q' l' v < t) :
    ∑ v ∈ T_small \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      (∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ)) -
      (∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ)) +
      ((b.choose 2 : ℕ) : ℚ) +
      ((k' : ℚ) + 1) * (∑ v : V, RL G' q' l' v) +
      (∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2) / 2 +
      (t : ℚ) * (∑ v : V, RN G' q' l' v) := by
  have heach : ∀ v ∈ T_small \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((Dv G' q' l' v).choose 2 : ℚ) - ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) +
      ((bv G' q' l' v).choose 2 : ℚ) + ((k' : ℚ) + 1) * RL G' q' l' v +
      (RL G' q' l' v) ^ 2 / 2 + (t : ℚ) * RN G' q' l' v := by
    intro v hv
    rw [mem_sdiff] at hv
    have hbd := mv_choose_two_le hfree hmax hl' hv.2
    rw [hk_toNat] at hbd
    have hRL0 : 0 ≤ RL G' q' l' v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRN0 : 0 ≤ RN G' q' l' v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRL_sq : RL G' q' l' v * (RL G' q' l' v - 1) / 2 ≤ (RL G' q' l' v) ^ 2 / 2 := by
      nlinarith only [hRL0]
    have hEv_bd : Ev G' q' l' v ≤ (t : ℚ) * RN G' q' l' v := by
      unfold Ev
      split_ifs with hle
      · exact mul_nonneg (Nat.cast_nonneg _) hRN0
      · have hvt : (mv G' q' l' v : ℚ) ≤ (t : ℚ) := by exact_mod_cast (hT_small v hv.1).le
        have h1 : ((mv G' q' l' v : ℚ) + ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) +
            RL G' q' l' v) / 2 ≤ (t : ℚ) := by
          have hlt : ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) + RL G' q' l' v <
              (mv G' q' l' v : ℚ) := lt_of_not_ge hle
          linarith only [hvt, hlt]
        have h2 := mul_le_mul_of_nonneg_right h1 hRN0
        linarith only [h2,
          show ((mv G' q' l' v : ℚ) + ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) +
              RL G' q' l' v) * RN G' q' l' v / 2 =
            (((mv G' q' l' v : ℚ) + ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) +
              RL G' q' l' v) / 2) * RN G' q' l' v by ring]
    linarith only [hbd, hRL_sq, hEv_bd]
  calc ∑ v ∈ T_small \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)
      ≤ ∑ v ∈ T_small \ highSet G' q',
          (((Dv G' q' l' v).choose 2 : ℚ) -
            ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) +
          ((bv G' q' l' v).choose 2 : ℚ) + ((k' : ℚ) + 1) * RL G' q' l' v +
          (RL G' q' l' v) ^ 2 / 2 + (t : ℚ) * RN G' q' l' v) := Finset.sum_le_sum heach
    _ = (∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v).choose 2 : ℚ)) -
        (∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ)) +
        (∑ v ∈ T_small \ highSet G' q', ((bv G' q' l' v).choose 2 : ℚ)) +
        ((k' : ℚ) + 1) * (∑ v ∈ T_small \ highSet G' q', RL G' q' l' v) +
        (∑ v ∈ T_small \ highSet G' q', (RL G' q' l' v) ^ 2) / 2 +
        (t : ℚ) * (∑ v ∈ T_small \ highSet G' q', RN G' q' l' v) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_div]
    _ ≤ _ := by
        have h1 : ∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v).choose 2 : ℚ) ≤
            ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        have h2 : ∑ v ∈ T_small \ highSet G' q', ((bv G' q' l' v).choose 2 : ℚ) ≤
            ((b.choose 2 : ℕ) : ℚ) := by
          have hsub : T_small \ highSet G' q' ⊆ Finset.univ := Finset.subset_univ _
          have hle1 : ∑ v ∈ T_small \ highSet G' q', (bv G' q' l' v).choose 2 ≤
              ∑ v : V, (bv G' q' l' v).choose 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
          rw [hb_eq]
          exact_mod_cast le_trans hle1 (sum_bv_choose_two_le hfree q' l')
        have h3 : ∑ v ∈ T_small \ highSet G' q', RL G' q' l' v ≤
            ∑ v : V, RL G' q' l' v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
        have h4 : ∑ v ∈ T_small \ highSet G' q', (RL G' q' l' v) ^ 2 ≤
            ∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun v hv => by rw [mem_sdiff] at hv ⊢; exact ⟨Finset.mem_univ v, hv.2⟩)
            (fun _ _ _ => sq_nonneg _)
        have h5 : ∑ v ∈ T_small \ highSet G' q', RN G' q' l' v ≤
            ∑ v : V, RN G' q' l' v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
        have hk0 : 0 ≤ (k' : ℚ) + 1 := by positivity
        have ht0 : 0 ≤ (t : ℚ) := Nat.cast_nonneg _
        linarith only [h1, h2, h4, mul_le_mul_of_nonneg_left h3 hk0,
          mul_le_mul_of_nonneg_left h5 ht0]

private lemma case1_hDv_q_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {q' k' F1 C_high δ : ℕ}
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    (hcard : Fintype.card V = q' ^ 2 + q' + 2)
    (hhigh : (highSet G' q').card ≤ C_high) (hFpos : Fpos G' q' ≤ 2 * q' + C_high)
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_def : deficiency G' q' l' = (k' : ℤ))
    (hF1_eq : k' - 1 = F1) (hk_ge2 : 2 ≤ k')
    (hδ_eq : (G'.neighborFinset l' ∩ lowSet G' q').card = δ)
    (eps α : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hq_pos : 0 < (q' : ℚ)) (hq1 : 1 ≤ q')
    (hq_big : (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 < (q' : ℚ))
    (hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (eps / 10000) ^ 4)
    (hδ_le : (δ : ℚ) ≤ eps / 1000 * (q' : ℚ))
    (hα_def : α = 2 * (triCount G' l' : ℚ) / (q' : ℚ))
    (_hα_nn : 0 ≤ α) (hα_le : α ≤ 1) :
    ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hDv_sum := sum_Dv_choose_two_le q' hmax hcard hl'
  have hk_toNat : (deficiency G' q' l').toNat = k' := by
    rw [hk_def]; exact Int.toNat_natCast k'
  rw [hk_toNat, hF1_eq, hδ_eq] at hDv_sum
  have h1_q : ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) ≤
      (((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1.choose 2 : ℕ) : ℚ)) +
      (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) +
        2 * (triCount G' l' : ℚ) * ((q' : ℚ) + 2)) +
      (k' : ℚ) * ((δ : ℚ) * (q' : ℚ)) := by exact_mod_cast hDv_sum
  rw [choose_two_cast F1] at h1_q
  have hPl_hi : ((posPartners G' q' l').card : ℚ) ≤
      (F1 : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ) := by
    have hPl := (posPartners_low_card_bounds hfree q' hmax hcard hl').2
    have hF1_eq' : deficiency G' q' l' - 1 = (F1 : ℤ) := by omega
    have hcf_le : cf G' q' l' ≤ (2 * q' + C_high : ℤ) :=
      le_trans (cf_le_cfPos G' q' l')
        (by exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos)
    have h2tri : 2 * triCount G' l' ≤ q' := by
      rw [← two_mul_triCount_eq]
      have h1 : ∑ w ∈ G'.neighborFinset l', codeg G' l' w ≤ G'.degree l' := by
        calc ∑ w ∈ G'.neighborFinset l', codeg G' l' w
            ≤ ∑ _w ∈ G'.neighborFinset l', 1 := Finset.sum_le_sum fun w hw =>
              hfree l' w (G'.ne_of_adj (adj_of_mem_nf hw))
          _ = G'.degree l' := by simp [card_neighborFinset_eq_degree]
      have hdeg_q : G'.degree l' ≤ q' := by
        have h2' : (0 : ℤ) < (q' : ℤ) + 1 - (G'.degree l' : ℤ) := mem_lowSet.mp hl'
        omega
      exact le_trans h1 hdeg_q
    rw [hF1_eq', hk_def] at hPl
    have hPl' : (posPartners G' q' l').card ≤
        F1 * q' + k' + (2 * q' + C_high) + 2 * triCount G' l' + C_high := by
      have h1 : (posPartners G' q' l').card ≤
          F1 * q' + k' + cf G' q' l' + 2 * triCount G' l' + (highSet G' q').card := by
        omega
      linarith only [h1, hcf_le, hhigh]
    exact_mod_cast (by omega :
      (posPartners G' q' l').card ≤ F1 * q' + k' + 3 * q' + 2 * C_high)
  have hq_ne : (q' : ℚ) ≠ 0 := hq_pos.ne'
  have h2tri_eq : 2 * (triCount G' l' : ℚ) = α * (q' : ℚ) := by rw [hα_def]; field_simp
  have hk_q_eps : (k' : ℚ) ≤ eps / 10000 * (q' : ℚ) := by
    have h4 : (eps / 10000) ^ 4 ≤ eps / 10000 := by
      have hle1 : eps / 10000 ≤ 1 := by linarith only [heps_lt]
      have h2 : (eps / 10000) ^ 2 ≤ eps / 10000 := by nlinarith only [hle1, heps_pos]
      nlinarith only [h2, hle1, heps_pos]
    rw [div_le_iff₀ hq_pos] at hk_q_small
    nlinarith only [hk_q_small, h4, hq_pos.le]
  have hF1_k : (F1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast (by omega : F1 ≤ k')
  have hC_q_eps : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    let X : ℚ := 10000 * ((C_high : ℚ) + 100) / eps
    have hX1 : (1 : ℚ) ≤ X := by
      have : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans this (le_div_self (by positivity) heps_pos heps_lt.le)
    have hX2 : X ≤ X ^ 2 := by nlinarith only [hX1]
    have hX_q : X < (q' : ℚ) := lt_of_le_of_lt hX2 hq_big
    have hmul' := (div_lt_iff₀ heps_pos).mp hX_q
    linarith only [hmul']
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hF1_nn : (0 : ℚ) ≤ (F1 : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hq_nn : (0 : ℚ) ≤ (q' : ℚ) := Nat.cast_nonneg _
  have hq1_q : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq1
  have h1_sub : (((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2)) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) * (q' : ℚ) ^ 2 +
      eps / 10000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
      have h1 : eps / 10000 ≤ 1 := by linarith only [heps_lt]
      have h2 := mul_le_of_le_one_left hq_nn h1
      linarith only [hk_q_eps, h2]
    have hF1_le_q : (F1 : ℚ) ≤ (q' : ℚ) := by linarith only [hF1_k, hk_le_q]
    have h_F1_2 : (F1 : ℚ) * ((F1 : ℚ) - 1) / 2 ≤ eps / 10000 * (q' : ℚ) ^ 2 := by
      by_cases hF1_0 : F1 = 0
      · simp [hF1_0]; positivity
      · have hF1_ge1 : (0 : ℚ) ≤ (F1 : ℚ) - 1 := by
          have : 1 ≤ F1 := Nat.pos_of_ne_zero hF1_0
          have : (1 : ℚ) ≤ (F1 : ℚ) := by exact_mod_cast this
          linarith only [this]
        have hF1_eps : (F1 : ℚ) ≤ eps / 10000 * (q' : ℚ) := by linarith only [hF1_k, hk_q_eps]
        have hmul := mul_le_mul hF1_eps (by linarith only [hF1_le_q] : (F1 : ℚ) - 1 ≤ (q' : ℚ))
          hF1_ge1 (by positivity)
        linarith only [hmul, mul_nonneg heps_pos.le (sq_nonneg (q' : ℚ)),
          show eps / 10000 * (q' : ℚ) * (q' : ℚ) = eps / 10000 * (q' : ℚ) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left h_F1_2 hk_nn
    linarith only [hmul,
      show (k' : ℚ) * (eps / 10000 * (q' : ℚ) ^ 2) = eps / 10000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring,
      show (((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2)) =
        ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) * (q' : ℚ) ^ 2 +
        (k' : ℚ) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) by ring]
  have h2_sub : (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) +
        α * (q' : ℚ) * ((q' : ℚ) + 2)) ≤
      (F1 : ℚ) * α * (q' : ℚ) ^ 2 + (F1 : ℚ) ^ 2 * (q' : ℚ) +
      eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_term1 : (F1 : ℚ) * ((posPartners G' q' l').card : ℚ) ≤
        (F1 : ℚ) ^ 2 * (q' : ℚ) + (F1 : ℚ) * (k' : ℚ) + 3 * (F1 : ℚ) * (q' : ℚ) +
        2 * (F1 : ℚ) * (C_high : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_left hPl_hi hF1_nn
      linarith only [hmul,
        show (F1 : ℚ) * ((F1 : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ)) =
          (F1 : ℚ) ^ 2 * (q' : ℚ) + (F1 : ℚ) * (k' : ℚ) + 3 * (F1 : ℚ) * (q' : ℚ) +
          2 * (F1 : ℚ) * (C_high : ℚ) by ring]
    have h_Fk : (F1 : ℚ) * (k' : ℚ) ≤ eps / 10000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h1 : (F1 : ℚ) * (k' : ℚ) ≤ (eps / 10000 * (q' : ℚ)) * (k' : ℚ) :=
        mul_le_mul_of_nonneg_right (le_trans hF1_k hk_q_eps) hk_nn
      have h2 : eps / 10000 * (k' : ℚ) * (q' : ℚ) ≤ eps / 10000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
        have hq_sq : (q' : ℚ) ≤ (q' : ℚ) ^ 2 := le_self_pow₀ hq1_q (by norm_num)
        exact mul_le_mul_of_nonneg_left hq_sq (by positivity)
      linarith only [h1, h2,
        show (eps / 10000 * (q' : ℚ)) * (k' : ℚ) = eps / 10000 * (k' : ℚ) * (q' : ℚ) by ring]
    have h_FC : 2 * (F1 : ℚ) * (C_high : ℚ) ≤ eps / 500 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h1 : 2 * (F1 : ℚ) * (C_high : ℚ) ≤ 2 * (k' : ℚ) * (eps / 1000 * (q' : ℚ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF1_k (by norm_num))
          (by linarith only [hC_q_eps]) hC_nn (by positivity)
      have h2 : eps / 500 * (k' : ℚ) * (q' : ℚ) ≤ eps / 500 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
        have hq_sq : (q' : ℚ) ≤ (q' : ℚ) ^ 2 := le_self_pow₀ hq1_q (by norm_num)
        exact mul_le_mul_of_nonneg_left hq_sq (by positivity)
      linarith only [h1, h2,
        show 2 * (k' : ℚ) * (eps / 1000 * (q' : ℚ)) = eps / 500 * (k' : ℚ) * (q' : ℚ) by ring]
    have h_F1q_eps : 5 * (F1 : ℚ) * (q' : ℚ) ≤ eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h_1000 : (1000 : ℚ) ≤ eps * (q' : ℚ) := by
        have h1 : (1000 : ℚ) ≤ 1000 * ((C_high : ℚ) + 100) / 100 := by linarith only [hC_nn]
        have h2 : 1000 * ((C_high : ℚ) + 100) / 100 = 10 * ((C_high : ℚ) + 100) := by ring
        have h3 : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ) := hC_q_eps
        linarith only [h1, h2, h3]
      have h_5 : (5 : ℚ) ≤ eps / 200 * (q' : ℚ) := by linarith only [h_1000]
      have h_fq : 5 * (F1 : ℚ) * (q' : ℚ) ≤ (eps / 200 * (q' : ℚ)) * (k' : ℚ) * (q' : ℚ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_5 hF1_k hF1_nn (by positivity)) hq_nn
      linarith only [h_fq,
        show (eps / 200 * (q' : ℚ)) * (k' : ℚ) * (q' : ℚ) =
          eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
    have h_2α : 2 * (F1 : ℚ) * α * (q' : ℚ) ≤ 2 * (F1 : ℚ) * (q' : ℚ) := by
      have h1 : 2 * (F1 : ℚ) * α ≤ 2 * (F1 : ℚ) := by
        have := mul_le_mul_of_nonneg_left hα_le (by positivity : 0 ≤ 2 * (F1 : ℚ))
        linarith only [this]
      exact mul_le_mul_of_nonneg_right h1 hq_nn
    have h_eps_kq2 : 0 ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
    linarith only [h_term1, h_Fk, h_FC, h_F1q_eps, h_2α, h_eps_kq2,
      show (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) + α * (q' : ℚ) * ((q' : ℚ) + 2)) =
        (F1 : ℚ) * ((posPartners G' q' l').card : ℚ) + (F1 : ℚ) * α * (q' : ℚ) ^ 2 +
        2 * (F1 : ℚ) * α * (q' : ℚ) by ring]
  have h3_sub : (k' : ℚ) * ((δ : ℚ) * (q' : ℚ)) ≤ eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le hk_nn) hq_nn
    linarith only [hmul,
      show (k' : ℚ) * (eps / 1000 * (q' : ℚ)) * (q' : ℚ) =
        eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  rw [h2tri_eq] at h1_q
  have h_eps_kq2 : 0 ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
  linarith only [h1_q, h1_sub, h2_sub, h3_sub, h_eps_kq2]

private lemma case1_kRL_aux
    (q' k' F1 δ C_high cf_val : ℕ) (rl_sum eps : ℚ)
    (heps_pos : 0 < eps) (_heps_lt : eps < 1) (hq_pos : 0 < (q' : ℚ))
    (hC_q : (C_high : ℚ) ≤ (q' : ℚ)) (hk_le_q : (k' : ℚ) ≤ (q' : ℚ))
    (hk_1 : (1 : ℚ) ≤ (k' : ℚ)) (hk_F1_2 : (k' : ℚ) + 1 = (F1 : ℚ) + 2)
    (hcf_q : (cf_val : ℚ) ≤ 3 * (q' : ℚ))
    (hδ_le : (δ : ℚ) ≤ eps / 10000 * (q' : ℚ))
    (hq2_eps_k : 20 * (q' : ℚ) ^ 2 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2)
    (hk_big_q : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ))
    (hRL_sum : rl_sum ≤ (q' : ℚ) * (cf_val : ℚ) + (k' : ℚ) * (δ : ℚ) +
      (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) :
    ((k' : ℚ) + 1) * rl_sum ≤
      (F1 : ℚ) * (q' : ℚ) * (cf_val : ℚ) + eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hδ_nn : (0 : ℚ) ≤ (δ : ℚ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hRL_sum (by positivity : 0 ≤ (k' : ℚ) + 1)
  have hcf_bd : 2 * (q' : ℚ) * (cf_val : ℚ) ≤ 6 * (q' : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcf_q (by positivity : 0 ≤ 2 * (q' : ℚ))
    linarith only [this, show 2 * (q' : ℚ) * (3 * (q' : ℚ)) = 6 * (q' : ℚ) ^ 2 by ring]
  have h_6q2 : 6 * (q' : ℚ) ^ 2 ≤ eps / 300 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_nn : 0 ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
    linarith only [hq2_eps_k, sq_nonneg (q' : ℚ), h_nn]
  have h_kkδ : ((k' : ℚ) + 1) * ((k' : ℚ) * (δ : ℚ)) ≤
      eps / 5000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h1 : (k' : ℚ) + 1 ≤ 2 * (k' : ℚ) := by linarith only [hk_1]
    have h2 : (k' : ℚ) * (δ : ℚ) ≤ (q' : ℚ) * (eps / 10000 * (q' : ℚ)) :=
      mul_le_mul hk_le_q hδ_le hδ_nn hq_pos.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg hk_nn hδ_nn) (by positivity)
    linarith only [h3,
      show 2 * (k' : ℚ) * ((q' : ℚ) * (eps / 10000 * (q' : ℚ))) =
        eps / 5000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h1 : (k' : ℚ) + 1 ≤ 2 * (k' : ℚ) := by linarith only [hk_1]
  have h_tot_1 : (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) ≤
      eps / 500 * (q' : ℚ) ^ 2 := by
    have hδC : (δ : ℚ) * (C_high : ℚ) ≤ (eps / 10000 * (q' : ℚ)) * (q' : ℚ) :=
      mul_le_mul hδ_le hC_q hC_nn (by positivity)
    have hrem1 : (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) ≤
        eps / 10000 * (q' : ℚ) ^ 2 + 6 * (q' : ℚ) := by
      linarith only [hδC, hC_q, show eps / 10000 * (q' : ℚ) * (q' : ℚ) =
        eps / 10000 * (q' : ℚ) ^ 2 by ring]
    have h6q_eps : 6 * (q' : ℚ) ≤ eps / 1000 * (q' : ℚ) ^ 2 := by
      have h_6000 : (6000 : ℚ) ≤ eps * (q' : ℚ) := by
        linarith only [hk_big_q, hC_nn]
      have h1'' := mul_le_mul_of_nonneg_right h_6000 hq_pos.le
      linarith only [h1'', show eps * (q' : ℚ) * (q' : ℚ) = eps * (q' : ℚ) ^ 2 by ring]
    have : 0 ≤ eps * (q' : ℚ) ^ 2 := by positivity
    linarith only [hrem1, h6q_eps, this]
  have hmul2 := mul_le_mul h1 h_tot_1 (by positivity) (by positivity)
  linarith only [hmul, hcf_bd, h_6q2, h_kkδ, hmul2,
    show 2 * (k' : ℚ) * (eps / 500 * (q' : ℚ) ^ 2) =
      eps / 250 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring,
    show ((k' : ℚ) + 1) * ((q' : ℚ) * (cf_val : ℚ) + (k' : ℚ) * (δ : ℚ) +
        (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) =
      (F1 : ℚ) * (q' : ℚ) * (cf_val : ℚ) + 2 * (q' : ℚ) * (cf_val : ℚ) +
        ((k' : ℚ) + 1) * ((k' : ℚ) * (δ : ℚ)) +
        ((k' : ℚ) + 1) * ((δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) by
      rw [hk_F1_2]; ring,
    show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]

private lemma case1_rlsq_aux
    (q' k' δ C_high cf_val F_val : ℕ) (rlsq_sum rl_sum eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hq1_q : (1 : ℚ) ≤ (q' : ℚ)) (hq_pos : 0 < (q' : ℚ))
    (hC_q : (C_high : ℚ) ≤ (q' : ℚ))
    (hcf_q : (cf_val : ℚ) ≤ 3 * (q' : ℚ)) (hFpos_q : (F_val : ℚ) ≤ 3 * (q' : ℚ))
    (hδ_le : (δ : ℚ) ≤ eps / 10000 * (q' : ℚ))
    (hq2_eps_k : 20 * (q' : ℚ) ^ 2 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2)
    (hk_big_q : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ))
    (hRL_sum : rl_sum ≤ (q' : ℚ) * (cf_val : ℚ) + (k' : ℚ) * (δ : ℚ) +
      (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ))
    (hRL_sq : rlsq_sum ≤ rl_sum + 2 * (δ : ℚ) ^ 2 + (cf_val : ℚ) ^ 2 +
      2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (F_val : ℚ))) :
    rlsq_sum / 2 ≤ eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hδ_nn : (0 : ℚ) ≤ (δ : ℚ) := Nat.cast_nonneg _
  have hδ_q : (δ : ℚ) ≤ (q' : ℚ) := by
    have h1 : eps / 10000 ≤ 1 := by linarith only [heps_lt]
    have h2 := mul_le_of_le_one_left hq_pos.le h1
    linarith only [hδ_le, h2]
  have hRL_q2 : rl_sum ≤ 10 * (q' : ℚ) ^ 2 + (k' : ℚ) * (q' : ℚ) := by
    have h1 : (q' : ℚ) * (cf_val : ℚ) ≤ 3 * (q' : ℚ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcf_q hq_pos.le
      linarith only [this, show (q' : ℚ) * (3 * (q' : ℚ)) = 3 * (q' : ℚ) ^ 2 by ring]
    have h2 : (k' : ℚ) * (δ : ℚ) ≤ (k' : ℚ) * (q' : ℚ) :=
      mul_le_mul_of_nonneg_left hδ_q hk_nn
    have h3 : (δ : ℚ) * (C_high : ℚ) ≤ (q' : ℚ) ^ 2 := by
      rw [sq]; exact mul_le_mul hδ_q hC_q hC_nn hq_pos.le
    have h4 : 4 * (q' : ℚ) + 2 * (C_high : ℚ) ≤ 6 * (q' : ℚ) := by linarith only [hC_q]
    have h5 : 6 * (q' : ℚ) ≤ 6 * (q' : ℚ) ^ 2 := by
      have := le_self_pow₀ hq1_q (by norm_num : 2 ≠ 0)
      linarith only [this]
    linarith only [hRL_sum, h1, h2, h3, h4, h5]
  have h_2δ2 : 2 * (δ : ℚ) ^ 2 ≤ 2 * (q' : ℚ) ^ 2 := by
    have := pow_le_pow_left₀ hδ_nn hδ_q 2
    linarith only [this]
  have h_cf2 : (cf_val : ℚ) ^ 2 ≤ 9 * (q' : ℚ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcf_q 2
    linarith only [this, show (3 * (q' : ℚ)) ^ 2 = 9 * (q' : ℚ) ^ 2 by ring]
  have h_2kδ2 : 2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ)) ≤
      eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h1 : (δ : ℚ) ≤ eps / 10000 * (q' : ℚ) := hδ_le
    have h2 : 2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ)) ≤
        2 * (q' : ℚ) * ((k' : ℚ) * (eps / 10000 * (q' : ℚ))) :=
      mul_le_mul (by linarith only [hδ_q])
        (mul_le_mul_of_nonneg_left h1 hk_nn) (by positivity) (by positivity)
    linarith only [h2,
      show 2 * (q' : ℚ) * ((k' : ℚ) * (eps / 10000 * (q' : ℚ))) =
        eps / 5000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring,
      show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
  have h_2δF : 2 * (δ : ℚ) * (F_val : ℚ) ≤ 6 * (q' : ℚ) ^ 2 := by
    have := mul_le_mul hδ_q hFpos_q (Nat.cast_nonneg _) hq_pos.le
    linarith only [this, show (q' : ℚ) * (3 * (q' : ℚ)) = 3 * (q' : ℚ) ^ 2 by ring]
  have h_27q2 : 27 * (q' : ℚ) ^ 2 ≤ eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    linarith only [hq2_eps_k, show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
  have h_kq : (k' : ℚ) * (q' : ℚ) ≤ eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_1000 : (1000 : ℚ) ≤ eps * (q' : ℚ) := by linarith only [hk_big_q, hC_nn]
    have h1 := mul_le_mul_of_nonneg_left h_1000 hk_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hq_pos.le
    linarith only [h2,
      show (k' : ℚ) * (eps * (q' : ℚ)) * (q' : ℚ) = eps * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h_sum_rl2 : rlsq_sum ≤ eps / 25 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    linarith only [hRL_sq, hRL_q2, h_2δ2, h_cf2, h_2kδ2, h_2δF, h_27q2, h_kq,
      show 2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (F_val : ℚ)) =
        2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ)) + 2 * (δ : ℚ) * (F_val : ℚ) by ring,
      show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
  linarith only [h_sum_rl2]

private lemma case1_rn_aux
    (q' k' t C_high : ℕ) (rn_sum eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hq1_q : (1 : ℚ) ≤ (q' : ℚ)) (hq_pos : 0 < (q' : ℚ))
    (_hC_q : (C_high : ℚ) ≤ (q' : ℚ)) (_hk_le_q : (k' : ℚ) ≤ (q' : ℚ))
    (hk_1 : (1 : ℚ) ≤ (k' : ℚ))
    (hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (eps / 10000) ^ 4)
    (ht_q_eps : (t : ℚ) ≤ eps / 5000 * (q' : ℚ))
    (hq2_eps_k : 20 * (q' : ℚ) ^ 2 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2)
    (hk_big_q : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ))
    (h_rn_pos : 0 ≤ rn_sum)
    (h_rn_tight : rn_sum ≤ 2 * (k' : ℚ) * (q' : ℚ) + 5 * (q' : ℚ)) :
    ((k' : ℚ) + 1 + 2 * (t : ℚ)) / 2 * rn_sum ≤
      eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have h_fac : ((k' : ℚ) + 1 + 2 * (t : ℚ)) / 2 ≤ (k' : ℚ) + (t : ℚ) := by
    linarith only [hk_1]
  have h_kt : (k' : ℚ) + (t : ℚ) ≤ eps / 2000 * (q' : ℚ) := by
    have h1 : (k' : ℚ) ≤ eps / 10000 * (q' : ℚ) := by
      have h_1 : (eps / 10000) ^ 4 ≤ eps / 10000 := by
        have hle1 : (eps / 10000) ^ 3 ≤ 1 :=
          pow_le_one₀ (by positivity) (by linarith only [heps_lt])
        calc (eps / 10000) ^ 4 = (eps / 10000) * (eps / 10000) ^ 3 := by ring
          _ ≤ (eps / 10000) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = eps / 10000 := mul_one _
      rw [div_le_iff₀ hq_pos] at hk_q_small
      have h_mul := mul_le_mul_of_nonneg_right h_1 hq_pos.le
      linarith only [hk_q_small, h_mul]
    linarith only [h1, ht_q_eps]
  have h_kt_2kq : ((k' : ℚ) + (t : ℚ)) * (2 * (k' : ℚ) * (q' : ℚ)) ≤
      eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_kt (by positivity : 0 ≤ 2 * (k' : ℚ) * (q' : ℚ))
    linarith only [this,
      show eps / 2000 * (q' : ℚ) * (2 * (k' : ℚ) * (q' : ℚ)) =
        eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h_kt_5q : ((k' : ℚ) + (t : ℚ)) * (5 * (q' : ℚ)) ≤
      eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_5kq : 5 * (k' : ℚ) * (q' : ℚ) ≤ eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h_1000 : (1000 : ℚ) ≤ eps * (q' : ℚ) := by linarith only [hk_big_q, hC_nn]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_1000 hk_nn) hq_pos.le
      linarith only [h1,
        show (k' : ℚ) * (eps * (q' : ℚ)) * (q' : ℚ) = eps * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
    have h_5tq : 5 * (t : ℚ) * (q' : ℚ) ≤ 5 * (q' : ℚ) ^ 2 := by
      have ht_q : (t : ℚ) ≤ (q' : ℚ) := by
        have : eps / 5000 ≤ 1 := by linarith only [heps_lt]
        have := mul_le_of_le_one_left hq_pos.le this
        linarith only [ht_q_eps, this]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_q (by norm_num : (0 : ℚ) ≤ 5)) hq_pos.le
      linarith only [h1, show 5 * (q' : ℚ) * (q' : ℚ) = 5 * (q' : ℚ) ^ 2 by ring]
    have h_5q2 : 5 * (q' : ℚ) ^ 2 ≤ eps / 400 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      linarith only [hq2_eps_k]
    linarith only [h_5kq, h_5tq, h_5q2,
      show ((k' : ℚ) + (t : ℚ)) * (5 * (q' : ℚ)) =
        5 * (k' : ℚ) * (q' : ℚ) + 5 * (t : ℚ) * (q' : ℚ) by ring,
      show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
  have h_mul := mul_le_mul h_fac h_rn_tight h_rn_pos (by positivity)
  linarith only [h_mul, h_kt_2kq, h_kt_5q,
    show ((k' : ℚ) + (t : ℚ)) * (2 * (k' : ℚ) * (q' : ℚ) + 5 * (q' : ℚ)) =
      ((k' : ℚ) + (t : ℚ)) * (2 * (k' : ℚ) * (q' : ℚ)) +
      ((k' : ℚ) + (t : ℚ)) * (5 * (q' : ℚ)) by ring,
    show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]

private lemma case1_Tsmall_bd_aux
    {V : Type*} [Fintype V] [DecidableEq V] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (q' k' F1 b δ C_high t : ℕ) (eps α : ℚ)
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    (hcard : Fintype.card V = q' ^ 2 + q' + 2)
    (hhigh : (highSet G' q').card ≤ C_high) (hFpos : Fpos G' q' ≤ 2 * q' + C_high)
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_def : deficiency G' q' l' = (k' : ℤ)) (hF1_eq : k' - 1 = F1)
    (hδ_eq : (G'.neighborFinset l' ∩ lowSet G' q').card = δ)
    (hb_eq : b = (posPartners G' q' l' ∩ lowSet G' q').card)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hq_pos : 0 < (q' : ℚ)) (hq100 : 100 ≤ q')
    (hk_ge : 100000 ≤ k') (hk_ge_eps : 100000 * ((C_high : ℚ) + 1) / eps < (k' : ℚ))
    (hq_big : (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 < (q' : ℚ))
    (hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (eps / 10000) ^ 4)
    (hδ_le : (δ : ℚ) ≤ eps / 10000 * (q' : ℚ))
    (ht_over_q : (t : ℚ) / (q' : ℚ) ≤ eps / 5000)
    (hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (T_small : Finset V) (hT_small : ∀ v ∈ T_small, mv G' q' l' v < t)
    (hbv_small_ge : ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) +
        5 * (C_high : ℚ) * (q' : ℚ)) ≤
      ∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ))
    (hα_def : α = 2 * (triCount G' l' : ℚ) / (q' : ℚ)) (hα_nn : 0 ≤ α) (hα_le : α ≤ 1) :
    ∑ v ∈ T_small, ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) +
      eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hpart_small : T_small = (T_small \ highSet G' q') ∪ (T_small ∩ highSet G' q') := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisj_small : Disjoint (T_small \ highSet G' q') (T_small ∩ highSet G' q') := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
    exact h1.2 h2.2
  rw [hpart_small, Finset.sum_union hdisj_small]
  have hhigh_small : ∑ v ∈ T_small ∩ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      (C_high : ℚ) * (t : ℚ) ^ 2 := by
    calc ∑ v ∈ T_small ∩ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)
        ≤ ∑ _v ∈ T_small ∩ highSet G' q', (t : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvt : mv G' q' l' v < t := hT_small v (mem_inter.mp hv).1
          rw [choose_two_cast]
          have : (mv G' q' l' v : ℚ) ≤ (t : ℚ) := by exact_mod_cast hvt.le
          nlinarith only [this, Nat.cast_nonneg (α := ℚ) (mv G' q' l' v)]
      _ = ((T_small ∩ highSet G' q').card : ℚ) * (t : ℚ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_high : ℚ) * (t : ℚ) ^ 2 := by
          have hle : (T_small ∩ highSet G' q').card ≤ C_high :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
  have hnh_small := case1_hnh_small_aux hfree hmax hl'
    (by rw [hk_def, Int.toNat_natCast] : (deficiency G' q' l').toNat = k')
    hb_eq T_small hT_small
  have hDv_q := case1_hDv_q_aux hfree hmax hcard hhigh hFpos hl' hk_def hF1_eq
    (le_trans (by norm_num : 2 ≤ 100000) hk_ge) hδ_eq eps α heps_pos heps_lt hq_pos
    (le_trans (by omega : 1 ≤ 100) hq100) hq_big hk_q_small
    (le_trans hδ_le (mul_le_mul_of_nonneg_right (by linarith only [heps_pos]) hq_pos.le))
    hα_def hα_nn hα_le
  have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    let X : ℚ := 10000 * ((C_high : ℚ) + 100) / eps
    have hX1 : (1 : ℚ) ≤ X := by
      have : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans this (le_div_self (by positivity) heps_pos heps_lt.le)
    have hX2 : X ≤ X ^ 2 := by nlinarith only [hX1]
    have h1 : (C_high : ℚ) ≤ X := by
      have : (C_high : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans this (le_div_self (by positivity) heps_pos heps_lt.le)
    linarith only [h1, hX2, hq_big]
  have hRL_sum : ∑ v : V, RL G' q' l' v ≤
      (q' : ℚ) * (cfPos G' q' l' : ℚ) + (k' : ℚ) * (δ : ℚ) +
      (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) := by
    have h1 := sum_RL_le hfree q' hmax hcard l'
    rw [show (deficiency G' q' l').toNat = k' by rw [hk_def, Int.toNat_natCast], hδ_eq] at h1
    have hcf_q : (cfPos G' q' l' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
      exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos
    have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
    have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have h_hd : (δ : ℚ) * ((highSet G' q').card : ℚ) ≤ (δ : ℚ) * (C_high : ℚ) :=
      mul_le_mul_of_nonneg_left hhigh_q (Nat.cast_nonneg _)
    linarith only [h1, hcf_q, hFpos_q, h_hd]
  have hRL_sq : ∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2 ≤
      (∑ v : V, RL G' q' l' v) + 2 * (δ : ℚ) ^ 2 + (cfPos G' q' l' : ℚ) ^ 2 +
      2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (Fpos G' q' : ℚ)) := by
    have h := sum_RL_sq_le hfree q' hmax hcard l'
    rwa [show (deficiency G' q' l').toNat = k' by rw [hk_def, Int.toNat_natCast], hδ_eq] at h
  have hb_choose : ((b.choose 2 : ℕ) : ℚ) ≤ 5 * (q' : ℚ) ^ 2 := by
    rw [choose_two_cast b]
    have h_1 : (b : ℚ) ≤ 3 * (q' : ℚ) := by linarith only [hb_le_2qC, hC_q]
    have hb_nn : 0 ≤ (b : ℚ) := Nat.cast_nonneg _
    have h_2 : (b : ℚ) * ((b : ℚ) - 1) ≤ (b : ℚ) * (b : ℚ) :=
      mul_le_mul_of_nonneg_left (by linarith only) hb_nn
    have h_3 : (b : ℚ) * (b : ℚ) ≤ (3 * (q' : ℚ)) * (3 * (q' : ℚ)) :=
      mul_le_mul h_1 h_1 hb_nn (by positivity)
    linarith only [h_2, h_3, sq_nonneg (q' : ℚ),
      show (3 * (q' : ℚ)) * (3 * (q' : ℚ)) = 9 * (q' : ℚ) ^ 2 by ring]
  have hk_big_q : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have h10000_ge1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
    have hX1 : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) / eps := by
      rw [le_div_iff₀ heps_pos]
      linarith only [h10000_ge1, heps_lt]
    have hX2 : 10000 * ((C_high : ℚ) + 100) / eps ≤
        (10000 * ((C_high : ℚ) + 100) / eps) ^ 2 := by nlinarith only [hX1]
    have hX_q : 10000 * ((C_high : ℚ) + 100) / eps < (q' : ℚ) := lt_of_le_of_lt hX2 hq_big
    have hmul : 10000 * ((C_high : ℚ) + 100) < (q' : ℚ) * eps :=
      (div_lt_iff₀ heps_pos).mp hX_q
    rw [mul_comm] at hmul
    linarith only [hmul]
  have hq2_eps_k : 20 * (q' : ℚ) ^ 2 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hmul : 100000 * ((C_high : ℚ) + 1) < (k' : ℚ) * eps :=
      (div_lt_iff₀ heps_pos).mp hk_ge_eps
    rw [mul_comm] at hmul
    have hq20 : 0 ≤ (q' : ℚ) ^ 2 := sq_nonneg _
    have h100k : 100000 ≤ eps * (k' : ℚ) := by
      have : (100000 : ℚ) ≤ 100000 * ((C_high : ℚ) + 1) := by linarith only [hC_nn]
      linarith only [hmul, this]
    have hmul2 := mul_le_mul_of_nonneg_right h100k hq20
    linarith only [hmul2, hq20]
  have ht_q_eps : (t : ℚ) ≤ eps / 5000 * (q' : ℚ) := (div_le_iff₀ hq_pos).mp ht_over_q
  have ht2_bd : (C_high : ℚ) * (t : ℚ) ^ 2 ≤ eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have ht_le_q : (t : ℚ) ≤ (q' : ℚ) := by nlinarith only [ht_q_eps, heps_lt, hq_pos]
    have hCt : (C_high : ℚ) * (t : ℚ) ^ 2 ≤ (C_high : ℚ) * (q' : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le_q 2)
        (Nat.cast_nonneg _)
    have hC_eps_k : (C_high : ℚ) ≤ eps / 100000 * (k' : ℚ) := by
      have hmul : 100000 * ((C_high : ℚ) + 1) < (k' : ℚ) * eps :=
        (div_lt_iff₀ heps_pos).mp hk_ge_eps
      rw [mul_comm] at hmul
      linarith only [hmul]
    have hq2_nn : 0 ≤ (q' : ℚ) ^ 2 := sq_nonneg _
    have h1 : (C_high : ℚ) * (q' : ℚ) ^ 2 ≤ eps / 100000 * (k' : ℚ) * (q' : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_eps_k hq2_nn
    have h2 : 0 ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
    linarith only [hCt, h1, h2]
  have hRL0_sum : 0 ≤ ∑ v : V, RL G' q' l' v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hRN0_sum : 0 ≤ ∑ v : V, RN G' q' l' v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have h_1 : (eps / 10000) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [heps_lt])
    rw [div_le_iff₀ hq_pos] at hk_q_small
    have h_2 := mul_le_of_le_one_left hq_pos.le h_1
    linarith only [hk_q_small, h_2]
  have hq1_q : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hk_1 : (1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast (by omega : 1 ≤ k')
  have hk_F1_2 : (k' : ℚ) + 1 = (F1 : ℚ) + 2 := by
    have : F1 + 1 = k' := by rw [← hF1_eq]; exact Nat.sub_add_cancel (by omega : 1 ≤ k')
    have : (F1 : ℚ) + 1 = (k' : ℚ) := by exact_mod_cast this
    linarith only [this]
  have hcf_q : (cfPos G' q' l' : ℚ) ≤ 3 * (q' : ℚ) := by
    have h1 : (cfPos G' q' l' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
      exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos
    linarith only [h1, hC_q]
  have hFpos_q : (Fpos G' q' : ℚ) ≤ 3 * (q' : ℚ) := by
    have h1 : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
    linarith only [h1, hC_q]
  have h_kRL := case1_kRL_aux q' k' F1 δ C_high (cfPos G' q' l')
    (∑ v : V, RL G' q' l' v) eps heps_pos heps_lt hq_pos hC_q hk_le_q hk_1 hk_F1_2
    hcf_q hδ_le hq2_eps_k hk_big_q hRL_sum
  have h_rlsq := case1_rlsq_aux q' k' δ C_high (cfPos G' q' l') (Fpos G' q')
    (∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2)
    (∑ v : V, RL G' q' l' v) eps heps_pos heps_lt hq1_q hq_pos hC_q hcf_q hFpos_q
    hδ_le hq2_eps_k hk_big_q hRL_sum hRL_sq
  have h_rn : ((k' : ℚ) + 1 + 2 * (t : ℚ)) / 2 * ∑ v : V, RN G' q' l' v ≤
      eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_rn_tight : ∑ v : V, RN G' q' l' v ≤ 2 * (k' : ℚ) * (q' : ℚ) + 5 * (q' : ℚ) := by
      have h1 := sum_RN_le hfree q' hmax hcard hl'
      rw [hk_def] at h1
      have h1' : ∑ v : V, RN G' q' l' v ≤
          (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) + ((q' : ℚ) + 1) +
          (Fpos G' q' : ℚ) + ((highSet G' q').card : ℚ) * (3 + (Fpos G' q' : ℚ)) := by
        simpa using h1
      have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
      have h_kq : (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) ≤ (k' : ℚ) * (q' : ℚ) := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hk_1] :
          (q' : ℚ) + 1 - (k' : ℚ) ≤ (q' : ℚ)) hk_nn
        exact this
      have h_hi : ((highSet G' q').card : ℚ) * (3 + (Fpos G' q' : ℚ)) ≤
          (C_high : ℚ) * (4 * (q' : ℚ)) := by
        have h3f : 3 + (Fpos G' q' : ℚ) ≤ 4 * (q' : ℚ) := by
          have : (3 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 3 ≤ q')
          linarith only [hFpos_q, this]
        exact mul_le_mul hhigh_q h3f (by positivity) hC_nn
      have h_C_k : (C_high : ℚ) ≤ 1 / 4 * (k' : ℚ) := by
        have h1'' := hk_ge_eps
        rw [div_lt_iff₀ heps_pos] at h1''
        have h2' : eps * (k' : ℚ) ≤ (k' : ℚ) := mul_le_of_le_one_left hk_nn heps_lt.le
        linarith only [h1'', h2', hC_nn]
      have h_4Cq : (C_high : ℚ) * (4 * (q' : ℚ)) ≤ (k' : ℚ) * (q' : ℚ) := by
        have := mul_le_mul_of_nonneg_right h_C_k (by positivity : 0 ≤ 4 * (q' : ℚ))
        linarith only [this]
      have h_rem : (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) + ((q' : ℚ) + 1) +
          (Fpos G' q' : ℚ) + ((highSet G' q').card : ℚ) * (3 + (Fpos G' q' : ℚ)) ≤
          2 * (k' : ℚ) * (q' : ℚ) + 5 * (q' : ℚ) := by
        linarith only [h_kq, hFpos_q, h_hi, h_4Cq, hq1_q]
      exact le_trans h1' h_rem
    exact case1_rn_aux q' k' t C_high (∑ v : V, RN G' q' l' v) eps
      heps_pos heps_lt hq1_q hq_pos hC_q hk_le_q hk_1 hk_q_small ht_q_eps hq2_eps_k
      hk_big_q hRN0_sum h_rn_tight
  have h_rn' : (t : ℚ) * ∑ v : V, RN G' q' l' v ≤ eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have ht_le : (t : ℚ) ≤ ((k' : ℚ) + 1 + 2 * (t : ℚ)) / 2 := by linarith only [hk_1]
    exact le_trans (mul_le_mul_of_nonneg_right ht_le hRN0_sum) h_rn
  have h_b : ((b.choose 2 : ℕ) : ℚ) ≤ eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h_nn : 0 ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 :=
      mul_nonneg (mul_nonneg heps_pos.le hk_nn) (sq_nonneg _)
    linarith only [hb_choose, hq2_eps_k, h_nn]
  have h_bv_err : (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) +
      5 * (C_high : ℚ) * (q' : ℚ)) ≤ 9 / 1000 * eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hF1_k : (F1 : ℚ) ≤ (k' : ℚ) := by
      rw [← hF1_eq]; exact_mod_cast Nat.sub_le k' 1
    have h1_tight : (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ)) ≤
        eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have hF1_eps : (F1 : ℚ) ≤ eps / 10000 * (q' : ℚ) := by
        have h4 : (eps / 10000) ^ 4 ≤ eps / 10000 := by
          have h3 : (eps / 10000) ^ 3 ≤ 1 :=
            pow_le_one₀ (by positivity) (by linarith only [heps_lt])
          calc (eps / 10000) ^ 4 = (eps / 10000) * (eps / 10000) ^ 3 := by ring
            _ ≤ (eps / 10000) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = eps / 10000 := mul_one _
        rw [div_le_iff₀ hq_pos] at hk_q_small
        have := mul_le_mul_of_nonneg_right h4 hq_pos.le
        linarith only [hF1_k, hk_q_small, this]
      have h1a := mul_le_mul_of_nonneg_right hF1_eps
        (by positivity : 0 ≤ eps / 100 * (k' : ℚ) * (q' : ℚ))
      have h1b : (eps / 10000 * (q' : ℚ)) * (eps / 100 * (k' : ℚ) * (q' : ℚ)) ≤
          eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
        have : eps / 10000 * (eps / 100) ≤ eps / 1000 := by
          nlinarith only [heps_pos, heps_lt]
        have hnn : 0 ≤ (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
        nlinarith only [this, hnn,
          show (eps / 10000 * (q' : ℚ)) * (eps / 100 * (k' : ℚ) * (q' : ℚ)) =
            (eps / 10000 * (eps / 100)) * ((k' : ℚ) * (q' : ℚ) ^ 2) by ring]
      linarith only [h1a, h1b]
    have h2_tight : (F1 : ℚ) * (10 * (q' : ℚ)) ≤ eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h10_eps : 10 ≤ eps / 1000 * (q' : ℚ) := by linarith only [hk_big_q, hC_nn]
      have h2a := mul_le_mul hF1_k (mul_le_mul_of_nonneg_right h10_eps hq_pos.le)
        (by positivity) hk_nn
      linarith only [h2a,
        show (k' : ℚ) * (eps / 1000 * (q' : ℚ) * (q' : ℚ)) =
          eps / 1000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
    have h3_tight : (F1 : ℚ) * (5 * (C_high : ℚ) * (q' : ℚ)) ≤
        5 / 1000 * eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have hC_eps : (C_high : ℚ) ≤ eps / 1000 * (q' : ℚ) := by linarith only [hk_big_q]
      have h3a := mul_le_mul hF1_k
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC_eps (by norm_num : (0 : ℚ) ≤ 5)) hq_pos.le)
        (by positivity) hk_nn
      linarith only [h3a,
        show (k' : ℚ) * (5 * (eps / 1000 * (q' : ℚ)) * (q' : ℚ)) =
          5 / 1000 * eps * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
    linarith only [h1_tight, h2_tight, h3_tight,
      show (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) +
          5 * (C_high : ℚ) * (q' : ℚ)) =
        (F1 : ℚ) * (eps / 100 * (k' : ℚ) * (q' : ℚ)) + (F1 : ℚ) * (10 * (q' : ℚ)) +
        (F1 : ℚ) * (5 * (C_high : ℚ) * (q' : ℚ)) by ring,
      show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
  linarith only [hhigh_small, hnh_small, hDv_q, hbv_small_ge, h_bv_err, h_kRL, h_rlsq, h_rn', h_b,
    ht2_bd, show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]

private lemma case1_err_bd_aux
    (q' k' F1 b C_high m Fpos_val : ℕ) (eps α : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hq1 : (1 : ℚ) ≤ (q' : ℚ)) (hq_pos : 0 < (q' : ℚ))
    (hF1_k : (F1 : ℚ) ≤ (k' : ℚ)) (hα_le : α ≤ 1)
    (hC_q : (C_high : ℚ) + 100 ≤ eps / 1000 * (q' : ℚ))
    (hk_q_eps : (k' : ℚ) ≤ eps / 10000 * (q' : ℚ))
    (hFpos_q : (Fpos_val : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hm_hi : (m : ℚ) ≤ ((F1 : ℚ) + α) * (q' : ℚ) + 5 * (q' : ℚ))
    (h20q2 : 200 * (q' : ℚ) ^ 2 ≤ eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2) :
    (F1 : ℚ) ^ 2 * (q' : ℚ) + (q' : ℚ) * (b : ℚ) +
      2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) +
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) +
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) +
      ((m : ℚ) + (Fpos_val : ℚ) * ((q' : ℚ) + 2)) / 2 ≤
      eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
  have hC_le_q : (C_high : ℚ) ≤ (q' : ℚ) := by
    have h1' : (C_high : ℚ) ≤ eps / 1000 * (q' : ℚ) := by linarith only [hC_q]
    have h2' := mul_le_of_le_one_left hq_pos.le (by linarith only [heps_lt] : eps / 1000 ≤ 1)
    linarith only [h1', h2']
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have h2' := mul_le_of_le_one_left hq_pos.le (by linarith only [heps_lt] : eps / 10000 ≤ 1)
    linarith only [hk_q_eps, h2']
  have h_f1q : (F1 : ℚ) ^ 2 * (q' : ℚ) ≤ (eps / 10000) * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have h1' : (F1 : ℚ) * (F1 : ℚ) ≤ (k' : ℚ) * (eps / 10000 * (q' : ℚ)) :=
      mul_le_mul hF1_k (le_trans hF1_k hk_q_eps) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2' := mul_le_mul_of_nonneg_right h1' hq_pos.le
    linarith only [h2',
      show (F1 : ℚ) * (F1 : ℚ) * (q' : ℚ) = (F1 : ℚ) ^ 2 * (q' : ℚ) by ring,
      show (k' : ℚ) * (eps / 10000 * (q' : ℚ)) * (q' : ℚ) =
        eps / 10000 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h_qb : (q' : ℚ) * (b : ℚ) ≤ 3 * (q' : ℚ) ^ 2 := by
    have h1' : (b : ℚ) ≤ 3 * (q' : ℚ) := by linarith only [hb_le_2qC, hC_le_q]
    have h2' := mul_le_mul_of_nonneg_left h1' hq_pos.le
    linarith only [h2', show (q' : ℚ) * (3 * (q' : ℚ)) = 3 * (q' : ℚ) ^ 2 by ring]
  have h_2FC : 2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) ≤
      2 * (eps / 1000) * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hC' : (C_high : ℚ) ≤ eps / 1000 * (q' : ℚ) := by linarith only [hC_q]
    have h1' : 2 * (F1 : ℚ) * (q' : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1_k (by norm_num)) hq_pos.le
    have h2' := mul_le_mul h1' hC' (Nat.cast_nonneg _) (by positivity)
    linarith only [h2',
      show 2 * (k' : ℚ) * (q' : ℚ) * (eps / 1000 * (q' : ℚ)) =
        2 * (eps / 1000) * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h_4q : 4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) ≤ 24 * (q' : ℚ) ^ 2 := by
    have h1' : 4 * ((q' : ℚ) + (C_high : ℚ) + 4) ≤ 24 * (q' : ℚ) := by linarith only [hC_le_q, hq1]
    have h2' := mul_le_mul_of_nonneg_right h1' hq_pos.le
    linarith only [h2', show 24 * (q' : ℚ) * (q' : ℚ) = 24 * (q' : ℚ) ^ 2 by ring]
  have h_4k : 4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) ≤ 24 * (q' : ℚ) ^ 2 := by
    have h1' : 4 * ((k' : ℚ) + (C_high : ℚ) + 4) ≤ 24 * (q' : ℚ) := by
      linarith only [hk_le_q, hC_le_q, hq1]
    have h2' := mul_le_mul_of_nonneg_right h1' hq_pos.le
    linarith only [h2', show 24 * (q' : ℚ) * (q' : ℚ) = 24 * (q' : ℚ) ^ 2 by ring]
  have h_m_f : ((m : ℚ) + (Fpos_val : ℚ) * ((q' : ℚ) + 2)) / 2 ≤ 20 * (q' : ℚ) ^ 2 := by
    have hFpos_q : (Fpos_val : ℚ) ≤ 3 * (q' : ℚ) := by linarith only [hFpos_q, hC_le_q]
    have h_fprod : (Fpos_val : ℚ) * ((q' : ℚ) + 2) ≤ 9 * (q' : ℚ) ^ 2 := by
      have hq2 : (q' : ℚ) + 2 ≤ 3 * (q' : ℚ) := by linarith only [hq1]
      have hmul := mul_le_mul hFpos_q hq2 (by positivity) (by positivity)
      linarith only [hmul, show 3 * (q' : ℚ) * (3 * (q' : ℚ)) = 9 * (q' : ℚ) ^ 2 by ring]
    have hm_q : (m : ℚ) ≤ 7 * (q' : ℚ) ^ 2 := by
      have h1' : ((F1 : ℚ) + α + 5) * (q' : ℚ) ≤ 7 * (q' : ℚ) * (q' : ℚ) := by
        have h2' : (F1 : ℚ) + α + 5 ≤ 7 * (q' : ℚ) := by
          linarith only [hF1_k, hk_le_q, hα_le, hq1]
        exact mul_le_mul_of_nonneg_right h2' hq_pos.le
      linarith only [hm_hi, h1',
        show ((F1 : ℚ) + α) * (q' : ℚ) + 5 * (q' : ℚ) = ((F1 : ℚ) + α + 5) * (q' : ℚ) by ring,
        show 7 * (q' : ℚ) * (q' : ℚ) = 7 * (q' : ℚ) ^ 2 by ring]
    linarith only [hm_q, h_fprod, sq_nonneg (q' : ℚ)]
  have h_80 : 80 * (q' : ℚ) ^ 2 ≤ eps / 25 * (k' : ℚ) * (q' : ℚ) ^ 2 := by linarith only [h20q2]
  linarith only [h_f1q, h_qb, h_2FC, h_4q, h_4k, h_m_f, h_80,
    show (0 : ℚ) ≤ eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]

private lemma growing_deficiency_case1_aux (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (φ : ℕ → ℕ) (_hφ : StrictMono φ)
    (l : ∀ n, Fin ((S.q (φ n)) ^ 2 + S.q (φ n) + 2))
    (hl : ∀ n, l n ∈ lowSet (S.G (φ n)) (S.q (φ n)))
    (hk_grow : ∀ M : ℕ, ∃ N : ℕ, ∀ n, N ≤ n →
      (M : ℤ) ≤ deficiency (S.G (φ n)) (S.q (φ n)) (l n))
    (hδ_small : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      (((S.G (φ n)).neighborFinset (l n) ∩ lowSet (S.G (φ n)) (S.q (φ n))).card : ℚ) ≤
        ε * (S.q (φ n) : ℚ))
    (hq_ge_pow : ∀ n, 4 ^ (n + 1) ≤ S.q (φ n))
    (_hk_le_q1 : ∀ n, (deficiency (S.G (φ n)) (S.q (φ n)) (l n)).toNat ≤ S.q (φ n) + 1)
    (ψ : ℕ → ℕ) (hψ_mono : StrictMono ψ)
    (hψ_lim : Filter.Tendsto
      (fun n => ((deficiency (S.G (φ (ψ n))) (S.q (φ (ψ n))) (l (ψ n))).toNat : ℝ) /
        (S.q (φ (ψ n)) : ℝ)) Filter.atTop (nhds 0))
    (h_common : ∀ (n : ℕ),
      let i := φ (ψ n)
      let q' := S.q i
      let G' := S.G i
      let l' := l (ψ n)
      let k' := (deficiency (S.G (φ (ψ n))) (S.q (φ (ψ n))) (l (ψ n))).toNat
      let F1 := k' - 1
      let S_m := posPartners G' q' l' ∩ regSet G' q'
      let S_b := posPartners G' q' l' ∩ lowSet G' q'
      let m := S_m.card
      let b := S_b.card
      let _δ := (G'.neighborFinset l' ∩ lowSet G' q').card
      1 ≤ k' → 100 ≤ q' →
      m ≤ (F1 + 1) * q' + k' + 3 * q' + 2 * C_high ∧
      (m.choose 2 : ℚ) ≥
        ((F1 : ℚ) + 2 * (triCount G' l' : ℚ) / (q' : ℚ)) ^ 2 / 2 * (q' : ℚ) ^ 2 +
        (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
        4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
        4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ)) :
    False := by
  let q : ℕ → ℕ := fun n => S.q (φ n)
  let G : ∀ n, SimpleGraph (Fin ((q n) ^ 2 + q n + 2)) := fun n => S.G (φ n)
  let k : ℕ → ℕ := fun n => (deficiency (G n) (q n) (l n)).toNat
  let ratio : ℕ → ℝ := fun n => (k n : ℝ) / (q n : ℝ)
  -- Choose n large enough so q' is large, k' is large, k'/q' is tiny, δ'/q' is tiny.
  have heps_pos := S.heps_pos
  have heps_lt := S.heps_lt
  -- Use Tendsto for k/q → 0 and hk_grow and hδ_small
  have h_ratio_small : ∃ N1 : ℕ, ∀ n, N1 ≤ n →
      (k (ψ n) : ℚ) / (q (ψ n) : ℚ) ≤ (S.eps / 10000) ^ 4 := by
    have hlim := Metric.tendsto_atTop.mp hψ_lim (((S.eps : ℝ) / 10000) ^ 4) (by positivity)
    obtain ⟨N1, hN1⟩ := hlim
    refine ⟨N1, fun n hn => ?_⟩
    have hdist := hN1 n hn
    have hratio_nn : 0 ≤ ratio (ψ n) := by unfold ratio; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn] at hdist
    have hcast : ratio (ψ n) = (((k (ψ n) : ℚ) / (q (ψ n) : ℚ) : ℚ) : ℝ) := by
      unfold ratio; push_cast; rfl
    rw [hcast] at hdist
    exact_mod_cast hdist.le
  obtain ⟨N1, hN1⟩ := h_ratio_small
  obtain ⟨M_k, hM_k⟩ := exists_nat_gt (100000 * ((C_high : ℚ) + 1) / S.eps)
  obtain ⟨N2, hN2⟩ := hk_grow (max 100000 M_k)
  obtain ⟨N3, hN3⟩ := hδ_small (S.eps / 10000) (by positivity)
  obtain ⟨M_q, hM_q⟩ := exists_nat_gt ((10000 * ((C_high : ℚ) + 100) / S.eps) ^ 2)
  let n := max (max N1 N2) (max N3 M_q)
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn3 : N3 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnM : M_q ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hψ_ge : n ≤ ψ n := hψ_mono.id_le n
  let i := φ (ψ n)
  let q' := S.q i
  let G' := S.G i
  let l' := l (ψ n)
  let k' := k (ψ n)
  let F1 := k' - 1
  let S_m := posPartners G' q' l' ∩ regSet G' q'
  let S_b := posPartners G' q' l' ∩ lowSet G' q'
  let m := S_m.card
  let b := S_b.card
  let δ := (G'.neighborFinset l' ∩ lowSet G' q').card
  have hq_big : (10000 * ((C_high : ℚ) + 100) / S.eps) ^ 2 < (q' : ℚ) := by
    have h4 : n ≤ q' := le_trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hq_ge_pow (ψ n)))
    have hM_q' : (M_q : ℚ) ≤ (q' : ℚ) := by exact_mod_cast le_trans hnM h4
    linarith
  have hq100 : 100 ≤ q' := by
    have h1 : (100 : ℚ) ≤ (q' : ℚ) := by
      have : 100 ≤ 10000 * ((C_high : ℚ) + 100) / S.eps := by
        have : 1 ≤ (10000 : ℚ) := by norm_num
        have hC : 0 ≤ (C_high : ℚ) := Nat.cast_nonneg _
        have : 100 ≤ 10000 * ((C_high : ℚ) + 100) := by linarith
        exact le_trans this (le_div_self (by positivity) heps_pos heps_lt.le)
      nlinarith [sq_nonneg (10000 * ((C_high : ℚ) + 100) / S.eps)]
    exact_mod_cast h1
  have hk_ge : 100000 ≤ k' := by
    have h_grow := hN2 (ψ n) (le_trans hn2 hψ_ge)
    change ((max 100000 M_k : ℕ) : ℤ) ≤ deficiency G' q' l' at h_grow
    have h1 := le_max_left 100000 M_k
    have hk_def : deficiency G' q' l' = (k' : ℤ) :=
      (Int.toNat_of_nonneg (mem_lowSet.mp (hl (ψ n))).le).symm
    omega
  have hk_ge_eps : 100000 * ((C_high : ℚ) + 1) / S.eps < (k' : ℚ) := by
    have h_grow := hN2 (ψ n) (le_trans hn2 hψ_ge)
    change ((max 100000 M_k : ℕ) : ℤ) ≤ deficiency G' q' l' at h_grow
    have hk_def : deficiency G' q' l' = (k' : ℤ) :=
      (Int.toNat_of_nonneg (mem_lowSet.mp (hl (ψ n))).le).symm
    have h1 : M_k ≤ k' := by have := le_max_right 100000 M_k; omega
    have h2 : (M_k : ℚ) ≤ (k' : ℚ) := by exact_mod_cast h1
    linarith only [h2, hM_k]
  have hk_q_small : (k' : ℚ) / (q' : ℚ) ≤ (S.eps / 10000) ^ 4 := hN1 n hn1
  have hδ_le : (δ : ℚ) ≤ S.eps / 10000 * (q' : ℚ) := hN3 (ψ n) (le_trans hn3 hψ_ge)
  have hq_pos : (0 : ℚ) < (q' : ℚ) := by exact_mod_cast (by omega : 0 < q')
  have hk_pos : (0 : ℚ) < (k' : ℚ) := by exact_mod_cast (by omega : 0 < k')
  have hc := h_common n (le_trans (by norm_num : 1 ≤ 100000) hk_ge) hq100
  -- Choose t = Nat.sqrt (Nat.sqrt (k' * q'^3)) + 1
  let t : ℕ := Nat.sqrt (Nat.sqrt (k' * q' ^ 3)) + 1
  have ht_pos : 0 < t := Nat.succ_pos _
  have ht_lo : k' * q' ^ 3 / 4 ≤ t ^ 4 := by
    have h4 : Nat.sqrt (k' * q' ^ 3) < t ^ 2 := by
      have : Nat.sqrt (Nat.sqrt (k' * q' ^ 3)) < t := Nat.lt_succ_self _
      rw [Nat.sqrt_lt'] at this; exact this
    have h5 : k' * q' ^ 3 < (Nat.sqrt (k' * q' ^ 3) + 1) ^ 2 := by
      have := Nat.lt_succ_self (Nat.sqrt (k' * q' ^ 3))
      rw [Nat.sqrt_lt'] at this; exact this
    have h6 : 1 ≤ Nat.sqrt (k' * q' ^ 3) := by
      rw [Nat.le_sqrt]
      exact Nat.mul_pos (by omega) (pow_pos (by omega) 3)
    have h7 : (Nat.sqrt (k' * q' ^ 3) + 1) ^ 2 ≤ 4 * (Nat.sqrt (k' * q' ^ 3)) ^ 2 := by
      nlinarith only [h6]
    have h8 : k' * q' ^ 3 ≤ 4 * t ^ 4 := by
      calc k' * q' ^ 3 ≤ (Nat.sqrt (k' * q' ^ 3) + 1) ^ 2 := h5.le
        _ ≤ 4 * (Nat.sqrt (k' * q' ^ 3)) ^ 2 := h7
        _ ≤ 4 * (t ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h4.le 2)
        _ = 4 * t ^ 4 := by ring
    exact Nat.div_le_of_le_mul h8
  have ht_hi : (t - 1) ^ 4 ≤ k' * q' ^ 3 := by
    have h1 : (t - 1) ^ 2 ≤ Nat.sqrt (k' * q' ^ 3) := by
      change (Nat.sqrt (Nat.sqrt (k' * q' ^ 3))) ^ 2 ≤ _
      rw [sq]; exact Nat.sqrt_le _
    calc (t - 1) ^ 4 = ((t - 1) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (k' * q' ^ 3)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ k' * q' ^ 3 := by rw [sq]; exact Nat.sqrt_le _
  have ht_ge_kq : (k' : ℚ) * (q' : ℚ) ^ 3 / 8 ≤ (t : ℚ) ^ 4 := by
    have hdiv : (k' : ℚ) * (q' : ℚ) ^ 3 / 4 - 1 ≤ ((k' * q' ^ 3 / 4 : ℕ) : ℚ) := by
      have := Nat.lt_div_mul_add (a := k' * q' ^ 3) (b := 4) (by omega)
      have hq3 : (k' : ℚ) * (q' : ℚ) ^ 3 < ((k' * q' ^ 3 / 4 : ℕ) : ℚ) * 4 + 4 := by
        exact_mod_cast this
      linarith only [hq3]
    have hlo_q : ((k' * q' ^ 3 / 4 : ℕ) : ℚ) ≤ (t : ℚ) ^ 4 := by exact_mod_cast ht_lo
    have hk_100k : (100000 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast hk_ge
    have hq_100 : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    have hq3 : (100 : ℚ) ^ 3 ≤ (q' : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq_100 3
    have hbig : (8 : ℚ) ≤ (k' : ℚ) * (q' : ℚ) ^ 3 := by nlinarith only [hk_100k, hq3]
    linarith only [hdiv, hlo_q, hbig]
  have hm_le_2kq : (m : ℚ) ≤ 2 * (k' : ℚ) * (q' : ℚ) := by
    have h1 : (m : ℚ) ≤ ((F1 : ℚ) + 1) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ) :=
      by
      exact_mod_cast hc.1
    have hF1_k : (F1 : ℚ) + 1 = (k' : ℚ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤
      k')
    have hCq : (C_high : ℚ) + 1 ≤ (q' : ℚ) := by
      have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
      let X : ℚ := 10000 * ((C_high : ℚ) + 100) / S.eps
      have h_1 : (C_high : ℚ) + 1 ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      have h_2 : 10000 * ((C_high : ℚ) + 100) ≤ X :=
        le_div_self (by positivity) heps_pos heps_lt.le
      have h_3 : (1 : ℚ) ≤ X := by linarith only [h_1, h_2, hC_nn]
      have hX_sq : X ≤ X ^ 2 := by nlinarith only [h_3]
      have hX_q : X ^ 2 < (q' : ℚ) := hq_big
      linarith only [h_1, h_2, hX_sq, hX_q]
    rw [hF1_k] at h1
    exact hm_le_2kq_aux m k' q' C_high h1 hCq
      (by exact_mod_cast (by omega : 10 ≤ k')) (by exact_mod_cast hq100)
  have hk_q_over_t2 : (k' : ℚ) * (q' : ℚ) / (t : ℚ) ^ 2 ≤ S.eps / 1000 :=
    hk_q_over_t2_aux k' q' t S.eps heps_pos heps_lt hq_pos hk_pos ht_pos hk_q_small ht_ge_kq
  have hm_over_t2 : (m : ℚ) / (t : ℚ) ^ 2 ≤ S.eps / 500 :=
    hm_over_t2_aux m k' q' t S.eps hm_le_2kq hk_q_over_t2
  have ht_over_q : (t : ℚ) / (q' : ℚ) ≤ S.eps / 5000 :=
    ht_over_q_aux k' q' t C_high S.eps heps_pos heps_lt hq_pos ht_pos ht_hi hk_q_small hq_big
  -- Partition V into T_small and T_large
  let T_small := Finset.univ.filter fun v => mv G' q' l' v < t
  let T_large := Finset.univ.filter fun v => t ≤ mv G' q' l' v
  have hpart_V : (Finset.univ : Finset (Fin (q' ^ 2 + q' + 2))) = T_small ∪ T_large := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T_small, T_large]
    exact (iff_true_intro (lt_or_ge (mv G' q' l' v) t)).symm
  have hdisj_V : Disjoint T_small T_large := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_small, T_large] at h1 h2
    exact absurd h1 (not_lt.mpr h2)
  have hm_lt_t2 : (m : ℚ) < (t : ℚ) ^ 2 :=
    hm_lt_t2_aux m t S.eps heps_lt ht_pos hm_over_t2
  have hlarge := large_blocks_total_size (S.ext i).c4free q' l' T_large t ht_pos
    (fun v hv => (Finset.mem_filter.mp hv).2) hm_lt_t2
  have hI_large_bd : ∑ v ∈ T_large, (mv G' q' l' v : ℚ) ≤
      (m : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ) :=
    hI_large_bd_aux m k' q' t S.eps (∑ v ∈ T_large, (mv G' q' l' v : ℚ)) heps_pos heps_lt
      hm_le_2kq hm_over_t2 ht_pos hlarge.1 hm_lt_t2
  have hr_bd : (T_large.card : ℚ) ^ 2 ≤ S.eps / 50 * (k' : ℚ) * (q' : ℚ) := by
    have hsum_ge : (T_large.card : ℚ) * (t : ℚ) ≤ ∑ v ∈ T_large, (mv G' q' l' v : ℚ) := by
      calc (T_large.card : ℚ) * (t : ℚ)
          = ∑ _v ∈ T_large, (t : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T_large, (mv G' q' l' v : ℚ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            exact_mod_cast (Finset.mem_filter.mp hv).2
    exact hr_bd_aux m k' q' t T_large.card S.eps (∑ v ∈ T_large, (mv G' q' l' v : ℚ))
      hk_pos hq_pos ht_pos hm_le_2kq hk_q_over_t2 heps_lt heps_pos hsum_ge hI_large_bd
  have hb_large : ∑ v ∈ T_large, (bv G' q' l' v : ℚ) ≤
      (b : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ) := by
    have h1 : (∑ v ∈ T_large, (bv G' q' l' v : ℚ)) ≤ (b : ℚ) +
        ((T_large.card.choose 2 : ℕ) : ℚ) := by
      exact_mod_cast sum_bv_subset_le (S.ext i).c4free q' l' T_large
    exact hb_large_aux b k' q' T_large.card S.eps (∑ v ∈ T_large, (bv G' q' l' v : ℚ))
      h1 hr_bd
  have hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
    have hb_fpos : b ≤ Fpos G' q' :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (lowSet_card_le_Fpos G' q')
    exact_mod_cast le_trans hb_fpos (hFpos_le i)
  have hbv_small_ge : ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * (S.eps / 100 * (k' : ℚ) * (q' : ℚ) + 10 * (q' : ℚ) +
        5 * (C_high : ℚ) * (q' : ℚ)) ≤
      ∑ v ∈ T_small \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) :=
    hbv_small_ge_aux q' F1 k' b C_high t S.eps l' T_small T_large hpart_V hdisj_V
      (bv_sum_ge q' l') (by exact_mod_cast sum_bv_closedN_le (S.ext i).c4free q' l')
      (hFpos_le i) (hhigh_card i) hb_large hb_le_2qC (by omega) (by omega) hq_big
      heps_pos heps_lt (fun v hv => Dv_ge_F1_of_not_closedN q' hv)
      (fun v hv => (Finset.mem_filter.mp hv).2) (fun v hv => (Finset.mem_filter.mp hv).2)
  let α : ℚ := 2 * (triCount G' l' : ℚ) / (q' : ℚ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ 1 := by
    rw [div_le_one hq_pos]
    have h1 : ∑ w ∈ G'.neighborFinset l', codeg G' l' w ≤ G'.degree l' := by
      calc ∑ w ∈ G'.neighborFinset l', codeg G' l' w
          ≤ ∑ _w ∈ G'.neighborFinset l', 1 := Finset.sum_le_sum fun w hw =>
            (S.ext i).c4free l' w (G'.ne_of_adj (adj_of_mem_nf hw))
        _ = G'.degree l' := by simp [card_neighborFinset_eq_degree]
    have hdeg_q : G'.degree l' ≤ q' := by
      have h2' : (0 : ℤ) < (q' : ℤ) + 1 - (G'.degree l' : ℤ) := mem_lowSet.mp (hl (ψ n))
      omega
    exact_mod_cast (by rw [← two_mul_triCount_eq]; exact le_trans h1 hdeg_q :
      2 * triCount G' l' ≤ q')
  have hTsmall_bd : ∑ v ∈ T_small, ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) +
      S.eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 :=
    case1_Tsmall_bd_aux q' k' F1 b δ C_high t S.eps α (S.ext i).c4free (hmax_deg i)
      (Fintype.card_fin _) (hhigh_card i) (hFpos_le i) (hl (ψ n))
      (Int.toNat_of_nonneg (mem_lowSet.mp (hl (ψ n))).le).symm rfl rfl rfl
      heps_pos heps_lt hq_pos hq100 hk_ge hk_ge_eps hq_big hk_q_small hδ_le ht_over_q
      hb_le_2qC T_small (fun v hv => (Finset.mem_filter.mp hv).2) hbv_small_ge rfl hα_nn hα_le
  have hTlarge_bd : ∑ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((1 - S.eps) * (q' : ℚ) + 2) / 2 *
        ((m : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ)) := by
    have heach : ∀ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ) ≤
        ((1 - S.eps) * (q' : ℚ) + 2) / 2 * (mv G' q' l' v : ℚ) := by
      intro v hv
      have hvt : t ≤ mv G' q' l' v := (Finset.mem_filter.mp hv).2
      have hmv_pos : 0 < mv G' q' l' v := lt_of_lt_of_le ht_pos hvt
      have hbd := mv_add_defPos_le_of_hgamma (S.ext i).c4free (hmax_deg i) S.eps
        (fun u v huv hadj => by
        have := S.hgamma i u v huv hadj
        have h4 : (4 : ℚ) ^ S.k i = (q' : ℚ) := by exact_mod_cast (rfl : 4 ^ S.k i = S.q i)
        rw [h4] at this; exact this)
        (hl (ψ n)) hmv_pos
      rw [choose_two_cast (mv G' q' l' v)]
      have hmv0 : (0 : ℚ) ≤ (mv G' q' l' v : ℚ) := Nat.cast_nonneg _
      have hf0 : (0 : ℚ) ≤ ((deficiency G' q' v).toNat : ℚ) := Nat.cast_nonneg _
      nlinarith only [hbd, hmv0, hf0]
    have hsum : ∑ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ) ≤
        ((1 - S.eps) * (q' : ℚ) + 2) / 2 * ∑ v ∈ T_large, (mv G' q' l' v : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum heach
    have hfac : 0 ≤ ((1 - S.eps) * (q' : ℚ) + 2) / 2 := by
      have : 0 ≤ 1 - S.eps := by linarith only [heps_lt]
      positivity
    exact le_trans hsum (mul_le_mul_of_nonneg_left hI_large_bd hfac)
  have hmiss := missing_reg_pairs_le (S.ext i).c4free q' (Fintype.card_fin _) l'
  have hmiss_q : (m.choose 2 : ℚ) ≤
      (∑ v ∈ T_small, ((mv G' q' l' v).choose 2 : ℚ)) +
      (∑ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ)) +
      ((m : ℚ) + ((Fpos G' q' : ℚ) * ((q' : ℚ) + 2))) / 2 := by
    have h1 : ∑ v : Fin (q' ^ 2 + q' + 2), (mv G' q' l' v).choose 2 =
        (∑ v ∈ T_small, (mv G' q' l' v).choose 2) +
        (∑ v ∈ T_large, (mv G' q' l' v).choose 2) := by
      rw [← Finset.sum_union hdisj_V, ← hpart_V]
    have h2 : (m.choose 2 : ℚ) ≤
        (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ)) +
        ((m : ℚ) + ∑ v ∈ lowSet G' q',
          ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ)) / 2 := by
      have := (Nat.cast_le (α := ℚ)).mpr hmiss
      push_cast at this
      have this' : (m.choose 2 : ℚ) ≤
          (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ)) +
          (((m + ∑ v ∈ lowSet G' q',
            (deficiency G' q' v).toNat * mv G' q' l' v) / 2 : ℕ) : ℚ) := by
        simpa only [m, S_m, G', q', l'] using this
      have hdiv : (((m + ∑ v ∈ lowSet G' q',
          (deficiency G' q' v).toNat * mv G' q' l' v) / 2 : ℕ) : ℚ) ≤
          ((m + ∑ v ∈ lowSet G' q',
            (deficiency G' q' v).toNat * mv G' q' l' v : ℕ) : ℚ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self _ 2
      push_cast at hdiv
      linarith only [this', hdiv]
    have hlow_sum : ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ) ≤
        (Fpos G' q' : ℚ) * ((q' : ℚ) + 2) := by
      calc ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ)
          ≤ ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * ((q' : ℚ) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hmv_deg : mv G' q' l' v ≤ G'.degree v := by
              unfold mv; rw [← card_neighborFinset_eq_degree]
              exact Finset.card_le_card Finset.inter_subset_left
            have hmv_q : (mv G' q' l' v : ℚ) ≤ (q' : ℚ) + 2 := by
              exact_mod_cast le_trans hmv_deg (hmax_deg i v)
            exact mul_le_mul_of_nonneg_left hmv_q (Nat.cast_nonneg _)
        _ = (∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ)) * ((q' : ℚ) + 2) := by
            rw [← Finset.sum_mul]
        _ ≤ (Fpos G' q' : ℚ) * ((q' : ℚ) + 2) := by
            have hle : ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) ≤
              (Fpos G' q' : ℚ) := by
              unfold Fpos; push_cast
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h1_q : ∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ) =
        (∑ v ∈ T_small, ((mv G' q' l' v).choose 2 : ℚ)) +
        (∑ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ)) := by
      exact_mod_cast h1
    linarith only [h1_q, h2, hlow_sum]
  have hC_q : (C_high : ℚ) + 100 ≤ S.eps / 1000 * (q' : ℚ) := by
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    let X : ℚ := 10000 * ((C_high : ℚ) + 100) / S.eps
    have hX1 : (1 : ℚ) ≤ X := by
      have : (1 : ℚ) ≤ 10000 * ((C_high : ℚ) + 100) := by linarith only [hC_nn]
      exact le_trans this (le_div_self (by positivity) heps_pos heps_lt.le)
    have hX2 : X ≤ X ^ 2 := by nlinarith only [hX1]
    have hX_q : X < (q' : ℚ) := lt_of_le_of_lt hX2 hq_big
    have hmul : 10000 * ((C_high : ℚ) + 100) < (q' : ℚ) * S.eps :=
      (div_lt_iff₀ heps_pos).mp hX_q
    rw [mul_comm] at hmul
    linarith only [hmul]
  have hk_q_eps : (k' : ℚ) ≤ S.eps / 10000 * (q' : ℚ) := by
    have h4 : (S.eps / 10000) ^ 4 ≤ S.eps / 10000 := by
      have hle1 : (S.eps / 10000) ^ 3 ≤ 1 :=
        pow_le_one₀ (by positivity) (by linarith only [heps_lt])
      calc (S.eps / 10000) ^ 4 = (S.eps / 10000) * (S.eps / 10000) ^ 3 := by ring
        _ ≤ (S.eps / 10000) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = S.eps / 10000 := mul_one _
    rw [div_le_iff₀ hq_pos] at hk_q_small
    have h_mul := mul_le_mul_of_nonneg_right h4 hq_pos.le
    linarith only [hk_q_small, h_mul]
  have hm_hi : (m : ℚ) ≤ ((F1 : ℚ) + α) * (q' : ℚ) + 5 * (q' : ℚ) := by
    have h1 : (m : ℚ) ≤ ((F1 : ℚ) + 1) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) +
        2 * (C_high : ℚ) := by exact_mod_cast hc.1
    have hC_le : 2 * (C_high : ℚ) ≤ S.eps / 500 * (q' : ℚ) := by linarith only [hC_q]
    have hk_C_le : (k' : ℚ) + 2 * (C_high : ℚ) ≤ (q' : ℚ) := by
      have h1' : S.eps / 10000 + S.eps / 500 ≤ 1 := by linarith only [heps_lt]
      have h2' := mul_le_mul_of_nonneg_right h1' hq_pos.le
      linarith only [hk_q_eps, hC_le, h2',
        show (S.eps / 10000 + S.eps / 500) * (q' : ℚ) =
          S.eps / 10000 * (q' : ℚ) + S.eps / 500 * (q' : ℚ) by ring]
    have hα_q : 0 ≤ α * (q' : ℚ) := mul_nonneg hα_nn hq_pos.le
    linarith only [h1, hk_C_le, hα_q,
      show ((F1 : ℚ) + 1) * (q' : ℚ) = (F1 : ℚ) * (q' : ℚ) + (q' : ℚ) by ring,
      show ((F1 : ℚ) + α) * (q' : ℚ) = (F1 : ℚ) * (q' : ℚ) + α * (q' : ℚ) by ring]
  have hm_lo_q : (m.choose 2 : ℚ) ≥
      ((F1 : ℚ) + α) ^ 2 / 2 * (q' : ℚ) ^ 2 +
      (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) := by
    have h2eq : 2 * (triCount G' l' : ℚ) / (q' : ℚ) = α := rfl
    rw [← h2eq]
    exact hc.2
  have hF1_k : (F1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast (by omega : F1 ≤ k')
  have hF1_eq_k : (F1 : ℚ) + 1 = (k' : ℚ) :=
    by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k')
  have h20q2 : 200 * (q' : ℚ) ^ 2 ≤ S.eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    rw [div_lt_iff₀ heps_pos] at hk_ge_eps
    have hq20 : 0 ≤ (q' : ℚ) ^ 2 := sq_nonneg _
    have h100k : 100000 ≤ S.eps * (k' : ℚ) := by
      have : (100000 : ℚ) ≤ 100000 * ((C_high : ℚ) + 1) := by
        linarith only [Nat.cast_nonneg (α := ℚ) C_high]
      linarith only [hk_ge_eps, this]
    nlinarith only [h100k, hq20]
  have hTlarge_bd_exp : ∑ v ∈ T_large, ((mv G' q' l' v).choose 2 : ℚ) ≤
      (1 - S.eps) / 2 * ((F1 : ℚ) + α) * (q' : ℚ) ^ 2 +
      S.eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
    have hfac0 : 0 ≤ ((1 - S.eps) * (q' : ℚ) + 2) / 2 := by
      have : 0 ≤ (1 - S.eps) * (q' : ℚ) := mul_nonneg (by linarith only [heps_lt]) hq_pos.le
      linarith only [this]
    have hm_sub : (m : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ) ≤
        ((F1 : ℚ) + α) * (q' : ℚ) + 5 * (q' : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ) := by
      linarith only [hm_hi]
    have hmul := mul_le_mul_of_nonneg_left hm_sub hfac0
    have h_5q : (1 - S.eps) / 2 * (5 * (q' : ℚ) ^ 2) ≤ S.eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have h1' : (1 - S.eps) / 2 * (5 * (q' : ℚ) ^ 2) ≤ 5 / 2 * (q' : ℚ) ^ 2 := by
        have : 0 ≤ 5 * (q' : ℚ) ^ 2 := by positivity
        nlinarith only [this, heps_pos]
      linarith only [h1', h20q2, sq_nonneg (q' : ℚ)]
    have h_sk : ((1 - S.eps) * S.eps / 200) * (k' : ℚ) * (q' : ℚ) ^ 2 ≤
        S.eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have : (1 - S.eps) ≤ 1 := by linarith only [heps_pos]
      have hnn : 0 ≤ S.eps / 200 * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
      nlinarith only [this, hnn]
    have h_lin : ((F1 : ℚ) + α + 5 + S.eps / 100 * (k' : ℚ)) * (q' : ℚ) ≤
        S.eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      have hF1_q : (F1 : ℚ) ≤ (q' : ℚ) := by
        have h1' : S.eps / 10000 ≤ 1 := by linarith only [heps_lt]
        have h2' := mul_le_of_le_one_left hq_pos.le h1'
        linarith only [hF1_k, hk_q_eps, h2']
      have hk_q : S.eps / 100 * (k' : ℚ) ≤ (q' : ℚ) := by
        have h1' : S.eps / 10000 ≤ 1 := by linarith only [heps_lt]
        have h2' := mul_le_of_le_one_left hq_pos.le h1'
        have h3' : S.eps / 100 * (k' : ℚ) ≤ (k' : ℚ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [heps_lt])
        linarith only [hk_q_eps, h2', h3']
      have hq1_q : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
      have h_sum : (F1 : ℚ) + α + 5 + S.eps / 100 * (k' : ℚ) ≤ 8 * (q' : ℚ) := by
        linarith only [hF1_q, hα_le, hq1_q, hk_q]
      have hmul2 := mul_le_mul_of_nonneg_right h_sum hq_pos.le
      linarith only [hmul2, h20q2, show 8 * (q' : ℚ) * (q' : ℚ) = 8 * (q' : ℚ) ^ 2 by ring,
        show (0 : ℚ) ≤ S.eps * (k' : ℚ) * (q' : ℚ) ^ 2 by positivity]
    have h_exp : ((1 - S.eps) * (q' : ℚ) + 2) / 2 *
          (((F1 : ℚ) + α) * (q' : ℚ) + 5 * (q' : ℚ) + S.eps / 100 * (k' : ℚ) * (q' : ℚ)) =
        (1 - S.eps) / 2 * ((F1 : ℚ) + α) * (q' : ℚ) ^ 2 +
        (1 - S.eps) / 2 * (5 * (q' : ℚ) ^ 2) +
        ((1 - S.eps) * S.eps / 200) * (k' : ℚ) * (q' : ℚ) ^ 2 +
        ((F1 : ℚ) + α + 5 + S.eps / 100 * (k' : ℚ)) * (q' : ℚ) := by ring
    linarith only [hTlarge_bd, hmul, h_5q, h_sk, h_lin, h_exp]
  have h_alg : ((F1 : ℚ) + α) ^ 2 / 2 - ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) -
      (1 - S.eps) / 2 * ((F1 : ℚ) + α) =
      S.eps / 2 * (F1 : ℚ) + (α ^ 2 - (1 - S.eps) * α) / 2 := by ring
  have h_α_quad : -1 / 8 ≤ (α ^ 2 - (1 - S.eps) * α) / 2 := by
    nlinarith only [sq_nonneg (α - (1 - S.eps) / 2), heps_pos, heps_lt]
  have h_F1_ge : (k' : ℚ) / 2 ≤ (F1 : ℚ) := by
    have h2F1 : k' ≤ 2 * F1 := by omega
    have h2F1_q : (k' : ℚ) ≤ 2 * (F1 : ℚ) := by exact_mod_cast h2F1
    linarith only [h2F1_q]
  have h_err_bd : (F1 : ℚ) ^ 2 * (q' : ℚ) + (q' : ℚ) * (b : ℚ) +
      2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) +
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) +
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) +
      ((m : ℚ) + (Fpos G' q' : ℚ) * ((q' : ℚ) + 2)) / 2 ≤
      S.eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 :=
    case1_err_bd_aux q' k' F1 b C_high m (Fpos G' q') S.eps α heps_pos heps_lt
      (by exact_mod_cast (by omega : 1 ≤ q')) hq_pos hF1_k hα_le hC_q hk_q_eps
      (by exact_mod_cast hFpos_le i) hb_le_2qC hm_hi h20q2
  have h_1_10 : (q' : ℚ) ^ 2 / 8 + S.eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 +
      S.eps / 10 * (k' : ℚ) * (q' : ℚ) ^ 2 + S.eps / 50 * (k' : ℚ) * (q' : ℚ) ^ 2 <
      S.eps / 2 * (F1 : ℚ) * (q' : ℚ) ^ 2 := by
    have h_q2_le : (q' : ℚ) ^ 2 / 8 ≤ S.eps / 100 * (k' : ℚ) * (q' : ℚ) ^ 2 := by
      linarith only [h20q2, sq_nonneg (q' : ℚ)]
    have h_eps_k : 0 < S.eps * (k' : ℚ) * (q' : ℚ) ^ 2 := by positivity
    have h_mul : S.eps / 2 * (k' : ℚ) / 2 * (q' : ℚ) ^ 2 ≤ S.eps / 2 * (F1 : ℚ) * (q' : ℚ) ^ 2 := by
      rw [show S.eps / 2 * (k' : ℚ) / 2 = S.eps / 2 * ((k' : ℚ) / 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_F1_ge (by positivity)) (sq_nonneg _)
    linarith only [h_q2_le, h_eps_k, h_mul,
      show S.eps / 2 * (k' : ℚ) / 2 * (q' : ℚ) ^ 2 = S.eps / 4 * (k' : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h_F1_k_1 : (F1 : ℚ) * (q' : ℚ) * (k' : ℚ) ≥ 0 := by positivity
  have h_q2_alg : (q' : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2 -
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) -
      (1 - S.eps) / 2 * ((F1 : ℚ) + α)) =
      S.eps / 2 * (F1 : ℚ) * (q' : ℚ) ^ 2 + (α ^ 2 - (1 - S.eps) * α) / 2 * (q' : ℚ) ^ 2 := by
    rw [h_alg]; ring
  have h_α_q2 : -(q' : ℚ) ^ 2 / 8 ≤ (α ^ 2 - (1 - S.eps) * α) / 2 * (q' : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_α_quad (sq_nonneg (q' : ℚ))
    linarith only [this]
  have h_qb_le : -((F1 : ℚ) * (q' : ℚ) * (b : ℚ)) - (-((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ))) =
      -((q' : ℚ) * (b : ℚ)) := by ring
  linarith only [hm_lo_q, hmiss_q, hTsmall_bd, hTlarge_bd_exp, h_q2_alg, h_α_q2, h_err_bd, h_1_10,
    h_F1_k_1, h_qb_le,
    show (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) =
      (F1 : ℚ) * (q' : ℚ) * (k' : ℚ) + (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) -
      (F1 : ℚ) * (q' : ℚ) * (b : ℚ) - 2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) by ring]

private lemma case2_hsum_nh_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {q' k' b δ : ℕ}
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    (eps : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hgamma : ∀ u v : V, u ≠ v → ¬ G'.Adj u v → eps * (q' : ℚ) ≤ (N4 (addEdge G' u v) : ℚ))
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_def : deficiency G' q' l' = (k' : ℤ))
    (hb_eq : b = (posPartners G' q' l' ∩ lowSet G' q').card)
    (hδ_eq : (G'.neighborFinset l' ∩ lowSet G' q').card = δ)
    (hq_pos : 0 < (q' : ℚ)) :
    ∑ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      (∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ)) -
      (∑ v ∈ Finset.univ \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ)) +
      ((b.choose 2 : ℕ) : ℚ) +
      ((k' : ℚ) + 1) * (∑ v : V, RL G' q' l' v) +
      (∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2) / 2 +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 * (∑ v : V, RN G' q' l' v) := by
  have heach : ∀ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((Dv G' q' l' v).choose 2 : ℚ) - ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) +
      ((bv G' q' l' v).choose 2 : ℚ) + ((k' : ℚ) + 1) * RL G' q' l' v +
      (RL G' q' l' v) ^ 2 / 2 +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 * RN G' q' l' v := by
    intro v hv
    rw [mem_sdiff] at hv
    have hbd := mv_choose_two_le hfree hmax hl' hv.2
    have hk_toNat : (deficiency G' q' l').toNat = k' := by
      rw [hk_def]; exact Int.toNat_natCast k'
    rw [hk_toNat] at hbd
    have hRL0 : 0 ≤ RL G' q' l' v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRN0 : 0 ≤ RN G' q' l' v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRL_sq : RL G' q' l' v * (RL G' q' l' v - 1) / 2 ≤ (RL G' q' l' v) ^ 2 / 2 := by
      nlinarith only [hRL0]
    have hEv_bd : Ev G' q' l' v ≤
        ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 * RN G' q' l' v := by
      unfold Ev
      split_ifs with hle
      · have h1me : 0 ≤ 1 - eps := by linarith only [heps_lt]
        have hfac : 0 ≤ ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 :=
          div_nonneg
            (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h1me hq_pos.le)
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num))
            (by norm_num)
        exact mul_nonneg hfac hRN0
      · have hlt : ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) + RL G' q' l' v <
            (mv G' q' l' v : ℚ) := lt_of_not_ge hle
        have hmv_pos : 0 < mv G' q' l' v := by
          have hnn : 0 ≤ ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) + RL G' q' l' v :=
            add_nonneg (Nat.cast_nonneg _) hRL0
          have : (0 : ℚ) < (mv G' q' l' v : ℚ) := lt_of_le_of_lt hnn hlt
          exact_mod_cast this
        have hmv_bd := mv_add_defPos_le_of_hgamma hfree hmax eps hgamma hl' hmv_pos
        have hmv_q : (mv G' q' l' v : ℚ) ≤ (1 - eps) * (q' : ℚ) + 2 := by
          linarith only [hmv_bd, Nat.cast_nonneg (α := ℚ) (deficiency G' q' v).toNat]
        have hk1_c2 : 1 ≤ k' := by
          have h := mem_lowSet.mp hl'
          omega
        have hDv_le : Dv G' q' l' v ≤ k' + 1 := by
          unfold Dv
          rw [hk_toNat]
          split_ifs
          · omega
          · have h1 : chiInd G' q' l' v ≤ 1 := by simp [chiInd]; split_ifs <;> omega
            have h2 : etaInd G' q' l' v ≤ 1 := by simp [etaInd]; split_ifs <;> omega
            omega
        have hs_le : ((Dv G' q' l' v - bv G' q' l' v : ℕ) : ℚ) ≤ (k' : ℚ) + 1 := by
          exact_mod_cast le_trans (Nat.sub_le _ _) hDv_le
        have hRL_le_δ : RL G' q' l' v ≤ (δ : ℚ) := by
          unfold RL
          calc ∑ w ∈ G'.neighborFinset l' ∩ lowSet G' q', max 0 (ZMat G' q' w v)
              ≤ ∑ _w ∈ G'.neighborFinset l' ∩ lowSet G' q', (1 : ℚ) := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hw_low : w ∈ lowSet G' q' := (mem_inter.mp hw).2
                have hle1 := posPartners_low_le_one hfree hmax hw_low v
                exact max_le (by norm_num) hle1
            _ = (δ : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hδ_eq]
        nlinarith only [hmv_q, hs_le, hRL_le_δ, hRN0, hlt, heps_pos, heps_lt,
          Nat.cast_nonneg (α := ℚ) q', Nat.cast_nonneg (α := ℚ) k',
          Nat.cast_nonneg (α := ℚ) δ]
    linarith only [hbd, hRL_sq, hEv_bd]
  calc ∑ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)
      ≤ ∑ v ∈ Finset.univ \ highSet G' q',
          (((Dv G' q' l' v).choose 2 : ℚ) -
            ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) +
          ((bv G' q' l' v).choose 2 : ℚ) + ((k' : ℚ) + 1) * RL G' q' l' v +
          (RL G' q' l' v) ^ 2 / 2 +
          ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 * RN G' q' l' v) :=
        Finset.sum_le_sum heach
    _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_div]
        have h1 : ∑ v ∈ Finset.univ \ highSet G' q', ((Dv G' q' l' v).choose 2 : ℚ) ≤
            ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        have h2 : ∑ v ∈ Finset.univ \ highSet G' q', ((bv G' q' l' v).choose 2 : ℚ) ≤
            ((b.choose 2 : ℕ) : ℚ) := by
          have hle1 : ∑ v ∈ Finset.univ \ highSet G' q', (bv G' q' l' v).choose 2 ≤
              ∑ v : V, (bv G' q' l' v).choose 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
          rw [hb_eq]
          exact_mod_cast le_trans hle1 (sum_bv_choose_two_le hfree q' l')
        have h3 : ∑ v ∈ Finset.univ \ highSet G' q', RL G' q' l' v ≤
            ∑ v : V, RL G' q' l' v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
        have h4 : ∑ v ∈ Finset.univ \ highSet G' q', RN G' q' l' v ≤
            ∑ v : V, RN G' q' l' v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
        have hk0 : 0 ≤ (k' : ℚ) + 1 := by positivity
        have hfac0 : 0 ≤ ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 := by
          have : 0 ≤ 1 - eps := by linarith only [heps_lt]
          positivity
        linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hk0,
          mul_le_mul_of_nonneg_left h4 hfac0]

private lemma case2_hDv_q_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {q' k' F1 C_high δ : ℕ}
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    (hcard : Fintype.card V = q' ^ 2 + q' + 2)
    (hhigh : (highSet G' q').card ≤ C_high) (hFpos : Fpos G' q' ≤ 2 * q' + C_high)
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_def : deficiency G' q' l' = (k' : ℤ))
    (hF1_eq : k' - 1 = F1) (hk_ge2 : 2 ≤ k')
    (hδ_eq : (G'.neighborFinset l' ∩ lowSet G' q').card = δ)
    (eps κ_q α : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq100 : 100 ≤ q') (hq_pos : 0 < (q' : ℚ))
    (hq_big : 100000 * ((C_high : ℚ) + 100) / (eps * κ_q) < (q' : ℚ))
    (hk_hi : (k' : ℚ) ≤ 5 / 8 * (q' : ℚ) + 1)
    (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hα_def : α = 2 * (triCount G' l' : ℚ) / (q' : ℚ))
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 1) :
    ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 + eps * κ_q / 500 * (q' : ℚ) ^ 3 := by
  have hDv_sum := sum_Dv_choose_two_le q' hmax hcard hl'
  have hk_toNat : (deficiency G' q' l').toNat = k' := by
    rw [hk_def]; exact Int.toNat_natCast k'
  rw [hk_toNat, hF1_eq, hδ_eq] at hDv_sum
  have h1_q : ∑ v : V, ((Dv G' q' l' v).choose 2 : ℚ) ≤
      (((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1.choose 2 : ℕ) : ℚ)) +
      (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) +
        2 * (triCount G' l' : ℚ) * ((q' : ℚ) + 2)) +
      (k' : ℚ) * ((δ : ℚ) * (q' : ℚ)) := by exact_mod_cast hDv_sum
  rw [choose_two_cast F1] at h1_q
  have hPl_hi : ((posPartners G' q' l').card : ℚ) ≤
      (F1 : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ) := by
    have hPl := (posPartners_low_card_bounds hfree q' hmax hcard hl').2
    have hF1_eq' : deficiency G' q' l' - 1 = (F1 : ℤ) := by omega
    have hcf_le : cf G' q' l' ≤ (2 * q' + C_high : ℤ) :=
      le_trans (cf_le_cfPos G' q' l')
        (by exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos)
    have h2tri : 2 * triCount G' l' ≤ q' := by
      rw [← two_mul_triCount_eq]
      have h1 : ∑ w ∈ G'.neighborFinset l', codeg G' l' w ≤ G'.degree l' := by
        calc ∑ w ∈ G'.neighborFinset l', codeg G' l' w
            ≤ ∑ _w ∈ G'.neighborFinset l', 1 := Finset.sum_le_sum fun w hw =>
              hfree l' w (G'.ne_of_adj (adj_of_mem_nf hw))
          _ = G'.degree l' := by simp [card_neighborFinset_eq_degree]
      have h2 := mem_lowSet.mp hl'
      unfold deficiency at h2
      omega
    rw [hF1_eq', hk_def] at hPl
    have hhigh_z : ((highSet G' q').card : ℤ) ≤ (C_high : ℤ) := by exact_mod_cast hhigh
    have hPl_z : ((posPartners G' q' l').card : ℤ) ≤
        (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + 3 * (q' : ℤ) + 2 * (C_high : ℤ) := by omega
    exact_mod_cast hPl_z
  have hq_ne : (q' : ℚ) ≠ 0 := hq_pos.ne'
  have h2tri_eq : 2 * (triCount G' l' : ℚ) = α * (q' : ℚ) := by rw [hα_def]; field_simp
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    linarith only [hk_hi, hq100_q]
  have hF1_k : (F1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast (by omega : F1 ≤ k')
  have hC_q_eps : ((C_high : ℚ) + 100) ≤ eps * κ_q / 100000 * (q' : ℚ) := by
    rw [div_lt_iff₀ (by positivity)] at hq_big
    linarith only [hq_big]
  have hC_q_eps2 : (C_high : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) := by
    linarith only [hC_q_eps]
  have hq1 : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
  have hF1_q2 : (F1 : ℚ) ≤ (q' : ℚ) := by linarith only [hF1_k, hk_le_q]
  have hF1_nn : (0 : ℚ) ≤ (F1 : ℚ) := Nat.cast_nonneg _
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hq_nn : (0 : ℚ) ≤ (q' : ℚ) := hq_pos.le
  have h1_sub : (((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2)) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) * (q' : ℚ) ^ 2 + (k' : ℚ) ^ 3 / 2 := by
    have hF1_ge1 : (0 : ℚ) ≤ (F1 : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (F1 : ℤ) - 1)
    have h1 := mul_le_mul_of_nonneg_left hF1_k hF1_ge1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (k' : ℚ) / 2)
    have hF1_m1_k : (F1 : ℚ) - 1 ≤ (k' : ℚ) := by linarith only [hF1_k]
    have h3 := mul_le_mul_of_nonneg_right hF1_m1_k (by positivity : 0 ≤ (k' : ℚ) * ((k' : ℚ) / 2))
    linarith only [h2, h3,
      show ((q' : ℚ) ^ 2 + (k' : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) =
        ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) * (q' : ℚ) ^ 2 +
        (F1 : ℚ) * ((F1 : ℚ) - 1) * ((k' : ℚ) / 2) by ring,
      show ((F1 : ℚ) - 1) * (k' : ℚ) * ((k' : ℚ) / 2) =
        ((F1 : ℚ) - 1) * ((k' : ℚ) * ((k' : ℚ) / 2)) by ring,
      show (k' : ℚ) ^ 3 / 2 = (k' : ℚ) * ((k' : ℚ) * ((k' : ℚ) / 2)) by ring]
  have h2_sub : (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) +
        α * (q' : ℚ) * ((q' : ℚ) + 2)) ≤
      (F1 : ℚ) * α * (q' : ℚ) ^ 2 + (F1 : ℚ) ^ 2 * (q' : ℚ) +
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h_term1 : (F1 : ℚ) * ((posPartners G' q' l').card : ℚ) ≤
        (F1 : ℚ) ^ 2 * (q' : ℚ) + (F1 : ℚ) * (k' : ℚ) + 3 * (F1 : ℚ) * (q' : ℚ) +
        2 * (F1 : ℚ) * (C_high : ℚ) := by
      nlinarith only [hPl_hi, hF1_nn]
    have h_Fk : (F1 : ℚ) * (k' : ℚ) ≤ (q' : ℚ) ^ 2 := by
      nlinarith only [hF1_q2, hk_le_q, hF1_nn, hk_nn]
    have h_FC : 2 * (F1 : ℚ) * (C_high : ℚ) ≤ eps * κ_q / 50000 * (q' : ℚ) ^ 2 := by
      nlinarith only [hF1_q2, hC_q_eps2, hF1_nn, Nat.cast_nonneg (α := ℚ) C_high, hq_nn]
    have h_F1q_eps : 6 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 2000 * (q' : ℚ) ^ 3 := by
      have h_sk : eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
      have hq_eps : (12000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by
        have hC0 : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
        nlinarith only [hC_q_eps, hC0]
      nlinarith only [hq_eps, sq_nonneg (q' : ℚ)]
    have h_F1q_le : (F1 : ℚ) * (q' : ℚ) ≤ (q' : ℚ) ^ 2 := by
      nlinarith only [hF1_q2, hF1_nn, hq_nn]
    have h_F1αq_le : 2 * (F1 : ℚ) * α * (q' : ℚ) ≤ 2 * (q' : ℚ) ^ 2 := by
      have h1 : (F1 : ℚ) * α ≤ (q' : ℚ) * 1 := mul_le_mul hF1_q2 hα_le hα_nn hq_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (q' : ℚ))
      linarith only [h2]
    have h_ekq3_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    have h_ekq2_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 2 := by positivity
    have h_q2_eps2 : eps * κ_q / 50000 * (q' : ℚ) ^ 2 ≤
        eps * κ_q / 50000 * (q' : ℚ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hq1 (sq_nonneg (q' : ℚ))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ eps * κ_q / 50000)
      linarith only [h2]
    linarith only [h_term1, h_Fk, h_FC, h_F1q_eps, h_F1q_le, h_F1αq_le, h_ekq3_nn, h_ekq2_nn,
      h_q2_eps2,
      show (F1 : ℚ) * (((posPartners G' q' l').card : ℚ) + α * (q' : ℚ) * ((q' : ℚ) + 2)) =
        (F1 : ℚ) * ((posPartners G' q' l').card : ℚ) + (F1 : ℚ) * α * (q' : ℚ) ^ 2 +
        2 * (F1 : ℚ) * α * (q' : ℚ) by ring]
  have h3_sub : (k' : ℚ) * ((δ : ℚ) * (q' : ℚ)) ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h_ek : 0 ≤ eps * κ_q := mul_nonneg heps_pos.le hκ_q_pos.le
    have h_δq : (δ : ℚ) * (q' : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ) ^ 2 := by
      nlinarith only [hδ_le, hq_nn]
    have h_kdq : (k' : ℚ) * ((δ : ℚ) * (q' : ℚ)) ≤
        (q' : ℚ) * (eps * κ_q / 10000 * (q' : ℚ) ^ 2) :=
      mul_le_mul hk_le_q h_δq (mul_nonneg (Nat.cast_nonneg _) hq_nn) hq_nn
    have h_q3_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    linarith only [h_kdq, h_q3_nn,
      show (q' : ℚ) * (eps * κ_q / 10000 * (q' : ℚ) ^ 2) = eps * κ_q / 10000 * (q' : ℚ) ^ 3 by ring]
  rw [h2tri_eq] at h1_q
  nlinarith only [h1_q, h1_sub, h2_sub, h3_sub]

private lemma case2_hbv_nh_ge_aux {q' F1 b C_high : ℕ}
    {G' : SimpleGraph (Fin (q' ^ 2 + q' + 2))} [DecidableRel G'.Adj]
    (hfree : C4Free G')
    (hhigh : (highSet G' q').card ≤ C_high) (hFpos : Fpos G' q' ≤ 2 * q' + C_high)
    {l' : Fin (q' ^ 2 + q' + 2)} (hb_def : (posPartners G' q' l' ∩ lowSet G' q').card = b)
    (hF1_ge1 : 1 ≤ F1)
    (hDv_ge : ∀ v ∉ insert l' (G'.neighborFinset l'), F1 ≤ Dv G' q' l' v)
    (hC_q : (C_high : ℚ) ≤ (q' : ℚ)) :
    ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * ((3 * (C_high : ℚ) + 10) * ((q' : ℚ) + (C_high : ℚ))) ≤
      ∑ v ∈ Finset.univ \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) := by
  let Nl := insert l' (G'.neighborFinset l')
  have hbv_all := bv_sum_ge (G := G') q' l'
  have hbv_Nl : ∑ v ∈ Nl, (bv G' q' l' v : ℚ) ≤ 2 * (b : ℚ) := by
    rw [← hb_def]
    exact_mod_cast sum_bv_closedN_le hfree q' l'
  have hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
    have hb_fpos : b ≤ Fpos G' q' := by
      rw [← hb_def]
      exact le_trans (Finset.card_le_card Finset.inter_subset_right) (lowSet_card_le_Fpos G' q')
    exact_mod_cast le_trans hb_fpos hFpos
  have hpart2 : Finset.univ \ highSet G' q' =
      ((Finset.univ \ highSet G' q') \ Nl) ∪ ((Finset.univ \ highSet G' q') ∩ Nl) := by
    ext v; simp; tauto
  have hdisj2 : Disjoint ((Finset.univ \ highSet G' q') \ Nl)
      ((Finset.univ \ highSet G' q') ∩ Nl) := by
    rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; exact h1.2 h2.2
  rw [hpart2, Finset.sum_union hdisj2]
  have hbv_sub : ∑ v ∈ (Finset.univ \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ) ≥
      (q' : ℚ) * (b : ℚ) - (3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ)) := by
    have hsum2 : ∑ v ∈ Finset.univ \ highSet G' q', (bv G' q' l' v : ℚ) =
        (∑ v ∈ (Finset.univ \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ)) +
        (∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ)) := by
      rw [← Finset.sum_union hdisj2, ← hpart2]
    have hNl_sub : ∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ) ≤
        ∑ v ∈ Nl, (bv G' q' l' v : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => Nat.cast_nonneg _
    have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
      exact_mod_cast hFpos
    have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have hCb_bd : (C_high : ℚ) * (b : ℚ) ≤ 2 * (C_high : ℚ) * (q' : ℚ) + (C_high : ℚ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hb_le_2qC (Nat.cast_nonneg (α := ℚ) C_high)
      linarith only [h1]
    have hC_sq : (C_high : ℚ) ^ 2 ≤ (C_high : ℚ) * (q' : ℚ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hC_q (Nat.cast_nonneg _)
    have hhigh_b : ((highSet G' q').card : ℚ) * (b : ℚ) ≤ (C_high : ℚ) * (b : ℚ) :=
      mul_le_mul_of_nonneg_right hhigh_q (Nat.cast_nonneg _)
    have hC_sq_nn : 0 ≤ (C_high : ℚ) ^ 2 := sq_nonneg _
    have hCq_nn : 0 ≤ (C_high : ℚ) * (q' : ℚ) :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hC_q)
    have hq_nn : 0 ≤ (q' : ℚ) := le_trans (Nat.cast_nonneg _) hC_q
    rw [hb_def] at hbv_all
    linarith only [hbv_all, hsum2, hNl_sub, hbv_Nl, hhigh_b, hCb_bd, hC_sq, hFpos_q, hb_le_2qC,
      Nat.cast_nonneg (α := ℚ) b, Nat.cast_nonneg (α := ℚ) C_high, hC_sq_nn, hCq_nn, hq_nn,
      show ((q' : ℚ) + 1 - ((highSet G' q').card : ℚ)) * (b : ℚ) =
        (q' : ℚ) * (b : ℚ) + (b : ℚ) - ((highSet G' q').card : ℚ) * (b : ℚ) by ring,
      show (3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ)) =
        3 * (C_high : ℚ) * (q' : ℚ) + 3 * (C_high : ℚ) ^ 2 +
        6 * (q' : ℚ) + 6 * (C_high : ℚ) by ring]
  have h_out : ∑ v ∈ (Finset.univ \ highSet G' q') \ Nl,
        ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) ≥
      ((F1 : ℚ) - 1) * ∑ v ∈ (Finset.univ \ highSet G' q') \ Nl, (bv G' q' l' v : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv_not : v ∉ Nl := (Finset.mem_sdiff.mp hv).2
    have hDv := hDv_ge v hv_not
    have hDv_q : (F1 : ℚ) - 1 ≤ (Dv G' q' l' v : ℚ) - 1 := by
      have : (F1 : ℚ) ≤ (Dv G' q' l' v : ℚ) := by exact_mod_cast hDv
      linarith
    exact mul_le_mul_of_nonneg_right hDv_q (Nat.cast_nonneg _)
  have h_in : ∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl,
        ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) ≥ - (2 * (b : ℚ)) := by
    have h1 : ∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl, (-(bv G' q' l' v : ℚ)) ≤
        ∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl,
          ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hDv0 : (0 : ℚ) ≤ (Dv G' q' l' v : ℚ) := Nat.cast_nonneg _
      have hbv0 : (0 : ℚ) ≤ (bv G' q' l' v : ℚ) := Nat.cast_nonneg _
      nlinarith only [hDv0, hbv0]
    have h2 : ∑ v ∈ (Finset.univ \ highSet G' q') ∩ Nl, (bv G' q' l' v : ℚ) ≤
        ∑ v ∈ Nl, (bv G' q' l' v : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => Nat.cast_nonneg _
    linarith only [h1, h2, hbv_Nl,
      Finset.sum_neg_distrib (s := (Finset.univ \ highSet G' q') ∩ Nl)
        (f := fun v => (bv G' q' l' v : ℚ))]
  have hF1_ge1_q : (0 : ℚ) ≤ (F1 : ℚ) - 1 := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ (F1 : ℤ) - 1)
  have hmul := mul_le_mul_of_nonneg_left hbv_sub hF1_ge1_q
  have hF1_qC_nn : 0 ≤ (F1 : ℚ) * (4 * ((q' : ℚ) + (C_high : ℚ))) := by positivity
  have h_diff_nn : 0 ≤ (3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ)) -
      (4 * (q' : ℚ) + 2 * (C_high : ℚ)) := by
    have h1 : 0 ≤ 2 * (q' : ℚ) + 4 * (C_high : ℚ) +
        3 * (C_high : ℚ) * ((q' : ℚ) + (C_high : ℚ)) := by
      have hq_nn : 0 ≤ (q' : ℚ) := le_trans (Nat.cast_nonneg _) hC_q
      positivity
    linarith only [h1]
  linarith only [hmul, h_out, h_in, hb_le_2qC, hF1_qC_nn, h_diff_nn,
    show ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ) -
          (3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ))) - 2 * (b : ℚ) =
      ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
        (F1 : ℚ) * ((3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ))) +
        (3 * (C_high : ℚ) + 6) * ((q' : ℚ) + (C_high : ℚ)) - 2 * (b : ℚ) by ring]

private lemma case2_contradiction_aux (q' k' F1 b δ C_high m cfPos_val : ℕ) (eps κ_q α : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq100 : 100 ≤ q') (hq_pos : 0 < (q' : ℚ))
    (hk_lo : κ_q * (q' : ℚ) ≤ (k' : ℚ)) (hk_hi : (k' : ℚ) ≤ 5 / 8 * (q' : ℚ) + 1)
    (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hF1_eq_k : (F1 : ℚ) + 1 = (k' : ℚ))
    (hC_q_eps : ((C_high : ℚ) + 100) ≤ eps * κ_q / 100000 * (q' : ℚ))
    (hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hm_lo_q : (m.choose 2 : ℚ) ≥
      ((F1 : ℚ) + α) ^ 2 / 2 * (q' : ℚ) ^ 2 +
      (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos_val : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ))
    (h_rhs_bd : (m.choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 +
      (F1 : ℚ) * (q' : ℚ) * (cfPos_val : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      eps * κ_q / 50 * (q' : ℚ) ^ 3) :
    False := by
  have hgap : (k' : ℚ) * ((q' : ℚ) ^ 2 - ((q' : ℚ) - (k' : ℚ)) * ((1 - eps) * (q' : ℚ) +
    (k' : ℚ))) ≥
      (k' : ℚ) ^ 3 + eps * κ_q / 4 * (q' : ℚ) ^ 3 := by
    have h_alg : (q' : ℚ) ^ 2 - ((q' : ℚ) - (k' : ℚ)) * ((1 - eps) * (q' : ℚ) + (k' : ℚ)) =
        (k' : ℚ) ^ 2 + eps * (q' : ℚ) * ((q' : ℚ) - (k' : ℚ)) := by ring
    rw [h_alg]
    have hqk : (q' : ℚ) / 4 ≤ (q' : ℚ) - (k' : ℚ) := by
      have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
      linarith only [hk_hi, hq100_q]
    have h1 : eps * (q' : ℚ) * ((q' : ℚ) / 4) ≤ eps * (q' : ℚ) * ((q' : ℚ) - (k' : ℚ)) :=
      mul_le_mul_of_nonneg_left hqk (by positivity)
    have h2 : (κ_q * (q' : ℚ)) * (eps * (q' : ℚ) * ((q' : ℚ) / 4)) ≤
        (k' : ℚ) * (eps * (q' : ℚ) * ((q' : ℚ) - (k' : ℚ))) :=
      mul_le_mul hk_lo h1 (by positivity) (Nat.cast_nonneg _)
    nlinarith only [h2]
  have h_alg2 : ((F1 : ℚ) + α) ^ 2 / 2 * (q' : ℚ) ^ 2 -
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 =
      (F1 : ℚ) / 2 * (q' : ℚ) ^ 2 + α ^ 2 / 2 * (q' : ℚ) ^ 2 := by ring
  have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
    have h_sk : eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
    nlinarith only [hC_q_eps, h_sk, hq_pos.le]
  have hq1 : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
  have hq_eps_inv : (1 : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) / 100 := by
    have hC0 : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    linarith only [hC_q_eps, hC0]
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    linarith only [hk_hi, hq100_q]
  have h_gap_term : ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) -
      (F1 : ℚ) / 2 * (q' : ℚ) ^ 2 ≤
      -(k' : ℚ) ^ 3 / 2 - eps * κ_q / 10 * (q' : ℚ) ^ 3 := by
    have h_main : ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * ((k' : ℚ) * ((q' : ℚ) - (k' : ℚ))) -
        (k' : ℚ) / 2 * (q' : ℚ) ^ 2 ≤ -(k' : ℚ) ^ 3 / 2 - eps * κ_q / 8 * (q' : ℚ) ^ 3 := by
      linarith only [hgap,
        show ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * ((k' : ℚ) * ((q' : ℚ) - (k' : ℚ))) -
            (k' : ℚ) / 2 * (q' : ℚ) ^ 2 =
          -((k' : ℚ) * ((q' : ℚ) ^ 2 - ((q' : ℚ) - (k' : ℚ)) * ((1 - eps) * (q' : ℚ) +
            (k' : ℚ)))) / 2 by ring]
    have h_extra1 : (((δ : ℚ) + 3) / 2 * ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
        ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * (k' : ℚ)) ≤
        eps * κ_q / 100 * (q' : ℚ) ^ 3 := by
      have h_qk1 : (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) ≤ 2 * (q' : ℚ) ^ 2 := by
        nlinarith only [hk_le_q, hq1, Nat.cast_nonneg (α := ℚ) k']
      have h_δ3 : (δ : ℚ) + 3 ≤ eps * κ_q / 500 * (q' : ℚ) := by
        have h_3 : (3 : ℚ) ≤ eps * κ_q / 1000 * (q' : ℚ) := by nlinarith only [hq_eps_inv]
        linarith only [hδ_le, h_3]
      have h_lin : ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * (k' : ℚ) ≤ (q' : ℚ) ^ 2 := by
        have h_fac : ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 ≤ (q' : ℚ) := by
          have h1 : 0 ≤ eps * (q' : ℚ) := mul_nonneg heps_pos.le hq_pos.le
          linarith only [hk_le_q, h1]
        have h1 := mul_le_mul h_fac hk_le_q (Nat.cast_nonneg (α := ℚ) k') hq_pos.le
        linarith only [h1, show (q' : ℚ) * (q' : ℚ) = (q' : ℚ) ^ 2 by ring]
      have h_q2_eps : (q' : ℚ) ^ 2 ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
        have h_1e7 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
        have h1 := mul_le_mul_of_nonneg_right h_1e7 (sq_nonneg (q' : ℚ))
        have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
        linarith only [h1, h_nn]
      nlinarith only [h_qk1, h_δ3, h_lin, h_q2_eps, Nat.cast_nonneg (α := ℚ) δ, hq_pos.le]
    have h_q2_eps2 : (q' : ℚ) ^ 2 / 2 ≤ eps * κ_q / 100 * (q' : ℚ) ^ 3 := by
      have h_1e7 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
      have h1 := mul_le_mul_of_nonneg_right h_1e7 (sq_nonneg (q' : ℚ))
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
      linarith only [h1, h_nn]
    have h_skq_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    have h_zero : ((k' : ℚ) - 1 - (F1 : ℚ)) / 2 * (q' : ℚ) ^ 2 = 0 := by
      rw [← hF1_eq_k]; ring
    linarith only [h_main, h_extra1, h_q2_eps2, h_zero, h_skq_nn,
      show ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
          ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) -
        (F1 : ℚ) / 2 * (q' : ℚ) ^ 2 =
        (((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * ((k' : ℚ) * ((q' : ℚ) - (k' : ℚ))) -
          (k' : ℚ) / 2 * (q' : ℚ) ^ 2) +
        (((δ : ℚ) + 3) / 2 * ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
          ((1 - eps) * (q' : ℚ) + (k' : ℚ)) / 2 * (k' : ℚ)) +
        (q' : ℚ) ^ 2 / 2 + ((k' : ℚ) - 1 - (F1 : ℚ)) / 2 * (q' : ℚ) ^ 2 by ring]
  have h_f1_cancel : (F1 : ℚ) ^ 2 * (q' : ℚ) ≤ (F1 : ℚ) * (q' : ℚ) * (k' : ℚ) := by
    have hF1_le_k : (F1 : ℚ) ≤ (k' : ℚ) := by linarith only [hF1_eq_k]
    have h1 := mul_le_mul_of_nonneg_left hF1_le_k (Nat.cast_nonneg (α := ℚ) F1)
    have h2 := mul_le_mul_of_nonneg_right h1 hq_pos.le
    linarith only [h2]
  have h_rem_err : (q' : ℚ) * (b : ℚ) +
      2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) +
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) +
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) ≤
      eps * κ_q / 50 * (q' : ℚ) ^ 3 := by
    have h_q2_eps : 60 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 100 * (q' : ℚ) ^ 3 := by
      have h_1e7 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
      have h1 := mul_le_mul_of_nonneg_right h_1e7 (sq_nonneg (q' : ℚ))
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
      linarith only [h1, h_nn]
    have h_qb : (q' : ℚ) * (b : ℚ) ≤ 3 * (q' : ℚ) ^ 2 := by
      nlinarith only [hb_le_2qC, hC_q, hq_pos.le]
    have h_2FC : 2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) ≤
        eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
      have hF1_q : (F1 : ℚ) ≤ (q' : ℚ) := by linarith only [hF1_eq_k, hk_le_q]
      have hC_eps : (C_high : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) := by linarith only [hC_q_eps]
      have h1 := mul_le_mul_of_nonneg_right hF1_q hq_pos.le
      have h2 := mul_le_mul h1 hC_eps (Nat.cast_nonneg (α := ℚ) C_high)
        (mul_nonneg hq_pos.le hq_pos.le)
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
      linarith only [h2, h_nn]
    have h_4q : 4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) ≤ 24 * (q' : ℚ) ^ 2 := by
      nlinarith only [hC_q, hq1, hq_pos.le]
    have h_4k : 4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) ≤ 24 * (q' : ℚ) ^ 2 := by
      nlinarith only [hk_le_q, hC_q, hq1, hq_pos.le]
    nlinarith only [h_q2_eps, h_qb, h_2FC, h_4q, h_4k, heps_pos, hκ_q_pos, hq_pos.le]
  have h_α2_nn : 0 ≤ α ^ 2 / 2 * (q' : ℚ) ^ 2 := by positivity
  have h_skq_pos : 0 < eps * κ_q * (q' : ℚ) ^ 3 := by positivity
  linarith only [hm_lo_q, h_rhs_bd, h_alg2, h_gap_term, h_f1_cancel, h_rem_err,
    h_α2_nn, h_skq_pos,
    show (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos_val : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) =
      (F1 : ℚ) * (q' : ℚ) * (k' : ℚ) + (F1 : ℚ) * (q' : ℚ) * (cfPos_val : ℚ) -
        ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
        (q' : ℚ) * (b : ℚ) - 2 * (F1 : ℚ) * (q' : ℚ) * (C_high : ℚ) by ring]

private lemma case2_rlsq_term_aux
    (q' k' δ C_high cf_val F_val : ℕ) (rlsq_sum rl_sum eps κ_q : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq1 : (1 : ℚ) ≤ (q' : ℚ)) (hq_pos : 0 < (q' : ℚ))
    (hC_q : (C_high : ℚ) ≤ (q' : ℚ)) (hk_le_q : (k' : ℚ) ≤ (q' : ℚ))
    (hcf_q : (cf_val : ℚ) ≤ 3 * (q' : ℚ)) (hFpos_q : (F_val : ℚ) ≤ 3 * (q' : ℚ))
    (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hq_eps_inv : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ))
    (hRL_sum : rl_sum ≤ (q' : ℚ) * (cf_val : ℚ) + (k' : ℚ) * (δ : ℚ) +
      (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ))
    (hRL_sq : rlsq_sum ≤ rl_sum + 2 * (δ : ℚ) ^ 2 + (cf_val : ℚ) ^ 2 +
      2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (F_val : ℚ))) :
    rlsq_sum / 2 ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hδ_nn : (0 : ℚ) ≤ (δ : ℚ) := Nat.cast_nonneg _
  have h_sk : eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
  have hδ_q : (δ : ℚ) ≤ (q' : ℚ) := by nlinarith only [hδ_le, h_sk, hq_pos.le]
  have hRL_q2 : rl_sum ≤ 11 * (q' : ℚ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcf_q hq_pos.le
    have h2 := mul_le_mul hk_le_q hδ_q hδ_nn hq_pos.le
    have h3 := mul_le_mul hδ_q hC_q hC_nn hq_pos.le
    have hq_sq : (q' : ℚ) ≤ (q' : ℚ) ^ 2 := le_self_pow₀ hq1 (by norm_num : 2 ≠ 0)
    linarith only [hRL_sum, h1, h2, h3, hC_q, hq_sq]
  have hcf_sq : (cf_val : ℚ) ^ 2 ≤ 9 * (q' : ℚ) ^ 2 :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcf_q 2) (by ring_nf; rfl)
  have hδ2 : 2 * (δ : ℚ) ^ 2 ≤ 2 * (q' : ℚ) ^ 2 := by nlinarith only [hδ_q, hδ_nn, hq_pos.le]
  have hkδ_f : (k' : ℚ) * (δ : ℚ) + (F_val : ℚ) ≤ 4 * (q' : ℚ) ^ 2 := by
    have h1 := mul_le_mul hk_le_q hδ_q hδ_nn hq_pos.le
    have hq_sq : (q' : ℚ) ≤ (q' : ℚ) ^ 2 := le_self_pow₀ hq1 (by norm_num : 2 ≠ 0)
    linarith only [h1, hFpos_q, hq_sq]
  have h_22 : 22 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    nlinarith only [hq_eps_inv, sq_nonneg (q' : ℚ)]
  have h_8q3 : 2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (F_val : ℚ)) ≤
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h1 : 2 * (δ : ℚ) ≤ eps * κ_q / 5000 * (q' : ℚ) := by linarith only [hδ_le]
    have h_nn1 : 0 ≤ 4 * (q' : ℚ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h2a : 2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (F_val : ℚ)) ≤
        2 * (δ : ℚ) * (4 * (q' : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_left hkδ_f (mul_nonneg (by norm_num) hδ_nn)
    have h2b : 2 * (δ : ℚ) * (4 * (q' : ℚ) ^ 2) ≤
        eps * κ_q / 5000 * (q' : ℚ) * (4 * (q' : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 h_nn1
    have h2c : eps * κ_q / 5000 * (q' : ℚ) * (4 * (q' : ℚ) ^ 2) =
        4 * (eps * κ_q / 5000) * (q' : ℚ) ^ 3 := by ring
    have h3 : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 :=
      mul_nonneg (mul_nonneg heps_pos.le hκ_q_pos.le) (pow_nonneg hq_pos.le 3)
    have h2d : 4 * (eps * κ_q / 5000) * (q' : ℚ) ^ 3 ≤
        eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by linarith only [h3]
    exact le_trans h2a (le_trans h2b (le_trans h2c.le h2d))
  linarith only [hRL_sq, hRL_q2, hδ2, hcf_sq, h_22, h_8q3]

private lemma case2_bv_err_aux
    (q' F1 C_high : ℕ) (eps κ_q : ℚ)
    (heps_pos : 0 < eps) (hκ_q_pos : 0 < κ_q) (hq_pos : 0 < (q' : ℚ))
    (hF1_q : (F1 : ℚ) ≤ (q' : ℚ)) (hC_q : (C_high : ℚ) ≤ (q' : ℚ))
    (hC_q_eps : (C_high : ℚ) + 100 ≤ eps * κ_q / 100000 * (q' : ℚ)) :
    (F1 : ℚ) * ((3 * (C_high : ℚ) + 10) * ((q' : ℚ) + (C_high : ℚ))) ≤
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
  have hC_eps : (C_high : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) := by linarith only [hC_q_eps]
  have h_10 : 10 ≤ eps * κ_q / 100000 * (q' : ℚ) := by
    have : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    linarith only [hC_q_eps, this]
  have h3C10 : 3 * (C_high : ℚ) + 10 ≤ 4 * (eps * κ_q / 100000 * (q' : ℚ)) := by
    linarith only [hC_eps, h_10]
  have hqC : (q' : ℚ) + (C_high : ℚ) ≤ 2 * (q' : ℚ) := by linarith only [hC_q]
  have h1 := mul_le_mul h3C10 hqC (by positivity) (by positivity)
  have h2 := mul_le_mul hF1_q h1 (by positivity) (by positivity)
  have h3 : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
  linarith only [h2, h3, show (q' : ℚ) * (4 * (eps * κ_q / 100000 * (q' : ℚ)) * (2 * (q' : ℚ))) =
    8 * (eps * κ_q / 100000) * (q' : ℚ) ^ 3 by ring]

private lemma case2_rn_term_aux
    (q' k' δ C_high : ℕ) (rn_sum eps κ_q : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq_pos : 0 < (q' : ℚ)) (h3_q : (3 : ℚ) ≤ (q' : ℚ))
    (hk_le_q : (k' : ℚ) ≤ (q' : ℚ)) (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hC_q_eps : (C_high : ℚ) + 100 ≤ eps * κ_q / 100000 * (q' : ℚ))
    (hq_eps_inv : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ))
    (hRN_sum : rn_sum ≤ (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) +
      5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) :
    ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 * rn_sum ≤
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
  have hfac0 : 0 ≤ ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 := by
    have : 0 ≤ 1 - eps := by linarith only [heps_lt]
    positivity
  have hfac_hi : ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 ≤ 2 * (q' : ℚ) := by
    have hδ_le_q : (δ : ℚ) ≤ (q' : ℚ) := by
      have h_sk : eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
      have h_2q : eps * κ_q * (q' : ℚ) ≤ 2 * (q' : ℚ) :=
        mul_le_mul_of_nonneg_right h_sk hq_pos.le
      linarith only [hδ_le, h_2q]
    have h1 : 0 ≤ eps * (q' : ℚ) := mul_nonneg heps_pos.le hq_pos.le
    linarith only [hk_le_q, hδ_le_q, h3_q, h1]
  have h_err : 2 * (q' : ℚ) * (5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) ≤
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h_10q2 : 10 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 2000 * (q' : ℚ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hq_eps_inv (sq_nonneg (q' : ℚ))
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
      linarith only [h1, h_nn,
        show eps * κ_q * (q' : ℚ) * (q' : ℚ) ^ 2 = eps * κ_q * (q' : ℚ) ^ 3 by ring]
    have hC_eps : (C_high : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) := by linarith only [hC_q_eps]
    have h_8Cq2 : 8 * (C_high : ℚ) * (q' : ℚ) ^ 2 ≤ eps * κ_q / 12500 * (q' : ℚ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hC_eps (sq_nonneg (q' : ℚ))
      linarith only [h1,
        show 8 * (eps * κ_q / 100000 * (q' : ℚ)) * (q' : ℚ) ^ 2 =
          eps * κ_q / 12500 * (q' : ℚ) ^ 3 by ring]
    have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    linarith only [h_10q2, h_8Cq2, h_nn,
      show 2 * (q' : ℚ) * (5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) =
        10 * (q' : ℚ) ^ 2 + 8 * (C_high : ℚ) * (q' : ℚ) ^ 2 by ring]
  have h1 := mul_le_mul_of_nonneg_left hRN_sum hfac0
  have h2 := mul_le_mul_of_nonneg_right hfac_hi
    (by positivity : 0 ≤ 5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ))
  linarith only [h1, h2, h_err,
    show ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) + 5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) =
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        (5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ)) by ring]

private lemma case2_finish_aux
    (q' k' F1 b δ C_high m cfPos_val Fpos_val : ℕ) (eps κ_q α sum_V high_bd : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq100 : 100 ≤ q') (hq_pos : 0 < (q' : ℚ))
    (hk_lo : κ_q * (q' : ℚ) ≤ (k' : ℚ)) (hk_hi : (k' : ℚ) ≤ 5 / 8 * (q' : ℚ) + 1)
    (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hF1_eq_k : (F1 : ℚ) + 1 = (k' : ℚ))
    (hC_q_eps : (C_high : ℚ) + 100 ≤ eps * κ_q / 100000 * (q' : ℚ))
    (hFpos_q : (Fpos_val : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ))
    (hC_q : (C_high : ℚ) ≤ (q' : ℚ)) (hq1 : (1 : ℚ) ≤ (q' : ℚ))
    (hq_eps_inv : (1 : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) / 100)
    (hk_le_q : (k' : ℚ) ≤ (q' : ℚ))
    (hm_hi : (m : ℚ) ≤ ((k' : ℚ) + 4) * (q' : ℚ) + (C_high : ℚ))
    (hm_lo_q : (m.choose 2 : ℚ) ≥
      ((F1 : ℚ) + α) ^ 2 / 2 * (q' : ℚ) ^ 2 +
      (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos_val : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ))
    (hmiss_q : (m.choose 2 : ℚ) ≤ sum_V + ((m : ℚ) + (Fpos_val : ℚ) * ((q' : ℚ) + 2)) / 2)
    (hsum_V : sum_V ≤
      (((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
        (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 +
        (F1 : ℚ) * (q' : ℚ) * (cfPos_val : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
        ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
          ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
        eps * κ_q / 100 * (q' : ℚ) ^ 3) + high_bd)
    (hhigh_bd : high_bd ≤ (C_high : ℚ) * ((q' : ℚ) + 2) ^ 2) :
    False := by
  have h_rhs_bd : (m.choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 +
      (F1 : ℚ) * (q' : ℚ) * (cfPos_val : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      eps * κ_q / 50 * (q' : ℚ) ^ 3 := by
    have h_high_err : (C_high : ℚ) * ((q' : ℚ) + 2) ^ 2 ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
      have h_q2 : ((q' : ℚ) + 2) ^ 2 ≤ 9 * (q' : ℚ) ^ 2 := by nlinarith only [hq1]
      nlinarith only [hC_q_eps, h_q2, Nat.cast_nonneg (α := ℚ) C_high, hq_pos.le]
    have h_m_err : ((m : ℚ) + (Fpos_val : ℚ) * ((q' : ℚ) + 2)) / 2 ≤
        eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
      have h_mf : (m : ℚ) + (Fpos_val : ℚ) * ((q' : ℚ) + 2) ≤ 20 * (q' : ℚ) ^ 2 := by
        have hm5 : (m : ℚ) ≤ (q' : ℚ) ^ 2 + 5 * (q' : ℚ) := by
          have h1 := mul_le_mul_of_nonneg_right
            (by linarith only [hk_le_q] : (k' : ℚ) + 4 ≤ (q' : ℚ) + 4) hq_pos.le
          linarith only [hm_hi, h1, hC_q,
            show ((q' : ℚ) + 4) * (q' : ℚ) = (q' : ℚ) ^ 2 + 4 * (q' : ℚ) by ring]
        have hm5' : (m : ℚ) ≤ 6 * (q' : ℚ) ^ 2 := by
          have h := le_self_pow₀ hq1 (by norm_num : 2 ≠ 0)
          linarith only [hm5, h]
        have hF3 : (Fpos_val : ℚ) ≤ 3 * (q' : ℚ) := by linarith only [hFpos_q, hC_q]
        have hq3 : (q' : ℚ) + 2 ≤ 3 * (q' : ℚ) := by linarith only [hq1]
        have hFq := mul_le_mul hF3 hq3 (by positivity) (by positivity)
        linarith only [hm5', hFq, show 3 * (q' : ℚ) * (3 * (q' : ℚ)) = 9 * (q' : ℚ) ^ 2 by ring]
      have h_20 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
      have h1 := mul_le_mul_of_nonneg_right h_20 (sq_nonneg (q' : ℚ))
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 :=
        mul_nonneg (mul_nonneg heps_pos.le hκ_q_pos.le) (pow_nonneg hq_pos.le 3)
      linarith only [h_mf, h1, h_nn,
        show eps * κ_q * (q' : ℚ) * (q' : ℚ) ^ 2 = eps * κ_q * (q' : ℚ) ^ 3 by ring]
    have h_skq_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    linarith only [hmiss_q, hsum_V, hhigh_bd, h_high_err, h_m_err, h_skq_nn]
  exact case2_contradiction_aux q' k' F1 b δ C_high m cfPos_val eps κ_q α
    heps_pos heps_lt hκ_q_pos hκ2_q hq100 hq_pos hk_lo hk_hi hδ_le hF1_eq_k hC_q_eps hb_le_2qC
    hm_lo_q h_rhs_bd

private lemma case2_nh_bd_aux
    {V : Type*} [Fintype V] [DecidableEq V] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (q' k' F1 b δ C_high : ℕ) (eps κ_q α : ℚ)
    (hfree : C4Free G') (hmax : ∀ v, G'.degree v ≤ q' + 2)
    (hcard : Fintype.card V = q' ^ 2 + q' + 2)
    (hhigh : (highSet G' q').card ≤ C_high) (hFpos : Fpos G' q' ≤ 2 * q' + C_high)
    (hγ : ∀ u v : V, u ≠ v → ¬G'.Adj u v → eps * (q' : ℚ) ≤ (N4 (addEdge G' u v) : ℚ))
    {l' : V} (hl' : l' ∈ lowSet G' q')
    (hk_def : deficiency G' q' l' = (k' : ℤ)) (hk_toNat : (deficiency G' q' l').toNat = k')
    (hF1_eq : k' - 1 = F1)
    (hδ_eq : (G'.neighborFinset l' ∩ lowSet G' q').card = δ)
    (hb_eq : b = (posPartners G' q' l' ∩ lowSet G' q').card)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hκ_q_pos : 0 < κ_q) (hκ2_q : κ_q ≤ 2)
    (hq100 : 100 ≤ q') (hq_pos : 0 < (q' : ℚ))
    (hk_ge10 : 10 ≤ k') (hk_hi : (k' : ℚ) ≤ 5 / 8 * (q' : ℚ) + 1)
    (hq_big : 100000 * ((C_high : ℚ) + 100) / (eps * κ_q) < (q' : ℚ))
    (hδ_le : (δ : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ))
    (hbv_nh_ge : ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * ((3 * (C_high : ℚ) + 10) * ((q' : ℚ) + (C_high : ℚ))) ≤
      ∑ v ∈ Finset.univ \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ))
    (hα_def : α = 2 * (triCount G' l' : ℚ) / (q' : ℚ)) (hα_nn : 0 ≤ α) (hα_le : α ≤ 1) :
    ∑ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 +
      (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      eps * κ_q / 100 * (q' : ℚ) ^ 3 := by
  have hsum_nh := case2_hsum_nh_aux hfree hmax eps heps_pos heps_lt hγ hl'
    hk_def hb_eq hδ_eq hq_pos
  have hDv_q := case2_hDv_q_aux hfree hmax hcard hhigh hFpos hl' hk_def hF1_eq
    (le_trans (by norm_num : 2 ≤ 10) hk_ge10) hδ_eq eps κ_q α heps_pos heps_lt hκ_q_pos
    hκ2_q hq100 hq_pos hq_big hk_hi hδ_le hα_def hα_nn hα_le
  have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
    have h_sk : eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
    have h_2q : eps * κ_q * (q' : ℚ) ≤ 2 * (q' : ℚ) :=
      mul_le_mul_of_nonneg_right h_sk hq_pos.le
    have hq_big' : 100000 * ((C_high : ℚ) + 100) < (q' : ℚ) * (eps * κ_q) :=
      (div_lt_iff₀ (by positivity)).mp hq_big
    rw [mul_comm] at hq_big'
    linarith only [hq_big', h_2q, Nat.cast_nonneg (α := ℚ) C_high]
  have hRL_sum : ∑ v : V, RL G' q' l' v ≤
      (q' : ℚ) * (cfPos G' q' l' : ℚ) + (k' : ℚ) * (δ : ℚ) +
      (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) := by
    have h1 := sum_RL_le hfree q' hmax hcard l'
    rw [hk_toNat, hδ_eq] at h1
    have hcf_q : (cfPos G' q' l' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
      exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos
    have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
    have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have h_hd : (δ : ℚ) * ((highSet G' q').card : ℚ) ≤ (δ : ℚ) * (C_high : ℚ) :=
      mul_le_mul_of_nonneg_left hhigh_q (Nat.cast_nonneg _)
    linarith only [h1, hcf_q, hFpos_q, h_hd]
  have hRL_sq : ∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2 ≤
      (∑ v : V, RL G' q' l' v) + 2 * (δ : ℚ) ^ 2 +
      (cfPos G' q' l' : ℚ) ^ 2 +
      2 * (δ : ℚ) * ((k' : ℚ) * (δ : ℚ) + (Fpos G' q' : ℚ)) := by
    have h := sum_RL_sq_le hfree q' hmax hcard l'
    rwa [hk_toNat, hδ_eq] at h
  have hRN_sum : ∑ v : V, RN G' q' l' v ≤
      (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) +
      5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ) := by
    have h1 := sum_RN_le hfree q' hmax hcard hl'
    rw [hk_toNat] at h1
    have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
    have hhigh_q : ((highSet G' q').card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have h3f : 3 + (Fpos G' q' : ℚ) ≤ 4 * (q' : ℚ) := by
      have h3_q : (3 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 3 ≤ q')
      linarith only [hFpos_q, h3_q, hC_q]
    have hhi : ((highSet G' q').card : ℚ) * (3 + (Fpos G' q' : ℚ)) ≤
        4 * (C_high : ℚ) * (q' : ℚ) := by
      have h := mul_le_mul hhigh_q h3f (by positivity) (Nat.cast_nonneg _)
      linarith only [h, show (C_high : ℚ) * (4 * (q' : ℚ)) = 4 * (C_high : ℚ) * (q' : ℚ) by ring]
    have h1_q : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
    have h_rem : (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) + ((q' : ℚ) + 1) +
        (Fpos G' q' : ℚ) + ((highSet G' q').card : ℚ) * (3 + (Fpos G' q' : ℚ)) ≤
        (k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ)) + 5 * (q' : ℚ) + 4 * (C_high : ℚ) * (q' : ℚ) := by
      linarith only [hFpos_q, hC_q, hhi, h1_q]
    exact le_trans h1 h_rem
  have hb_choose : ((b.choose 2 : ℕ) : ℚ) ≤ 5 * (q' : ℚ) ^ 2 := by
    rw [choose_two_cast b, hb_eq]
    have hb_fpos : (posPartners G' q' l' ∩ lowSet G' q').card ≤ Fpos G' q' :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (lowSet_card_le_Fpos G' q')
    have hb_q : ((posPartners G' q' l' ∩ lowSet G' q').card : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
      exact_mod_cast le_trans hb_fpos hFpos
    nlinarith only [hb_q, hC_q, Nat.cast_nonneg (α := ℚ) (posPartners G' q' l' ∩ lowSet G' q').card,
      hq_pos.le]
  have hC_q_eps : ((C_high : ℚ) + 100) ≤ eps * κ_q / 100000 * (q' : ℚ) := by
    rw [div_lt_iff₀ (by positivity)] at hq_big
    linarith only [hq_big]
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    linarith only [hk_hi, hq100_q]
  have hq_eps_inv : (1 : ℚ) ≤ eps * κ_q / 100000 * (q' : ℚ) / 100 := by
    have hC0 : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    linarith only [hC_q_eps, hC0]
  have hq1 : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
  have hk_nn : (0 : ℚ) ≤ (k' : ℚ) := Nat.cast_nonneg _
  have hδ_nn : (0 : ℚ) ≤ (δ : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have h_k1 : (k' : ℚ) + 1 ≤ 2 * (q' : ℚ) := by linarith only [hk_le_q, hq1]
  have h_kRL_term : ((k' : ℚ) + 1) * (∑ v : V, RL G' q' l' v) ≤
      (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) + eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hRL_sum (by positivity : 0 ≤ (k' : ℚ) + 1)
    have hk_F1_2 : (k' : ℚ) + 1 = (F1 : ℚ) + 2 := by
      have : (F1 : ℚ) + 1 = (k' : ℚ) := by
        rw [← hF1_eq]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k')
      linarith only [this]
    have hcf_bd : 2 * (q' : ℚ) * (cfPos G' q' l' : ℚ) ≤ 6 * (q' : ℚ) ^ 2 := by
      have hcf_q : (cfPos G' q' l' : ℚ) ≤ 3 * (q' : ℚ) := by
        have h1 : (cfPos G' q' l' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
          exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos
        linarith only [h1, hC_q]
      have := mul_le_mul_of_nonneg_left hcf_q (by positivity : 0 ≤ 2 * (q' : ℚ))
      linarith only [this, show 2 * (q' : ℚ) * (3 * (q' : ℚ)) = 6 * (q' : ℚ) ^ 2 by ring]
    have h_6q2 : 6 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 10000 * (q' : ℚ) ^ 3 := by
      nlinarith only [hq_eps_inv, sq_nonneg (q' : ℚ)]
    have h_kkδ : ((k' : ℚ) + 1) * ((k' : ℚ) * (δ : ℚ)) ≤
        eps * κ_q / 5000 * (q' : ℚ) ^ 3 := by
      have h2 : (k' : ℚ) * (δ : ℚ) ≤ (q' : ℚ) * (eps * κ_q / 10000 * (q' : ℚ)) :=
        mul_le_mul hk_le_q hδ_le hδ_nn hq_pos.le
      have h3 := mul_le_mul h_k1 h2 (mul_nonneg hk_nn hδ_nn) (by positivity)
      linarith only [h3,
        show 2 * (q' : ℚ) * ((q' : ℚ) * (eps * κ_q / 10000 * (q' : ℚ))) =
          eps * κ_q / 5000 * (q' : ℚ) ^ 3 by ring]
    have h_krem : ((k' : ℚ) + 1) * ((δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) ≤
        eps * κ_q / 2500 * (q' : ℚ) ^ 3 := by
      have hδC : (δ : ℚ) * (C_high : ℚ) ≤ (eps * κ_q / 10000 * (q' : ℚ)) * (q' : ℚ) :=
        mul_le_mul hδ_le hC_q hC_nn (by positivity)
      have h6q_eps : 6 * (q' : ℚ) ≤ eps * κ_q / 10000 * (q' : ℚ) ^ 2 := by
        have h_1e7 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
        have h_6e4 : (60000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [h_1e7]
        have h1'' := mul_le_mul_of_nonneg_right h_6e4 hq_pos.le
        linarith only [h1'', show eps * κ_q * (q' : ℚ) * (q' : ℚ) =
          eps * κ_q * (q' : ℚ) ^ 2 by ring]
      have h_tot_1 : (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) ≤
          eps * κ_q / 5000 * (q' : ℚ) ^ 2 := by
        have h1' : (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ) ≤
            eps * κ_q / 10000 * (q' : ℚ) ^ 2 + 6 * (q' : ℚ) := by
          linarith only [hδC, hC_q, show eps * κ_q / 10000 * (q' : ℚ) * (q' : ℚ) =
            eps * κ_q / 10000 * (q' : ℚ) ^ 2 by ring]
        linarith only [h1', h6q_eps]
      have hmul2 := mul_le_mul h_k1 h_tot_1 (by positivity) (by positivity)
      linarith only [hmul2,
        show 2 * (q' : ℚ) * (eps * κ_q / 5000 * (q' : ℚ) ^ 2) =
          eps * κ_q / 2500 * (q' : ℚ) ^ 3 by ring]
    have h_skq_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 := by positivity
    have h_zero : ((k' : ℚ) + 1 - (F1 : ℚ) - 2) * ((q' : ℚ) * (cfPos G' q' l' : ℚ)) = 0 := by
      rw [hk_F1_2]; ring
    linarith only [hmul, hcf_bd, h_6q2, h_kkδ, h_krem, h_skq_nn, h_zero,
      show ((k' : ℚ) + 1) * ((q' : ℚ) * (cfPos G' q' l' : ℚ) + (k' : ℚ) * (δ : ℚ) +
          (δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) =
        (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) +
        2 * (q' : ℚ) * (cfPos G' q' l' : ℚ) +
        ((k' : ℚ) + 1) * ((k' : ℚ) * (δ : ℚ)) +
        ((k' : ℚ) + 1) * ((δ : ℚ) * (C_high : ℚ) + 4 * (q' : ℚ) + 2 * (C_high : ℚ)) +
        ((k' : ℚ) + 1 - (F1 : ℚ) - 2) * ((q' : ℚ) * (cfPos G' q' l' : ℚ)) by ring]
  have h_rlsq_term : (∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2) / 2 ≤
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have hcf_q : (cfPos G' q' l' : ℚ) ≤ 3 * (q' : ℚ) := by
      have h1 : (cfPos G' q' l' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
        exact_mod_cast le_trans (cfPos_le_Fpos q' l') hFpos
      linarith only [h1, hC_q]
    have hFpos_q : (Fpos G' q' : ℚ) ≤ 3 * (q' : ℚ) := by
      have h1 : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
      linarith only [h1, hC_q]
    exact case2_rlsq_term_aux q' k' δ C_high (cfPos G' q' l') (Fpos G' q')
      (∑ v ∈ Finset.univ \ highSet G' q', (RL G' q' l' v) ^ 2)
      (∑ v : V, RL G' q' l' v) eps κ_q heps_pos heps_lt hκ_q_pos hκ2_q
      hq1 hq_pos hC_q hk_le_q hcf_q hFpos_q hδ_le (by linarith only [hq_eps_inv]) hRL_sum hRL_sq
  have h_rn_term : ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        (∑ v : V, RN G' q' l' v) ≤
      ((1 - eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h3_q : (3 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 3 ≤ q')
    exact case2_rn_term_aux q' k' δ C_high (∑ v : V, RN G' q' l' v)
      eps κ_q heps_pos heps_lt hκ_q_pos hκ2_q hq_pos h3_q hk_le_q hδ_le hC_q_eps
      (by linarith only [hq_eps_inv]) hRN_sum
  have h_b_term : ((b.choose 2 : ℕ) : ℚ) ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have h_1e7 : (10000000 : ℚ) ≤ eps * κ_q * (q' : ℚ) := by linarith only [hq_eps_inv]
    have h_5000 : 5 * (q' : ℚ) ^ 2 ≤ eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right h_1e7 (sq_nonneg (q' : ℚ))
      have h_nn : 0 ≤ eps * κ_q * (q' : ℚ) ^ 3 :=
        mul_nonneg (mul_nonneg heps_pos.le hκ_q_pos.le) (pow_nonneg hq_pos.le 3)
      linarith only [h1, h_nn,
        show eps * κ_q * (q' : ℚ) * (q' : ℚ) ^ 2 = eps * κ_q * (q' : ℚ) ^ 3 by ring]
    linarith only [hb_choose, h_5000]
  have h_bv_err : (F1 : ℚ) * ((3 * (C_high : ℚ) + 10) * ((q' : ℚ) + (C_high : ℚ))) ≤
      eps * κ_q / 1000 * (q' : ℚ) ^ 3 := by
    have hF1_q : (F1 : ℚ) ≤ (q' : ℚ) := by
      have : F1 ≤ k' := by rw [← hF1_eq]; exact Nat.sub_le _ _
      linarith only [hk_le_q, (by exact_mod_cast this : (F1 : ℚ) ≤ (k' : ℚ))]
    exact case2_bv_err_aux q' F1 C_high eps κ_q heps_pos hκ_q_pos hq_pos hF1_q hC_q hC_q_eps
  linarith only [hsum_nh, hDv_q, hbv_nh_ge, h_bv_err, h_kRL_term, h_rlsq_term, h_rn_term,
    h_b_term]

private lemma growing_deficiency_case2_aux (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (l : ∀ n, Fin ((S.q (φ n)) ^ 2 + S.q (φ n) + 2))
    (hl : ∀ n, l n ∈ lowSet (S.G (φ n)) (S.q (φ n)))
    (hδ_small : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      (((S.G (φ n)).neighborFinset (l n) ∩ lowSet (S.G (φ n)) (S.q (φ n))).card : ℚ) ≤
        ε * (S.q (φ n) : ℚ))
    (hq_ge_pow : ∀ n, 4 ^ (n + 1) ≤ S.q (φ n))
    (_hk_le_q1 : ∀ n, (deficiency (S.G (φ n)) (S.q (φ n)) (l n)).toNat ≤ S.q (φ n) + 1)
    (κ : ℝ) (hκ_mem : κ ∈ Set.Icc (0 : ℝ) 2) (hκ0 : κ ≠ 0)
    (ψ : ℕ → ℕ) (hψ_mono : StrictMono ψ)
    (hψ_lim : Filter.Tendsto
      (fun n => ((deficiency (S.G (φ (ψ n))) (S.q (φ (ψ n))) (l (ψ n))).toNat : ℝ) /
        (S.q (φ (ψ n)) : ℝ)) Filter.atTop (nhds κ))
    (h_common : ∀ (n : ℕ),
      let i := φ (ψ n)
      let q' := S.q i
      let G' := S.G i
      let l' := l (ψ n)
      let k' := (deficiency (S.G (φ (ψ n))) (S.q (φ (ψ n))) (l (ψ n))).toNat
      let F1 := k' - 1
      let S_m := posPartners G' q' l' ∩ regSet G' q'
      let S_b := posPartners G' q' l' ∩ lowSet G' q'
      let m := S_m.card
      let b := S_b.card
      let _δ := (G'.neighborFinset l' ∩ lowSet G' q').card
      1 ≤ k' → 100 ≤ q' →
      m ≤ (F1 + 1) * q' + k' + 3 * q' + 2 * C_high ∧
      (m.choose 2 : ℚ) ≥
        ((F1 : ℚ) + 2 * (triCount G' l' : ℚ) / (q' : ℚ)) ^ 2 / 2 * (q' : ℚ) ^ 2 +
        (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
        4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
        4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ)) :
    False := by
  let q : ℕ → ℕ := fun n => S.q (φ n)
  let G : ∀ n, SimpleGraph (Fin ((q n) ^ 2 + q n + 2)) := fun n => S.G (φ n)
  let k : ℕ → ℕ := fun n => (deficiency (G n) (q n) (l n)).toNat
  have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_mem.1 (Ne.symm hκ0)
  have heps_pos := S.heps_pos
  have heps_lt := S.heps_lt
  obtain ⟨I_deg, hI_deg⟩ := hmin_deg (1 / 8) (by norm_num)
  obtain ⟨κ_q, hκ_q_pos_r, hκ_q_lt⟩ := exists_rat_btwn hκ_pos
  have hκ_q_pos : (0 : ℚ) < κ_q := by exact_mod_cast hκ_q_pos_r
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, ∀ n, N1 ≤ n → κ_q ≤ (k (ψ n) : ℚ) / (q (ψ n) : ℚ) := by
    have hlim := Metric.tendsto_atTop.mp hψ_lim (κ - (κ_q : ℝ)) (sub_pos.mpr hκ_q_lt)
    obtain ⟨N1, hN1⟩ := hlim
    refine ⟨N1, fun n hn => ?_⟩
    have hdist := hN1 n hn
    rw [Real.dist_eq, abs_lt] at hdist
    have : (κ_q : ℝ) ≤ (k (ψ n) : ℝ) / (q (ψ n) : ℝ) := by linarith
    have hcast : ((k (ψ n) : ℚ) / (q (ψ n) : ℚ) : ℝ) = (k (ψ n) : ℝ) / (q (ψ n) : ℝ) := by
      push_cast; rfl
    rw [← hcast] at this
    exact_mod_cast this
  obtain ⟨N2, hN2⟩ := hδ_small (S.eps * κ_q / 10000) (by positivity)
  obtain ⟨M_q, hM_q⟩ := exists_nat_gt (100000 * ((C_high : ℚ) + 100) / (S.eps * κ_q))
  let n := max (max N1 N2) (max I_deg M_q)
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnI : I_deg ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnM : M_q ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hψ_ge : n ≤ ψ n := hψ_mono.id_le n
  have hφ_ge : ψ n ≤ φ (ψ n) := hφ.id_le (ψ n)
  let i := φ (ψ n)
  let q' := S.q i
  let G' := S.G i
  let l' := l (ψ n)
  let k' := k (ψ n)
  let F1 := k' - 1
  let S_m := posPartners G' q' l' ∩ regSet G' q'
  let S_b := posPartners G' q' l' ∩ lowSet G' q'
  let m := S_m.card
  let b := S_b.card
  let δ := (G'.neighborFinset l' ∩ lowSet G' q').card
  have hq_big : 100000 * ((C_high : ℚ) + 100) / (S.eps * κ_q) < (q' : ℚ) := by
    have h4 : n ≤ q' := le_trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hq_ge_pow (ψ n)))
    have hM_q' : (M_q : ℚ) ≤ (q' : ℚ) := by exact_mod_cast le_trans hnM h4
    linarith
  have hq100 : 100 ≤ q' := by
    have h1 : (100 : ℚ) ≤ (q' : ℚ) := by
      have h_den : S.eps * κ_q ≤ 2 := by
        have hκ2 : (κ_q : ℝ) ≤ 2 := le_trans hκ_q_lt.le hκ_mem.2
        have hκ2_q : κ_q ≤ 2 := by exact_mod_cast hκ2
        nlinarith
      have h_num : (C_high : ℚ) + 100 ≥ 100 := by linarith [Nat.cast_nonneg (α := ℚ) C_high]
      have : 100000 * ((C_high : ℚ) + 100) / (S.eps * κ_q) ≥ 100 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    exact_mod_cast h1
  have hq_pos : (0 : ℚ) < (q' : ℚ) := by exact_mod_cast (by omega : 0 < q')
  have hk_lo : κ_q * (q' : ℚ) ≤ (k' : ℚ) := by
    have h1 : κ_q ≤ (k' : ℚ) / (q' : ℚ) := hN1 n hn1
    rwa [← le_div_iff₀ hq_pos]
  have hk_hi : (k' : ℚ) ≤ 5 / 8 * (q' : ℚ) + 1 := by
    have hdeg := hI_deg i (by omega) l'
    have hfl := mem_lowSet.mp (hl (ψ n))
    have : (k' : ℤ) = deficiency G' q' l' := Int.toNat_of_nonneg hfl.le
    unfold deficiency at this
    have hdeg_q : (G'.degree l' : ℚ) = (q' : ℚ) + 1 - (k' : ℚ) := by
      exact_mod_cast (by omega : (G'.degree l' : ℤ) = (q' : ℤ) + 1 - (k' : ℤ))
    linarith
  have hk_ge10 : 10 ≤ k' := by
    have h1 : (10 : ℚ) ≤ κ_q * (q' : ℚ) := by
      rw [div_lt_iff₀ (by positivity)] at hq_big
      have : (100 : ℚ) ≤ (C_high : ℚ) + 100 := by linarith [Nat.cast_nonneg (α := ℚ) C_high]
      nlinarith
    exact_mod_cast le_trans h1 hk_lo
  have hδ_le : (δ : ℚ) ≤ S.eps * κ_q / 10000 * (q' : ℚ) := hN2 (ψ n) (le_trans hn2 hψ_ge)
  have hc := h_common n (le_trans (by norm_num : 1 ≤ 10) hk_ge10) hq100
  have hbv_nh_ge : ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) -
      (F1 : ℚ) * ((3 * (C_high : ℚ) + 10) * ((q' : ℚ) + (C_high : ℚ))) ≤
      ∑ v ∈ Finset.univ \ highSet G' q', ((Dv G' q' l' v : ℚ) - 1) * (bv G' q' l' v : ℚ) := by
    have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
      have hκ2 : (κ_q : ℝ) ≤ 2 := le_trans hκ_q_lt.le hκ_mem.2
      have hκ2_q : κ_q ≤ 2 := by exact_mod_cast hκ2
      rw [div_lt_iff₀ (by positivity)] at hq_big
      nlinarith [Nat.cast_nonneg (α := ℚ) C_high]
    exact case2_hbv_nh_ge_aux (S.ext i).c4free (hhigh_card i) (hFpos_le i) rfl (by omega)
      (fun v hv => Dv_ge_F1_of_not_closedN q' hv) hC_q
  let α : ℚ := 2 * (triCount G' l' : ℚ) / (q' : ℚ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ 1 := by
    rw [div_le_one hq_pos]
    have h1 : ∑ w ∈ G'.neighborFinset l', codeg G' l' w ≤ G'.degree l' := by
      calc ∑ w ∈ G'.neighborFinset l', codeg G' l' w
          ≤ ∑ _w ∈ G'.neighborFinset l', 1 := Finset.sum_le_sum fun w hw =>
            (S.ext i).c4free l' w (G'.ne_of_adj (adj_of_mem_nf hw))
        _ = G'.degree l' := by simp [card_neighborFinset_eq_degree]
    have hdeg_q : G'.degree l' ≤ q' := by
      have h2' : (0 : ℤ) < (q' : ℤ) + 1 - (G'.degree l' : ℤ) := mem_lowSet.mp (hl (ψ n))
      omega
    exact_mod_cast (by rw [← two_mul_triCount_eq]; exact le_trans h1 hdeg_q :
      2 * triCount G' l' ≤ q')
  have hnh_bd : ∑ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) * (q' : ℚ) ^ 2 +
      (F1 : ℚ) ^ 2 * (q' : ℚ) + (k' : ℚ) ^ 3 / 2 +
      (F1 : ℚ) * (q' : ℚ) * (cfPos G' q' l' : ℚ) - ((F1 : ℚ) - 1) * ((q' : ℚ) * (b : ℚ)) +
      ((1 - S.eps) * (q' : ℚ) + (k' : ℚ) + (δ : ℚ) + 3) / 2 *
        ((k' : ℚ) * ((q' : ℚ) + 1 - (k' : ℚ))) +
      S.eps * κ_q / 100 * (q' : ℚ) ^ 3 :=
    case2_nh_bd_aux q' k' F1 b δ C_high S.eps κ_q α (S.ext i).c4free (hmax_deg i)
      (Fintype.card_fin _) (hhigh_card i) (hFpos_le i)
      (fun u v huv hadj => by
        have := S.hgamma i u v huv hadj
        have h4 : (4 : ℚ) ^ S.k i = (q' : ℚ) := by exact_mod_cast (rfl : 4 ^ S.k i = S.q i)
        rw [h4] at this; exact this)
      (hl (ψ n)) (Int.toNat_of_nonneg (mem_lowSet.mp (hl (ψ n))).le).symm rfl rfl rfl rfl
      heps_pos heps_lt hκ_q_pos (by exact_mod_cast le_trans hκ_q_lt.le hκ_mem.2) hq100 hq_pos
      hk_ge10 hk_hi hq_big hδ_le hbv_nh_ge rfl hα_nn hα_le
  have hmiss := missing_reg_pairs_le (S.ext i).c4free q' (Fintype.card_fin _) l'
  have hhigh_bd : ∑ v ∈ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ) ≤
      (C_high : ℚ) * ((q' : ℚ) + 2) ^ 2 := by
    calc ∑ v ∈ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)
        ≤ ∑ _v ∈ highSet G' q', ((q' : ℚ) + 2) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hmv_deg : mv G' q' l' v ≤ G'.degree v := by
            unfold mv; rw [← card_neighborFinset_eq_degree]
            exact Finset.card_le_card Finset.inter_subset_left
          have hmv_q : (mv G' q' l' v : ℚ) ≤ (q' : ℚ) + 2 := by
            exact_mod_cast le_trans hmv_deg (hmax_deg i v)
          rw [choose_two_cast]
          nlinarith only [hmv_q, Nat.cast_nonneg (α := ℚ) (mv G' q' l' v), hq_pos.le]
      _ = ((highSet G' q').card : ℚ) * ((q' : ℚ) + 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_high : ℚ) * ((q' : ℚ) + 2) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh_card i) (sq_nonneg _)
  have hpart_V : (Finset.univ : Finset (Fin (q' ^ 2 + q' + 2))) =
      (Finset.univ \ highSet G' q') ∪ highSet G' q' := by
    ext v; simp
  have hdisj_V : Disjoint (Finset.univ \ highSet G' q') (highSet G' q') := by
    rw [Finset.disjoint_left]; intro v h1 h2; simp at h1; exact h1 h2
  have hsum_V : ∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ) =
      (∑ v ∈ Finset.univ \ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)) +
      (∑ v ∈ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ)) := by
    conv_lhs => rw [hpart_V, Finset.sum_union hdisj_V]
  have hm_lo_q : (m.choose 2 : ℚ) ≥
      ((F1 : ℚ) + α) ^ 2 / 2 * (q' : ℚ) ^ 2 +
      (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
      4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
      4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) := by
    have h2eq : 2 * (triCount G' l' : ℚ) / (q' : ℚ) = α := rfl
    rw [← h2eq]
    exact hc.2
  have hmiss_q : (m.choose 2 : ℚ) ≤
      (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ)) +
      ((m : ℚ) + (Fpos G' q' : ℚ) * ((q' : ℚ) + 2)) / 2 := by
    have h2 : (m.choose 2 : ℚ) ≤
        (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ)) +
        ((m : ℚ) + ∑ v ∈ lowSet G' q',
          ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ)) / 2 := by
      have := (Nat.cast_le (α := ℚ)).mpr hmiss
      push_cast at this
      have this' : (m.choose 2 : ℚ) ≤
          (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ)) +
          (((m + ∑ v ∈ lowSet G' q',
            (deficiency G' q' v).toNat * mv G' q' l' v) / 2 : ℕ) : ℚ) := by
        simpa only [m, S_m, G', q', l'] using this
      have hdiv : (((m + ∑ v ∈ lowSet G' q',
          (deficiency G' q' v).toNat * mv G' q' l' v) / 2 : ℕ) : ℚ) ≤
          ((m + ∑ v ∈ lowSet G' q',
            (deficiency G' q' v).toNat * mv G' q' l' v : ℕ) : ℚ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self _ 2
      push_cast at hdiv
      linarith only [this', hdiv]
    have hlow_sum : ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ) ≤
        (Fpos G' q' : ℚ) * ((q' : ℚ) + 2) := by
      calc ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * (mv G' q' l' v : ℚ)
          ≤ ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) * ((q' : ℚ) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hmv_deg : mv G' q' l' v ≤ G'.degree v := by
              unfold mv; rw [← card_neighborFinset_eq_degree]
              exact Finset.card_le_card Finset.inter_subset_left
            have hmv_q : (mv G' q' l' v : ℚ) ≤ (q' : ℚ) + 2 := by
              exact_mod_cast le_trans hmv_deg (hmax_deg i v)
            exact mul_le_mul_of_nonneg_left hmv_q (Nat.cast_nonneg _)
        _ = (∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ)) * ((q' : ℚ) + 2) := by
            rw [← Finset.sum_mul]
        _ ≤ (Fpos G' q' : ℚ) * ((q' : ℚ) + 2) := by
            have hle : ∑ v ∈ lowSet G' q', ((deficiency G' q' v).toNat : ℚ) ≤ (Fpos G' q' : ℚ) :=
              by
              unfold Fpos; push_cast
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right hle (by positivity)
    linarith only [h2, hlow_sum]
  have hC_q_eps : ((C_high : ℚ) + 100) ≤ S.eps * κ_q / 100000 * (q' : ℚ) := by
    rw [div_lt_iff₀ (by positivity)] at hq_big
    linarith only [hq_big]
  have hm_hi : (m : ℚ) ≤ ((k' : ℚ) + 4) * (q' : ℚ) + (C_high : ℚ) := by
    have h1 : m ≤ (F1 + 1) * q' + k' + 3 * q' + 2 * C_high := hc.1
    have hF1_eq_k : F1 + 1 = k' := Nat.sub_add_cancel (by omega : 1 ≤ k')
    rw [hF1_eq_k] at h1
    have h1_q : (m : ℚ) ≤ ((k' : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ)) := by
      exact_mod_cast h1
    have hC_q8 : (C_high : ℚ) ≤ (q' : ℚ) / 8 := by
      have hκ2 : (κ_q : ℝ) ≤ 2 := le_trans hκ_q_lt.le hκ_mem.2
      have hκ2_q : κ_q ≤ 2 := by exact_mod_cast hκ2
      have h_sk : S.eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
      nlinarith only [hC_q_eps, h_sk, hq_pos.le]
    have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    linarith only [h1_q, hk_hi, hC_q8, hq100_q]
  have hF1_eq_k : (F1 : ℚ) + 1 = (k' : ℚ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤
    k')
  have hFpos_q : (Fpos G' q' : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos_le i
  have hb_le_2qC : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
    have hb_fpos : b ≤ Fpos G' q' :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (lowSet_card_le_Fpos G' q')
    exact_mod_cast le_trans hb_fpos (hFpos_le i)
  have hC_q : (C_high : ℚ) ≤ (q' : ℚ) := by
    have hκ2 : (κ_q : ℝ) ≤ 2 := le_trans hκ_q_lt.le hκ_mem.2
    have hκ2_q : κ_q ≤ 2 := by exact_mod_cast hκ2
    have h_sk : S.eps * κ_q ≤ 2 := by nlinarith only [heps_pos, heps_lt, hκ_q_pos, hκ2_q]
    nlinarith only [hC_q_eps, h_sk, hq_pos.le]
  have hq1 : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
  have hq_eps_inv : (1 : ℚ) ≤ S.eps * κ_q / 100000 * (q' : ℚ) / 100 := by
    have hC0 : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    linarith only [hC_q_eps, hC0]
  have hk_le_q : (k' : ℚ) ≤ (q' : ℚ) := by
    have hq100_q : (100 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast hq100
    linarith only [hk_hi, hq100_q]
  exact case2_finish_aux q' k' F1 b δ C_high m (cfPos G' q' l') (Fpos G' q') S.eps κ_q α
    (∑ v : Fin (q' ^ 2 + q' + 2), ((mv G' q' l' v).choose 2 : ℚ))
    (∑ v ∈ highSet G' q', ((mv G' q' l' v).choose 2 : ℚ))
    heps_pos heps_lt hκ_q_pos (by exact_mod_cast le_trans hκ_q_lt.le hκ_mem.2)
    hq100 hq_pos hk_lo hk_hi hδ_le hF1_eq_k hC_q_eps hFpos_q hb_le_2qC hC_q hq1 hq_eps_inv
    hk_le_q hm_hi hm_lo_q hmiss_q (by linarith only [hsum_V, hnh_bd]) hhigh_bd


lemma growing_deficiency_low_deg (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (l : ∀ n, Fin ((S.q (φ n)) ^ 2 + S.q (φ n) + 2))
    (hl : ∀ n, l n ∈ lowSet (S.G (φ n)) (S.q (φ n)))
    (hk_grow : ∀ M : ℕ, ∃ N : ℕ, ∀ n, N ≤ n →
      (M : ℤ) ≤ deficiency (S.G (φ n)) (S.q (φ n)) (l n))
    (hδ_small : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      (((S.G (φ n)).neighborFinset (l n) ∩ lowSet (S.G (φ n)) (S.q (φ n))).card : ℚ) ≤
        ε * (S.q (φ n) : ℚ)) :
    False := by
  let q : ℕ → ℕ := fun n => S.q (φ n)
  let G : ∀ n, SimpleGraph (Fin ((q n) ^ 2 + q n + 2)) := fun n => S.G (φ n)
  let k : ℕ → ℕ := fun n => (deficiency (G n) (q n) (l n)).toNat
  have hq_ge_pow : ∀ n, 4 ^ (n + 1) ≤ q n := fun n => by
    have h_add : ∀ m, S.k 0 + m ≤ S.k m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt := S.hk_mono (Nat.lt_succ_self m)
        change S.k m < S.k (m + 1) at hlt
        omega
    have hk_ge : n + 1 ≤ S.k (φ n) := by
      have h1 : n ≤ φ n := hφ.id_le n
      have h2 := h_add (φ n)
      have := S.hk_pos 0
      omega
    exact Nat.pow_le_pow_right (by norm_num) hk_ge
  have hk_le_q1 : ∀ n, k n ≤ q n + 1 := fun n => by
    have hfl := mem_lowSet.mp (hl n)
    have : (k n : ℤ) = deficiency (G n) (q n) (l n) := Int.toNat_of_nonneg hfl.le
    unfold deficiency at this
    omega
  let ratio : ℕ → ℝ := fun n => (k n : ℝ) / (q n : ℝ)
  have hratio_mem : ∀ n, ratio n ∈ Set.Icc (0 : ℝ) 2 := fun n => by
    have hq_pos : (0 : ℝ) < (q n : ℝ) := by
      have : 4 ≤ q n := le_trans (Nat.le_self_pow (Nat.succ_ne_zero n) 4) (hq_ge_pow n)
      exact_mod_cast (by omega : 0 < q n)
    constructor
    · positivity
    · rw [div_le_iff₀ hq_pos]
      have : (k n : ℝ) ≤ (q n : ℝ) + 1 := by exact_mod_cast hk_le_q1 n
      have h4 : (4 : ℝ) ≤ (q n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_self_pow (Nat.succ_ne_zero n) 4) (hq_ge_pow n)
      linarith
  obtain ⟨κ, hκ_mem, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_Icc.tendsto_subseq hratio_mem
  -- Common bounds at index m_idx = φ (ψ n)
  have h_common : ∀ (n : ℕ),
      let i := φ (ψ n)
      let q' := S.q i
      let G' := S.G i
      let l' := l (ψ n)
      let k' := k (ψ n)
      let F1 := k' - 1
      let S_m := posPartners G' q' l' ∩ regSet G' q'
      let S_b := posPartners G' q' l' ∩ lowSet G' q'
      let m := S_m.card
      let b := S_b.card
      let _δ := (G'.neighborFinset l' ∩ lowSet G' q').card
      1 ≤ k' → 100 ≤ q' →
      m ≤ (F1 + 1) * q' + k' + 3 * q' + 2 * C_high ∧
      (m.choose 2 : ℚ) ≥
        ((F1 : ℚ) + 2 * (triCount G' l' : ℚ) / (q' : ℚ)) ^ 2 / 2 * (q' : ℚ) ^ 2 +
        (F1 : ℚ) * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) -
        4 * ((q' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) -
        4 * ((k' : ℚ) + (C_high : ℚ) + 4) * (q' : ℚ) := by
    intro n i q' G' l' k' F1 S_m S_b m b δ hk1 hq100
    have hq_pos : (0 : ℚ) < (q' : ℚ) := by exact_mod_cast (by omega : 0 < q')
    have hPl := posPartners_low_card_bounds (S.ext i).c4free q' (hmax_deg i)
      (Fintype.card_fin _) (hl (ψ n))
    change (deficiency G' q' l' - 1) * (q' : ℤ) + deficiency G' q' l' + cf G' q' l' +
        2 * (triCount G' l' : ℤ) ≤ ((posPartners G' q' l').card : ℤ) ∧
      ((posPartners G' q' l').card : ℤ) ≤
        (deficiency G' q' l' - 1) * (q' : ℤ) + deficiency G' q' l' + cf G' q' l' +
        2 * (triCount G' l' : ℤ) + ((highSet G' q').card : ℤ) at hPl
    have hPl_split : (posPartners G' q' l').card =
        m + b + (posPartners G' q' l' ∩ highSet G' q').card := by
      have h1 : posPartners G' q' l' = S_m ∪ (S_b ∪ (posPartners G' q' l' ∩ highSet G' q')) := by
        ext v
        simp only [S_m, S_b, mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
        by_cases hv : v ∈ posPartners G' q' l' <;> (simp [hv]; try omega)
      have hd1 : Disjoint S_m (S_b ∪ (posPartners G' q' l' ∩ highSet G' q')) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [S_m, S_b, mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2
        omega
      have hd2 : Disjoint S_b (posPartners G' q' l' ∩ highSet G' q') := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [S_b, mem_inter, mem_lowSet, mem_highSet] at h1 h2
        omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      dsimp only [m, b]; omega
    have hcf_ge : -(C_high : ℤ) ≤ cf G' q' l' ∧
        (cfPos G' q' l' : ℤ) - (C_high : ℤ) ≤ cf G' q' l' := by
      have h1 := cfPos_sub_high_le_cf (hmax_deg i) l'
      change (cfPos G' q' l' : ℤ) - ((G'.neighborFinset l' ∩ highSet G' q').card : ℤ) ≤
        cf G' q' l' at h1
      have h2 : (G'.neighborFinset l' ∩ highSet G' q').card ≤ C_high :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (hhigh_card i)
      exact ⟨by omega, by omega⟩
    have hcf_le : cf G' q' l' ≤ (2 * q' + C_high : ℤ) := by
      have h1 : cf G' q' l' ≤ (cfPos G' q' l' : ℤ) := cf_le_cfPos G' q' l'
      have h2 : cfPos G' q' l' ≤ Fpos G' q' := cfPos_le_Fpos q' l'
      have h3 : Fpos G' q' ≤ 2 * q' + C_high := hFpos_le i
      omega
    have h2tri_le : 2 * triCount G' l' ≤ q' := by
      rw [← two_mul_triCount_eq (G := G') l']
      have h1 : ∑ w ∈ G'.neighborFinset l', codeg G' l' w ≤ G'.degree l' := by
        calc ∑ w ∈ G'.neighborFinset l', codeg G' l' w
            ≤ ∑ _w ∈ G'.neighborFinset l', 1 := Finset.sum_le_sum fun w hw =>
              (S.ext i).c4free l' w (G'.ne_of_adj (adj_of_mem_nf hw))
          _ = G'.degree l' := by simp [card_neighborFinset_eq_degree]
      have h2 := mem_lowSet.mp (hl (ψ n))
      unfold deficiency at h2
      change 0 < (q' : ℤ) + 1 - (G'.degree l' : ℤ) at h2
      omega
    have hfl_eq : deficiency G' q' l' = (k' : ℤ) :=
      (Int.toNat_of_nonneg (mem_lowSet.mp (hl (ψ n))).le).symm
    have hF1_eq : deficiency G' q' l' - 1 = (F1 : ℤ) := by omega
    have hhigh_le : (highSet G' q').card ≤ C_high := hhigh_card i
    have hhigh_p : (posPartners G' q' l' ∩ highSet G' q').card ≤ C_high :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (hhigh_card i)
    constructor
    · have hhi : ((posPartners G' q' l').card : ℤ) ≤
          (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + (2 * q' + C_high : ℤ) + (q' : ℤ) + (C_high : ℤ) := by
        have h2 := hPl.2
        rw [hF1_eq, hfl_eq] at h2
        omega
      have : m ≤ (posPartners G' q' l').card := by omega
      have hle_z : (m : ℤ) ≤ (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + 3 * (q' : ℤ) + 2 * (C_high : ℤ) := by
        omega
      have hF1_q : F1 * q' ≤ (F1 + 1) * q' := Nat.mul_le_mul_right q' (Nat.le_succ F1)
      have hle_nat : m ≤ F1 * q' + k' + 3 * q' + 2 * C_high := by omega
      omega
    · let α : ℚ := 2 * (triCount G' l' : ℚ) / (q' : ℚ)
      have hα_nn : 0 ≤ α := by positivity
      have hα_le : α ≤ 1 := by
        rw [div_le_one hq_pos]
        exact_mod_cast h2tri_le
      have hlo_z : (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + (cfPos G' q' l' : ℤ) - (C_high : ℤ) +
          2 * (triCount G' l' : ℤ) ≤ (m : ℤ) + (b : ℤ) + (C_high : ℤ) := by
        have h1 := hPl.1
        have hcf_sub := hcf_ge.2
        rw [hF1_eq, hfl_eq] at h1
        omega
      have hlo_q : ((F1 : ℚ) + α) * (q' : ℚ) +
          ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) ≤ (m : ℚ) := by
        have hαq : α * (q' : ℚ) = 2 * (triCount G' l' : ℚ) := by unfold α; field_simp
        have hlo_q' : (F1 : ℚ) * (q' : ℚ) + (k' : ℚ) + (cfPos G' q' l' : ℚ) - (C_high : ℚ) +
            2 * (triCount G' l' : ℚ) ≤ (m : ℚ) + (b : ℚ) + (C_high : ℚ) := by
          exact_mod_cast hlo_z
        linarith
      have hb_le : (b : ℚ) ≤ 2 * (q' : ℚ) + (C_high : ℚ) := by
        have hb_fpos : b ≤ Fpos G' q' := by
          have : b ≤ (lowSet G' q').card := Finset.card_le_card Finset.inter_subset_right
          have hcard_low : (lowSet G' q').card ≤ Fpos G' q' := lowSet_card_le_Fpos G' q'
          exact le_trans this hcard_low
        exact_mod_cast le_trans hb_fpos (hFpos_le i)
      have hm2_ge : (m : ℚ) ^ 2 ≥
          ((F1 : ℚ) + α) ^ 2 * (q' : ℚ) ^ 2 +
          2 * ((F1 : ℚ) + α) * (q' : ℚ) *
            ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) := by
        let X := ((F1 : ℚ) + α) * (q' : ℚ)
        let Y := (k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)
        by_cases hXY : 0 ≤ X + Y
        · have h1 : (X + Y) ^ 2 ≤ (m : ℚ) ^ 2 := by
            have : X + Y ≤ (m : ℚ) := hlo_q
            nlinarith
          nlinarith [sq_nonneg Y]
        · have hX0 : 0 ≤ X := by positivity
          have hY_neg : Y < -X := by linarith
          nlinarith [sq_nonneg (m : ℚ)]
      rw [choose_two_cast m]
      have hm_le_q : (m : ℚ) ≤ ((k' : ℚ) + 5) * (q' : ℚ) + 2 * (C_high : ℚ) := by
        have hhi : ((posPartners G' q' l').card : ℤ) ≤
            (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + (2 * q' + C_high : ℤ) + (q' : ℤ) + (C_high : ℤ) := by
          have h2 := hPl.2
          rw [hF1_eq, hfl_eq] at h2
          omega
        have : (m : ℚ) ≤ (F1 : ℚ) * (q' : ℚ) + (k' : ℚ) + 3 * (q' : ℚ) + 2 * (C_high : ℚ) := by
          exact_mod_cast (by omega :
            (m : ℤ) ≤ (F1 : ℤ) * (q' : ℤ) + (k' : ℤ) + 3 * (q' : ℤ) + 2 * (C_high : ℤ))
        have hF1_k : (F1 : ℚ) ≤ (k' : ℚ) := by exact_mod_cast (by omega : F1 ≤ k')
        have hk_le_q1' : k' ≤ q' + 1 := hk_le_q1 (ψ n)
        have hk_q : (k' : ℚ) ≤ 2 * (q' : ℚ) := by exact_mod_cast (by omega : k' ≤ 2 * q')
        have hF1_q : (F1 : ℚ) * (q' : ℚ) ≤ (k' : ℚ) * (q' : ℚ) :=
          mul_le_mul_of_nonneg_right hF1_k (by positivity)
        linarith only [this, hF1_q, hk_q]
      have hα_prod : 2 * α * (q' : ℚ) *
            ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) ≥
          -2 * (2 * (q' : ℚ) + (C_high : ℚ) + 2 * (C_high : ℚ)) * (q' : ℚ) := by
        have h1 : -((b : ℚ) + 2 * (C_high : ℚ)) ≤
            (k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ) := by
          linarith only [Nat.cast_nonneg (α := ℚ) k', Nat.cast_nonneg (α := ℚ) (cfPos G' q' l')]
        have h2 : 0 ≤ α * (q' : ℚ) := by positivity
        have h3 : 2 * α * (q' : ℚ) * -((b : ℚ) + 2 * (C_high : ℚ)) ≤
            2 * α * (q' : ℚ) * ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 : -2 * (2 * (q' : ℚ) + (C_high : ℚ) + 2 * (C_high : ℚ)) * (q' : ℚ) ≤
            2 * α * (q' : ℚ) * -((b : ℚ) + 2 * (C_high : ℚ)) := by
          have h4a : 2 * α * (q' : ℚ) * ((b : ℚ) + 2 * (C_high : ℚ)) ≤
              2 * (q' : ℚ) * ((b : ℚ) + 2 * (C_high : ℚ)) := by
            have hbc_nn : (0 : ℚ) ≤ (b : ℚ) + 2 * (C_high : ℚ) :=
              add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            exact mul_le_mul_of_nonneg_right (by nlinarith only [hα_le, hq_pos.le]) hbc_nn
          have h4b : 2 * (q' : ℚ) * ((b : ℚ) + 2 * (C_high : ℚ)) ≤
              2 * (q' : ℚ) * (2 * (q' : ℚ) + (C_high : ℚ) + 2 * (C_high : ℚ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hb_le]) (by positivity)
          linarith only [h4a, h4b]
        linarith only [h3, h4]
      have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
      have hq1_q : (1 : ℚ) ≤ (q' : ℚ) := by exact_mod_cast (by omega : 1 ≤ q')
      have hC_q : (C_high : ℚ) ≤ (C_high : ℚ) * (q' : ℚ) := by nlinarith only [hC_nn, hq1_q]
      linarith only [hm2_ge, hm_le_q, hα_prod, hC_q, hq1_q,
        sq_nonneg (q' : ℚ), mul_nonneg (Nat.cast_nonneg (α := ℚ) k') hq_pos.le,
        mul_nonneg hC_nn hq_pos.le, hq_pos.le,
        show ((F1 : ℚ) + α) ^ 2 * (q' : ℚ) ^ 2 / 2 =
          ((F1 : ℚ) + 2 * (triCount G' l' : ℚ) / (q' : ℚ)) ^ 2 / 2 * (q' : ℚ) ^ 2 from by
          rw [show α = 2 * (triCount G' l' : ℚ) / (q' : ℚ) from rfl]; ring,
        show 2 * ((F1 : ℚ) + α) * (q' : ℚ) *
            ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) =
          2 * (F1 : ℚ) * (q' : ℚ) *
            ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) +
          2 * α * (q' : ℚ) *
            ((k' : ℚ) + (cfPos G' q' l' : ℚ) - (b : ℚ) - 2 * (C_high : ℚ)) by ring,
        show (m.choose 2 : ℚ) = ((m : ℚ) ^ 2 - (m : ℚ)) / 2 by rw [choose_two_cast m]; ring]
  by_cases hκ0 : κ = 0
  · subst hκ0
    exact growing_deficiency_case1_aux S hmax_deg C_high hhigh_card hFpos_le φ hφ l hl
      hk_grow hδ_small hq_ge_pow hk_le_q1 ψ hψ_mono hψ_lim h_common
  · exact growing_deficiency_case2_aux S hmax_deg C_high hhigh_card hFpos_le hmin_deg φ hφ l hl
      hδ_small hq_ge_pow hk_le_q1 κ hκ_mem hκ0 ψ hψ_mono hψ_lim h_common

end Section4

section Section5

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-counting `∑ u ∈ T, |N(u) ∩ S_sub|.choose 2 ≤ |S_sub|.choose 2` in a `C₄`-free graph. -/
lemma c4free_bipartite_choose_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (T S_sub : Finset V) :
    ∑ u ∈ T, (G.neighborFinset u ∩ S_sub).card.choose 2 ≤ S_sub.card.choose 2 := by
  let G_inc := T.biUnion fun u =>
    ((S_sub.filter fun v => G.Adj u v).powersetCard 2).map
      ⟨fun e => (u, e), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsum_eq : ∑ u ∈ T, (G.neighborFinset u ∩ S_sub).card.choose 2 = G_inc.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_map, Finset.card_powersetCard]
      congr 2; ext v; simp [Finset.mem_inter, mem_neighborFinset]; tauto
    · intro u1 _ u2 _ hne
      refine Finset.disjoint_left.mpr fun ⟨j, e⟩ h1 h2 => ?_
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, he1⟩
      rcases h2 with ⟨_, _, he2⟩
      exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
  have hinj : Set.InjOn Prod.snd (G_inc : Set (V × Finset V)) := by
    rintro ⟨u1, e1⟩ h1 ⟨u2, e2⟩ h2 heq
    simp only at heq
    subst heq
    by_contra hne
    have hu_ne : u1 ≠ u2 := fun h => hne (by rw [h])
    rcases Finset.mem_biUnion.mp h1 with ⟨j1, _, hj1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨j2, _, hj2⟩
    simp only [Finset.mem_map, Finset.mem_powersetCard] at hj1 hj2
    rcases hj1 with ⟨e1', he1', hpe1⟩
    rcases hj2 with ⟨e2', he2', hpe2⟩
    have h_e1 : e1' = e1 := (Prod.mk.inj hpe1).2
    have h_e2 : e2' = e1 := (Prod.mk.inj hpe2).2
    have h_u1 : j1 = u1 := (Prod.mk.inj hpe1).1
    have h_u2 : j2 = u2 := (Prod.mk.inj hpe2).1
    obtain ⟨v1, v2, hv12, he1_eq⟩ := Finset.card_eq_two.mp he1'.2
    have hv1_1 : G.Adj j1 v1 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
    have hv2_1 : G.Adj j1 v2 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
    have hv1_2 : G.Adj j2 v1 :=
      (Finset.mem_filter.mp (he2'.1 (by rw [h_e2, ← h_e1, he1_eq]; simp))).2
    have hv2_2 : G.Adj j2 v2 :=
      (Finset.mem_filter.mp (he2'.1 (by rw [h_e2, ← h_e1, he1_eq]; simp))).2
    have hm1 : u1 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
      mem_inter.mpr ⟨mem_nf_of_adj (h_u1 ▸ hv1_1.symm), mem_nf_of_adj (h_u1 ▸ hv2_1.symm)⟩
    have hm2 : u2 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
      mem_inter.mpr ⟨mem_nf_of_adj (h_u2 ▸ hv1_2.symm), mem_nf_of_adj (h_u2 ▸ hv2_2.symm)⟩
    have h2card := Finset.one_lt_card.mpr ⟨u1, hm1, u2, hm2, hu_ne⟩
    exact absurd (hfree v1 v2 hv12) (by omega)
  have himg : G_inc.image Prod.snd ⊆ S_sub.powersetCard 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, e'⟩, hu, rfl⟩
    rcases Finset.mem_biUnion.mp hu with ⟨j, _, hj⟩
    simp only [Finset.mem_map, Finset.mem_powersetCard] at hj
    rcases hj with ⟨e1, he1, hpe⟩
    rw [← (Prod.mk.inj hpe).2]
    exact Finset.mem_powersetCard.mpr ⟨he1.1.trans (Finset.filter_subset _ _), he1.2⟩
  calc ∑ u ∈ T, (G.neighborFinset u ∩ S_sub).card.choose 2
      = G_inc.card := hsum_eq
    _ = (G_inc.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S_sub.powersetCard 2).card := Finset.card_le_card himg
    _ = S_sub.card.choose 2 := Finset.card_powersetCard 2 S_sub

/-- Bound on `|T|` when every `u ∈ T` has `≥ μ q` neighbors in `S_sub` and `|S_sub| ≤ C_S q +
  C_high`. -/
lemma c4free_hub_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) {q : ℕ} (T S_sub : Finset V) (μ : ℚ) (hμ : 0 < μ)
    (hT : ∀ u ∈ T, μ * (q : ℚ) ≤ ((G.neighborFinset u ∩ S_sub).card : ℚ))
    (C_S C_high : ℕ) (hS : S_sub.card ≤ C_S * q + C_high)
    (hq : 4 / μ ≤ (q : ℚ)) (hCq : C_high ≤ q) :
    (T.card : ℚ) ≤ 4 * ((C_S : ℚ) + 1) ^ 2 / μ ^ 2 := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := by linarith [show 0 < 4 / μ by positivity]
  have h1 : ((∑ u ∈ T, (G.neighborFinset u ∩ S_sub).card.choose 2 : ℕ) : ℚ) ≤
      (S_sub.card.choose 2 : ℚ) := by
    exact_mod_cast c4free_bipartite_choose_two_le hfree T S_sub
  rw [choose_two_cast S_sub.card] at h1
  have hS_q : (S_sub.card : ℚ) ≤ ((C_S : ℚ) + 1) * (q : ℚ) := by
    have : (S_sub.card : ℚ) ≤ (C_S : ℚ) * (q : ℚ) + (C_high : ℚ) := by exact_mod_cast hS
    have : (C_high : ℚ) ≤ (q : ℚ) := by exact_mod_cast hCq
    linarith
  have hRHS : (S_sub.card : ℚ) * ((S_sub.card : ℚ) - 1) / 2 ≤
      ((C_S : ℚ) + 1) ^ 2 * (q : ℚ) ^ 2 / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℚ) S_sub.card]
  have hLHS : (T.card : ℚ) * (μ ^ 2 * (q : ℚ) ^ 2 / 4) ≤
      ∑ u ∈ T, ((G.neighborFinset u ∩ S_sub).card.choose 2 : ℚ) := by
    have heach : ∀ u ∈ T, μ ^ 2 * (q : ℚ) ^ 2 / 4 ≤
        ((G.neighborFinset u ∩ S_sub).card.choose 2 : ℚ) := by
      intro u hu
      have hu_ge := hT u hu
      have h2 : 2 ≤ μ * (q : ℚ) := by
        rw [div_le_iff₀ hμ] at hq
        linarith
      rw [choose_two_cast]
      have hd0 : 0 ≤ ((G.neighborFinset u ∩ S_sub).card : ℚ) := Nat.cast_nonneg _
      nlinarith
    calc (T.card : ℚ) * (μ ^ 2 * (q : ℚ) ^ 2 / 4)
        = ∑ _u ∈ T, (μ ^ 2 * (q : ℚ) ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ T, ((G.neighborFinset u ∩ S_sub).card.choose 2 : ℚ) := Finset.sum_le_sum heach
  have hsum_cast : ((∑ u ∈ T, (G.neighborFinset u ∩ S_sub).card.choose 2 : ℕ) : ℚ) =
      ∑ u ∈ T, ((G.neighborFinset u ∩ S_sub).card.choose 2 : ℚ) := by push_cast; rfl
  rw [hsum_cast] at h1
  have hcomb : (T.card : ℚ) * (μ ^ 2 * (q : ℚ) ^ 2 / 4) ≤
      ((C_S : ℚ) + 1) ^ 2 * (q : ℚ) ^ 2 / 2 := le_trans hLHS (le_trans h1 hRHS)
  have hden : 0 < μ ^ 2 * (q : ℚ) ^ 2 / 4 := by positivity
  rw [← le_div_iff₀ hden] at hcomb
  have h_eq : (((C_S : ℚ) + 1) ^ 2 * (q : ℚ) ^ 2 / 2) / (μ ^ 2 * (q : ℚ) ^ 2 / 4) =
      2 * ((C_S : ℚ) + 1) ^ 2 / μ ^ 2 := by
    have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp; ring
  rw [h_eq] at hcomb
  have h4 : 2 * ((C_S : ℚ) + 1) ^ 2 / μ ^ 2 ≤ 4 * ((C_S : ℚ) + 1) ^ 2 / μ ^ 2 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith [sq_nonneg ((C_S : ℚ) + 1)]
  linarith

/-- Bonferroni inequality for `Fin r → Finset α`. -/
lemma fin_bonferroni_card {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (f : Fin r → Finset α),
      (∑ i : Fin r, (f i).card : ℤ) -
        ∑ p : Fin r × Fin r, (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℤ) else 0) ≤
      ((Finset.univ.biUnion f).card : ℤ) := by
  intro r
  induction r with
  | zero => intro f; simp
  | succ r ih =>
    intro f
    let f' : Fin r → Finset α := fun i => f i.castSucc
    have h_ih := ih f'
    have h_union : Finset.univ.biUnion f = (Finset.univ.biUnion f') ∪ f (Fin.last r) := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_union, f']
      constructor
      · rintro ⟨i, hi⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact Or.inl ⟨j, hi⟩
        · exact Or.inr hi
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last r, h⟩
    have h_card : ((Finset.univ.biUnion f).card : ℤ) =
        ((Finset.univ.biUnion f').card : ℤ) + ((f (Fin.last r)).card : ℤ) -
        (((Finset.univ.biUnion f') ∩ f (Fin.last r)).card : ℤ) := by
      have h1 := Finset.card_union_add_card_inter (Finset.univ.biUnion f') (f (Fin.last r))
      rw [← h_union] at h1
      omega
    have h_inter : ((Finset.univ.biUnion f') ∩ f (Fin.last r)).card ≤
        ∑ i : Fin r, (f' i ∩ f (Fin.last r)).card := by
      have hsub : (Finset.univ.biUnion f') ∩ f (Fin.last r) ⊆
          Finset.univ.biUnion fun i : Fin r => f' i ∩ f (Fin.last r) := by
        intro x hx
        rw [mem_inter, mem_biUnion] at hx
        rcases hx.1 with ⟨i, _, hi⟩
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_inter.mpr ⟨hi, hx.2⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h_sum1 : (∑ i : Fin (r + 1), (f i).card : ℤ) =
        (∑ i : Fin r, (f' i).card : ℤ) + ((f (Fin.last r)).card : ℤ) := by
      rw [Fin.sum_univ_castSucc]
    have h_sum2 : (∑ p : Fin (r + 1) × Fin (r + 1),
          (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℤ) else 0)) =
        (∑ p : Fin r × Fin r, (if p.1 < p.2 then ((f' p.1 ∩ f' p.2).card : ℤ) else 0)) +
        ∑ i : Fin r, ((f' i ∩ f (Fin.last r)).card : ℤ) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h_last : ∑ x : Fin (r + 1),
          (if Fin.last r < x then ((f (Fin.last r) ∩ f x).card : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right (not_lt_of_ge (Fin.le_last x))]
      rw [h_last, add_zero]
      have h_inner : ∀ i : Fin r,
          (∑ j : Fin (r + 1),
            (if i.castSucc < j then ((f i.castSucc ∩ f j).card : ℤ) else 0)) =
          (∑ j : Fin r, (if i < j then ((f' i ∩ f' j).card : ℤ) else 0)) +
          ((f' i ∩ f (Fin.last r)).card : ℤ) := fun i => by
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last r := Fin.castSucc_lt_last i
        rw [ite_eq_left hlt]
        congr 1
      simp_rw [h_inner, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have h_inter_z : (((Finset.univ.biUnion f') ∩ f (Fin.last r)).card : ℤ) ≤
        ∑ i : Fin r, ((f' i ∩ f (Fin.last r)).card : ℤ) := by exact_mod_cast h_inter
    linarith

/-- Light vertices in the growing-deficiency case (excluding neighbors of hubs). -/
def lightSetNoHub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (θ : ℚ) : Finset V :=
  (lightSet G q θ).filter fun l => Disjoint (G.neighborFinset l) (hubSet G q θ)

/-- Effective `J*` for a given light set `L`. -/
def JStarOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (L : Finset V) : Finset V :=
  (regSet G q).filter fun v =>
    ∃ l ∈ L, G.Adj v l ∧ ∃ w : V, G.Adj v w ∧ G.Adj l w

lemma JStarOf_lightSet {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (θ : ℚ) :
    JStarOf G q (lightSet G q θ) = JStar G q θ := rfl

/-- Local cover lower bound for a triangular regular neighbor of a unit low vertex. -/
lemma triReg_cfPos_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    {l x : V} (hfl1 : deficiency G q l = 1) (hx_reg : x ∈ regSet G q) (hlx : G.Adj l x)
    (hx_tri : ∃ w : V, G.Adj l w ∧ G.Adj x w) :
    (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1 ≤ cfPos G q x := by
  let T := (G.neighborFinset l ∩ regSet G q).filter fun y =>
    ∃ w : V, G.Adj l w ∧ G.Adj y w
  let U := (G.neighborFinset l ∩ regSet G q) \ T
  have hU_card : U.card = (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    rfl
  have hx_T : x ∈ T := Finset.mem_filter.mpr
    ⟨mem_inter.mpr ⟨mem_nf_of_adj hlx, hx_reg⟩, hx_tri⟩
  have hcov : ∀ v ∈ U, ∃ z ∈ posPartners G q x, G.Adj v z ∧ z ≠ l := by
    intro v hv
    have hv_inter := (Finset.mem_sdiff.mp hv).1
    have hv_not := (Finset.mem_sdiff.mp hv).2
    have hlv : G.Adj l v := adj_of_mem_nf (mem_inter.mp hv_inter).1
    have hfv : deficiency G q v = 0 := mem_regSet.mp (mem_inter.mp hv_inter).2
    have hfx : deficiency G q x = 0 := mem_regSet.mp hx_reg
    have hxv_ne : x ≠ v := by rintro rfl; exact hv_not hx_T
    have hxv_nadj : ¬ G.Adj x v := fun hadj =>
      hv_not (Finset.mem_filter.mpr ⟨hv_inter, x, hlx, hadj.symm⟩)
    have hcomm := congrFun (congrFun (BMat_mul_ZMat_comm G q) x) v
    have hBx_zero : 0 ≤ (BMat G q * ZMat G q) x v := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      have hBxl : BMat G q x l = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, G.ne_of_adj hlx.symm, hlx.symm]
      have hZlv : ZMat G q l v = 0 := by
        have hcod : codeg G l v = 0 := by
          rw [codeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
          exact hv_not (Finset.mem_filter.mpr ⟨hv_inter, w, hw.1, hw.2⟩)
        rw [ZMat_offDiag G q (G.ne_of_adj hlv), ite_eq_left hlv, hfl1, hfv, hcod]
        norm_num
      rw [hBxl, hZlv, mul_zero, zero_add]
      refine Finset.sum_nonneg fun w hw => ?_
      have hwl : w ≠ l := (Finset.mem_erase.mp hw).1
      by_cases hwx : w = x
      · subst hwx
        have hBxx : BMat G q w w = 0 := by
          simp [BMat, SimpleGraph.adjMatrix_apply, hfx]
        rw [hBxx, zero_mul]
      · by_cases hadj : G.Adj x w
        · have hwv_ne : w ≠ v := fun h => hxv_nadj (h ▸ hadj)
          have hwv_nadj : ¬ G.Adj w v := fun hadj2 => by
            have hm1 : l ∈ G.neighborFinset x ∩ G.neighborFinset v :=
              mem_inter.mpr ⟨mem_nf_of_adj hlx.symm, mem_nf_of_adj hlv.symm⟩
            have hm2 : w ∈ G.neighborFinset x ∩ G.neighborFinset v :=
              mem_inter.mpr ⟨mem_nf_of_adj hadj, mem_nf_of_adj hadj2.symm⟩
            have h2 := Finset.one_lt_card.mpr ⟨l, hm1, w, hm2, hwl.symm⟩
            exact absurd (hfree x v hxv_ne) (by omega)
          have hZ_nn : 0 ≤ ZMat G q w v := by
            rw [ZMat_offDiag G q hwv_ne, ite_eq_right hwv_nadj]
            have hcod : (codeg G w v : ℚ) ≤ 1 := by exact_mod_cast hfree w v hwv_ne
            linarith
          have hB_nn : 0 ≤ BMat G q x w := by
            simp [BMat, SimpleGraph.adjMatrix_apply, Ne.symm hwx, hadj]
          exact mul_nonneg hB_nn hZ_nn
        · have hB_zero : BMat G q x w = 0 := by
            simp [BMat, SimpleGraph.adjMatrix_apply, Ne.symm hwx, hadj]
          rw [hB_zero, zero_mul]
    have hZB_nn : 0 ≤ (ZMat G q * BMat G q) x v := by rw [← hcomm]; exact hBx_zero
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hZB_nn
    have hZxl_le : ZMat G q x l * BMat G q l v ≤ -1 := by
      have hZxl : ZMat G q x l ≤ -1 := by
        rw [ZMat_offDiag G q (G.ne_of_adj hlx.symm), ite_eq_left hlx.symm, hfx, hfl1]
        rcases hx_tri with ⟨w, hlw, hxw⟩
        have hw_mem : w ∈ G.neighborFinset x ∩ G.neighborFinset l :=
          mem_inter.mpr ⟨mem_nf_of_adj hxw, mem_nf_of_adj hlw⟩
        have h1 : (1 : ℚ) ≤ (codeg G x l : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨w, hw_mem⟩
        simp only [Int.cast_zero, Int.cast_one]
        linarith
      have hBlv : BMat G q l v = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, G.ne_of_adj hlv, hlv]
      rw [hBlv, mul_one]; exact hZxl
    have hpos_sum : 1 ≤ ∑ z ∈ Finset.univ.erase l, ZMat G q x z * BMat G q z v := by linarith
    have hex : ∃ z ∈ Finset.univ.erase l, 0 < ZMat G q x z * BMat G q z v := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ z ∈ Finset.univ.erase l, ZMat G q x z * BMat G q z v ≤ 0 :=
        Finset.sum_nonpos hno
      linarith
    rcases hex with ⟨z, hz_mem, hz_pos⟩
    have hzl : z ≠ l := (Finset.mem_erase.mp hz_mem).1
    have hBzv_nn : 0 ≤ BMat G q z v := by
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      by_cases hzv : z = v
      · subst hzv; simp [hfv]
      · simp [hzv]; split_ifs <;> norm_num
    have hBzv_pos : 0 < BMat G q z v := by
      by_contra hle
      have h0 : BMat G q z v = 0 := le_antisymm (not_lt.mp hle) hBzv_nn
      rw [h0, mul_zero] at hz_pos
      exact lt_irrefl 0 hz_pos
    have hvz : G.Adj v z := by
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
        Matrix.diagonal_apply] at hBzv_pos
      by_cases hzv : z = v
      · subst hzv; simp [hfv] at hBzv_pos
      · simp only [hzv, ↓reduceIte, add_zero] at hBzv_pos
        split_ifs at hBzv_pos with hadj
        · exact hadj.symm
        · exact absurd hBzv_pos (by norm_num)
    have hZxz_pos : 0 < ZMat G q x z := by
      by_contra hle
      have hmul := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hBzv_nn
      linarith
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hZxz_pos⟩, hvz, hzl⟩
  have hcov' : ∀ v : V, ∃ z : V,
      (v ∈ U ∧ z ∈ posPartners G q x ∧ G.Adj v z ∧ z ≠ l) ∨ (v ∉ U ∧ z = l) := by
    intro v
    by_cases hv : v ∈ U
    · obtain ⟨z, hz⟩ := hcov v hv
      exact ⟨z, Or.inl ⟨hv, hz⟩⟩
    · exact ⟨l, Or.inr ⟨hv, rfl⟩⟩
  choose f hf_raw using hcov'
  have hf : ∀ v ∈ U, f v ∈ posPartners G q x ∧ G.Adj v (f v) ∧ f v ≠ l := fun v hv => by
    rcases hf_raw v with ⟨_, hz⟩ | ⟨hnot, _⟩
    · exact hz
    · exact absurd hv hnot
  have hinj : Set.InjOn f (U : Set V) := by
    intro v1 hv1 v2 hv2 heq
    by_contra hne
    have h1 := hf v1 hv1
    have h2 := hf v2 hv2
    have hv1l : G.Adj l v1 :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv1).1).1 |> adj_of_mem_nf
    have hv2l : G.Adj l v2 :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv2).1).1 |> adj_of_mem_nf
    have hmem1 : v1 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) :=
      mem_inter.mpr ⟨mem_nf_of_adj hv1l, mem_nf_of_adj h1.2.1.symm⟩
    have hmem2 : v2 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) :=
      mem_inter.mpr ⟨mem_nf_of_adj hv2l, mem_nf_of_adj (heq ▸ h2.2.1.symm)⟩
    have h2card := Finset.one_lt_card.mpr ⟨v1, hmem1, v2, hmem2, hne⟩
    exact absurd (hfree l (f v1) h1.2.2.symm) (by omega)
  have himg : U.image f ⊆ posPartners G q x := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    exact (hf v hv).1
  have h1 : U.card ≤ (posPartners G q x).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have h2 := posPartners_reg_card_le hfree q hcard hx_reg
  omega

/-- Active lows outside `W ∪ L_eff` have bounded degree into any vertex (outside `U` in the
growing case, and everywhere in the bounded case). -/
lemma active_low_deg_le {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ v, G.degree v ≤ q + 2)
    (C_high : ℕ) (_hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (b0 θ : ℚ) (hb0 : 0 < b0) (hθ : 0 < θ)
    (r : ℕ) (hr_gt : 4 / b0 < (r : ℚ))
    (hθ_r : 2 * (K0 : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 * (r : ℚ) / 4)
    (hq_r : (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ) < b0 * (r : ℚ) / 4 * (q : ℚ))
    (A : Finset V) (hA_sub : A ⊆ lowSet G q)
    (hA_def : ∀ a ∈ A, deficiency G q a ≤ (K0 : ℤ))
    (hA_nbr : ∀ a ∈ A, ∀ w ∈ G.neighborFinset a ∩ lowSet G q, deficiency G q w ≤ (K0 : ℤ))
    (hA_deg : ∀ a ∈ A, ((G.neighborFinset a ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
    (hA_part : ∀ a ∈ A, b0 * (q : ℚ) ≤ ((posPartners G q a ∩ lowSet G q).card : ℚ))
    (v : V) :
    (G.neighborFinset v ∩ A).card < r := by
  by_contra hge
  push Not at hge
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
  have hr_pos : 0 < r := by
    have : (0 : ℚ) < (r : ℚ) := lt_trans (by positivity) hr_gt
    exact_mod_cast this
  let e := (T.equivFinOfCardEq hT_card).symm
  let f : Fin r → Finset V := fun j => posPartners G q (e j).1 ∩ lowSet G q
  have hbonf := fin_bonferroni_card r f
  have hU_le : ((Finset.univ.biUnion f).card : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) := by
    have hsub : Finset.univ.biUnion f ⊆ lowSet G q := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨j, _, hj⟩
      exact (Finset.mem_inter.mp hj).2
    have hle : (Finset.univ.biUnion f).card ≤ Fpos G q :=
      le_trans (Finset.card_le_card hsub) (lowSet_card_le_Fpos G q)
    exact_mod_cast le_trans hle hFpos
  have hsum_ge : (r : ℚ) * (b0 * (q : ℚ)) ≤ ∑ j : Fin r, ((f j).card : ℚ) := by
    calc (r : ℚ) * (b0 * (q : ℚ))
        = ∑ _j : Fin r, (b0 * (q : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin r, ((f j).card : ℚ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact hA_part (e j).1 (mem_inter.mp (hT_sub (e j).2)).2
  have hinter_le : ∑ p : Fin r × Fin r,
        (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℚ) else 0) ≤
      (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2 + 2 * (K0 : ℚ) * θ * (q : ℚ)) := by
    have heach : ∀ p : Fin r × Fin r,
        (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℚ) else 0) ≤
        2 + (K0 : ℚ) ^ 2 + 2 * (K0 : ℚ) * θ * (q : ℚ) := by
      intro ⟨j1, j2⟩
      split_ifs with hlt
      · have hne_j : j1 ≠ j2 := ne_of_lt hlt
        have hne : (e j1).1 ≠ (e j2).1 := fun h => hne_j (e.injective (Subtype.ext h))
        have ha1 := hT_sub (e j1).2
        have ha2 := hT_sub (e j2).2
        have hv1 : G.Adj v (e j1).1 := adj_of_mem_nf (mem_inter.mp ha1).1
        have hv2 : G.Adj v (e j2).1 := adj_of_mem_nf (mem_inter.mp ha2).1
        have hv_mem : v ∈ G.neighborFinset (e j1).1 ∩ G.neighborFinset (e j2).1 :=
          mem_inter.mpr ⟨mem_nf_of_adj hv1.symm, mem_nf_of_adj hv2.symm⟩
        have hcod : 0 < codeg G (e j1).1 (e j2).1 := Finset.card_pos.mpr ⟨v, hv_mem⟩
        have h_c33 := common_zero_codeg_lows_le hfree q hmax hcard
          (hA_sub (mem_inter.mp ha1).2) (hA_sub (mem_inter.mp ha2).2) hne hcod
        have h_c33_q : ((f j1 ∩ f j2).card : ℚ) ≤
            2 + (K0 : ℚ) ^ 2 +
            ((K0 : ℚ) * ((G.neighborFinset (e j2).1 ∩ lowSet G q).card : ℚ) +
              (K0 : ℚ) * ((G.neighborFinset (e j1).1 ∩ lowSet G q).card : ℚ)) := by
          have hsub : f j1 ∩ f j2 ⊆ (lowSet G q).filter fun w =>
              w ≠ (e j1).1 ∧ w ≠ (e j2).1 ∧ codeg G (e j1).1 w = 0 ∧ codeg G (e j2).1 w = 0 := by
            intro w hw
            rw [mem_inter] at hw
            have hw1 := posPartners_low_nonhigh (hA_sub (mem_inter.mp ha1).2)
              (mem_inter.mp hw.1).1 (fun h => absurd (mem_highSet.mp h)
                (by have := mem_lowSet.mp (mem_inter.mp hw.1).2; omega))
            have hw2 := posPartners_low_nonhigh (hA_sub (mem_inter.mp ha2).2)
              (mem_inter.mp hw.2).1 (fun h => absurd (mem_highSet.mp h)
                (by have := mem_lowSet.mp (mem_inter.mp hw.2).2; omega))
            exact Finset.mem_filter.mpr ⟨(mem_inter.mp hw.1).2, hw1.1, hw2.1, hw1.2.2, hw2.2.2⟩
          have hle := le_trans (Finset.card_le_card hsub) h_c33
          have hcf_bd : ∀ a ∈ A, cfPos G q a ≤ K0 * (G.neighborFinset a ∩ lowSet G q).card := by
            intro a ha
            unfold cfPos
            calc ∑ w ∈ G.neighborFinset a, (deficiency G q w).toNat
                = ∑ w ∈ G.neighborFinset a ∩ lowSet G q, (deficiency G q w).toNat := by
                  rw [← Finset.sum_subset Finset.inter_subset_left]
                  intro w hw hnot
                  have hw_nlow : w ∉ lowSet G q := fun hl => hnot (mem_inter.mpr ⟨hw, hl⟩)
                  rw [mem_lowSet, not_lt] at hw_nlow
                  exact Int.toNat_of_nonpos hw_nlow
              _ ≤ ∑ _w ∈ G.neighborFinset a ∩ lowSet G q, K0 := by
                  refine Finset.sum_le_sum fun w hw => ?_
                  have := hA_nbr a ha w hw
                  omega
              _ = (G.neighborFinset a ∩ lowSet G q).card * K0 := by simp
              _ = K0 * (G.neighborFinset a ∩ lowSet G q).card := mul_comm _ _
          have hcf1 := hcf_bd (e j1).1 (mem_inter.mp ha1).2
          have hcf2 := hcf_bd (e j2).1 (mem_inter.mp ha2).2
          have hd1_nat : (deficiency G q (e j1).1).toNat ≤ K0 := by
            have := hA_def (e j1).1 (mem_inter.mp ha1).2; omega
          have hd2_nat : (deficiency G q (e j2).1).toNat ≤ K0 := by
            have := hA_def (e j2).1 (mem_inter.mp ha2).2; omega
          have h_nat : (f j1 ∩ f j2).card ≤ 2 + K0 ^ 2 +
              (K0 * (G.neighborFinset (e j2).1 ∩ lowSet G q).card +
                K0 * (G.neighborFinset (e j1).1 ∩ lowSet G q).card) := by
            have hmul : (deficiency G q (e j1).1).toNat * (deficiency G q (e j2).1).toNat ≤
                K0 * K0 := Nat.mul_le_mul hd1_nat hd2_nat
            have hsq : K0 * K0 = K0 ^ 2 := (sq K0).symm
            omega
          exact_mod_cast h_nat
        have hd1 := hA_deg (e j1).1 (mem_inter.mp ha1).2
        have hd2 := hA_deg (e j2).1 (mem_inter.mp ha2).2
        nlinarith [Nat.cast_nonneg (α := ℚ) K0]
      · positivity
    calc ∑ p : Fin r × Fin r, (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℚ) else 0)
        ≤ ∑ _p : Fin r × Fin r, (2 + (K0 : ℚ) ^ 2 + 2 * (K0 : ℚ) * θ * (q : ℚ)) :=
          Finset.sum_le_sum fun p _ => heach p
      _ = (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2 + 2 * (K0 : ℚ) * θ * (q : ℚ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hbonf_q : (∑ j : Fin r, ((f j).card : ℚ)) -
      (∑ p : Fin r × Fin r, (if p.1 < p.2 then ((f p.1 ∩ f p.2).card : ℚ) else 0)) ≤
      ((Finset.univ.biUnion f).card : ℚ) := by
    exact_mod_cast hbonf
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    have h1 : 0 < b0 * (r : ℚ) / 4 * (q : ℚ) := by nlinarith [Nat.cast_nonneg (α := ℚ) C_high]
    have h2 : 0 < b0 * (r : ℚ) / 4 := by positivity
    nlinarith
  have hbr_ge4 : 4 < (r : ℚ) * b0 := by rwa [div_lt_iff₀ hb0] at hr_gt
  nlinarith

/-- Independence of `L_eff` (Lemma 5.1 part 1). -/
lemma lightSet_indep_of {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ v, G.degree v ≤ q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (θ : ℚ) (hθ_pos : 0 < θ) (hθ_small : θ ≤ 1 / 8)
    (hθ_K0 : ((K0 : ℚ) + 2) * θ ≤ 1 / 4)
    (L : Finset V) (hL_sub : L ⊆ lightSet G q θ)
    (hL_nbr_K0 : ∀ l ∈ L, ∀ w ∈ G.neighborFinset l ∩ lowSet G q, deficiency G q w ≤ (K0 : ℤ))
    (hq300 : 300 ≤ q) (hCq : C_high + 1 ≤ q / 8) :
    G.IsIndepSet (L : Set V) := by
  intro l hl w hw hlw_ne hadj
  have hl_light := hL_sub hl
  have hw_light := hL_sub hw
  simp only [lightSet, mem_filter] at hl_light hw_light
  have hl_low := hl_light.1
  have hw_low := hw_light.1
  have hfl1 : deficiency G q l = 1 := hl_light.2.2.1
  have hfw1 : deficiency G q w = 1 := hw_light.2.2.1
  have hul_lt : 2 * triRegDeg G q l < q := hl_light.2.2.2
  have huw_lt : 2 * triRegDeg G q w < q := hw_light.2.2.2
  let U_reg := (G.neighborFinset l ∩ regSet G q).filter fun v =>
    ¬ ∃ z : V, G.Adj l z ∧ G.Adj v z
  have hU_card : (1 - θ) * (q : ℚ) - (17 + 2 * (C_high : ℚ)) ≤ (U_reg.card : ℚ) := by
    have hdR_ge : (1 - θ) * (q : ℚ) - (C_high : ℚ) ≤
        ((G.neighborFinset l ∩ regSet G q).card : ℚ) := by
      have hdeg_eq : G.degree l =
          (G.neighborFinset l ∩ regSet G q).card +
          (G.neighborFinset l ∩ lowSet G q).card +
          (G.neighborFinset l ∩ highSet G q).card := by
        rw [← card_neighborFinset_eq_degree]
        have h1 : G.neighborFinset l =
            (G.neighborFinset l ∩ regSet G q) ∪
            ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
          ext x
          simp only [mem_union, mem_inter, mem_neighborFinset, mem_regSet, mem_lowSet, mem_highSet]
          by_cases hx : G.Adj l x <;> (simp [hx]; try omega)
        have hd1 : Disjoint (G.neighborFinset l ∩ regSet G q)
            ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        have hd2 : Disjoint (G.neighborFinset l ∩ lowSet G q)
            (G.neighborFinset l ∩ highSet G q) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          simp only [mem_inter, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
      have hdeg_l : (G.degree l : ℚ) = (q : ℚ) := by
        unfold deficiency at hfl1
        exact_mod_cast (by omega : G.degree l = q)
      have hhigh_N : ((G.neighborFinset l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
      have hlow_N : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
        hl_light.2.1.le
      have hdeg_q : (G.degree l : ℚ) =
          ((G.neighborFinset l ∩ regSet G q).card : ℚ) +
          ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
          ((G.neighborFinset l ∩ highSet G q).card : ℚ) := by exact_mod_cast hdeg_eq
      linarith
    have hul_le : triRegDeg G q l ≤ 16 + C_high := by
      have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hl_low 1 (by omega)
      have hgap : q / 4 ≤ (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1 := by
        have hC_q : (C_high : ℚ) + 1 ≤ (q : ℚ) / 8 := by
          have h1 : C_high + 1 ≤ q / 8 := hCq
          have h2 : (q / 8 : ℕ) * 8 ≤ q := Nat.div_mul_le_self q 8
          have h3 : ((C_high + 1 : ℕ) : ℚ) * 8 ≤ (q : ℚ) := by
            exact_mod_cast le_trans (Nat.mul_le_mul_right 8 h1) h2
          push_cast at h3; linarith
        have hul_q2 : (2 * triRegDeg G q l : ℚ) ≤ (q : ℚ) := by
          exact_mod_cast (by omega : 2 * triRegDeg G q l ≤ q)
        have hul_q : (triRegDeg G q l : ℚ) ≤ (q : ℚ) / 2 := by linarith
        have hθq : θ * (q : ℚ) ≤ (q : ℚ) / 8 := by
          nlinarith [hθ_small, show (0 : ℚ) ≤ (q : ℚ) by positivity]
        have h1 : (q : ℚ) / 4 ≤ ((G.neighborFinset l ∩ regSet G q).card : ℚ) -
            (triRegDeg G q l : ℚ) - 1 := by linarith
        have h2 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
          have := Nat.div_mul_le_self q 4
          have hq4 : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast this
          linarith
        have h3 : ((q / 4 : ℕ) : ℤ) + (triRegDeg G q l : ℤ) + 1 ≤
            ((G.neighborFinset l ∩ regSet G q).card : ℤ) := by
          exact_mod_cast (by linarith : ((q / 4 : ℕ) : ℚ) + (triRegDeg G q l : ℚ) + 1 ≤
            ((G.neighborFinset l ∩ regSet G q).card : ℚ))
        omega
      have hmul : triRegDeg G q l * (q / 4) ≤ 1 * (q + 1) + 2 * q + C_high :=
        le_trans (Nat.mul_le_mul_left _ hgap) hdich
      have hq4_pos : 0 < q / 4 := by omega
      have hmul2 : triRegDeg G q l * (q / 4) ≤ (16 + C_high) * (q / 4) := by
        have : 3 * q + 1 ≤ 16 * (q / 4) := by omega
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul2 hq4_pos
    have hU_eq : U_reg = (G.neighborFinset l ∩ regSet G q) \
        ((G.neighborFinset l ∩ regSet G q).filter fun v => ∃ z : V, G.Adj l z ∧ G.Adj v z) := by
      ext v; simp [U_reg]; tauto
    have hU_c : U_reg.card = (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l := by
      rw [hU_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      rfl
    have hul_q : (triRegDeg G q l : ℚ) ≤ 16 + (C_high : ℚ) := by exact_mod_cast hul_le
    have hU_q : ((G.neighborFinset l ∩ regSet G q).card : ℚ) - (triRegDeg G q l : ℚ) ≤
        (U_reg.card : ℚ) := by
      rw [hU_c]
      have : ((G.neighborFinset l ∩ regSet G q).card : ℤ) - (triRegDeg G q l : ℤ) ≤
          (((G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l : ℕ) : ℤ) := by omega
      exact_mod_cast this
    linarith
  have hcov : ∀ v ∈ U_reg, ∃ z ∈ posPartners G q w, G.Adj v z ∧ z ≠ l := by
    intro v hv
    have hv_inter := (Finset.mem_filter.mp hv).1
    have hv_untri := (Finset.mem_filter.mp hv).2
    have hlv : G.Adj l v := adj_of_mem_nf (mem_inter.mp hv_inter).1
    have hfv : deficiency G q v = 0 := mem_regSet.mp (mem_inter.mp hv_inter).2
    have hwv_ne : w ≠ v := by
      rintro rfl
      have := mem_regSet.mp (mem_inter.mp hv_inter).2
      have := mem_lowSet.mp hw_low
      omega
    have hwv_nadj : ¬ G.Adj w v := fun hadj2 => hv_untri ⟨w, hadj, hadj2.symm⟩
    have hcod_wv : codeg G w v = 1 := by
      have hm : l ∈ G.neighborFinset w ∩ G.neighborFinset v :=
        mem_inter.mpr ⟨mem_nf_of_adj hadj.symm, mem_nf_of_adj hlv.symm⟩
      exact le_antisymm (hfree w v hwv_ne) (Finset.card_pos.mpr ⟨l, hm⟩)
    have hZwv : ZMat G q w v = 0 := by
      rw [ZMat_offDiag G q hwv_ne, ite_eq_right hwv_nadj, hcod_wv]
      norm_num
    have hcomm := congrFun (congrFun (BMat_mul_ZMat_comm G q) w) v
    have hBw_zero : 0 ≤ (BMat G q * ZMat G q) w v := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      have hBwl : BMat G q w l = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, hlw_ne.symm, hadj.symm]
      have hZlv : ZMat G q l v = 0 := by
        have hcod : codeg G l v = 0 := by
          rw [codeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
          exact hv_untri ⟨z, hz.1, hz.2⟩
        rw [ZMat_offDiag G q (G.ne_of_adj hlv), ite_eq_left hlv, hfl1, hfv, hcod]
        norm_num
      rw [hBwl, hZlv, mul_zero, zero_add]
      refine Finset.sum_nonneg fun z hz => ?_
      have hzl : z ≠ l := (Finset.mem_erase.mp hz).1
      by_cases hzw : z = w
      · subst hzw; rw [hZwv, mul_zero]
      · by_cases hadj2 : G.Adj w z
        · have hzv_ne : z ≠ v := fun h => hwv_nadj (h ▸ hadj2)
          have hzv_nadj : ¬ G.Adj z v := fun hadj3 => by
            have hm1 : l ∈ G.neighborFinset w ∩ G.neighborFinset v :=
              mem_inter.mpr ⟨mem_nf_of_adj hadj.symm, mem_nf_of_adj hlv.symm⟩
            have hm2 : z ∈ G.neighborFinset w ∩ G.neighborFinset v :=
              mem_inter.mpr ⟨mem_nf_of_adj hadj2, mem_nf_of_adj hadj3.symm⟩
            have h2 := Finset.one_lt_card.mpr ⟨l, hm1, z, hm2, hzl.symm⟩
            exact absurd (hfree w v hwv_ne) (by omega)
          have hZ_nn : 0 ≤ ZMat G q z v := by
            rw [ZMat_offDiag G q hzv_ne, ite_eq_right hzv_nadj]
            have hcod : (codeg G z v : ℚ) ≤ 1 := by exact_mod_cast hfree z v hzv_ne
            linarith
          have hB_nn : 0 ≤ BMat G q w z := by
            simp [BMat, SimpleGraph.adjMatrix_apply, Ne.symm hzw, hadj2]
          exact mul_nonneg hB_nn hZ_nn
        · have hB_zero : BMat G q w z = 0 := by
            simp [BMat, SimpleGraph.adjMatrix_apply, Ne.symm hzw, hadj2]
          rw [hB_zero, zero_mul]
    have hZB_nn : 0 ≤ (ZMat G q * BMat G q) w v := by rw [← hcomm]; exact hBw_zero
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hZB_nn
    have hZwl_le : ZMat G q w l * BMat G q l v ≤ -1 := by
      have hZwl : ZMat G q w l ≤ -1 := by
        rw [ZMat_offDiag G q hlw_ne.symm, ite_eq_left hadj.symm, hfw1, hfl1]
        have hcod0 : 0 ≤ (codeg G w l : ℚ) := Nat.cast_nonneg _
        push_cast
        linarith
      have hBlv : BMat G q l v = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, G.ne_of_adj hlv, hlv]
      rw [hBlv, mul_one]; exact hZwl
    have hpos_sum : 1 ≤ ∑ z ∈ Finset.univ.erase l, ZMat G q w z * BMat G q z v := by linarith
    have hex : ∃ z ∈ Finset.univ.erase l, 0 < ZMat G q w z * BMat G q z v := by
      by_contra hno; push Not at hno
      have hle0 : ∑ z ∈ Finset.univ.erase l, ZMat G q w z * BMat G q z v ≤ 0 :=
        Finset.sum_nonpos hno
      linarith
    rcases hex with ⟨z, hz_mem, hz_pos⟩
    have hzl : z ≠ l := (Finset.mem_erase.mp hz_mem).1
    have hBzv_nn : 0 ≤ BMat G q z v := by
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      by_cases hzv : z = v
      · subst hzv; simp [hfv]
      · simp [hzv]; split_ifs <;> norm_num
    have hBzv_pos : 0 < BMat G q z v := by
      by_contra hle
      have h0 : BMat G q z v = 0 := le_antisymm (not_lt.mp hle) hBzv_nn
      rw [h0, mul_zero] at hz_pos
      exact lt_irrefl 0 hz_pos
    have hvz : G.Adj v z := by
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
        Matrix.diagonal_apply] at hBzv_pos
      by_cases hzv : z = v
      · subst hzv; simp [hfv] at hBzv_pos
      · simp only [hzv, ↓reduceIte, add_zero] at hBzv_pos
        split_ifs at hBzv_pos with hadj3
        · exact hadj3.symm
        · exact absurd hBzv_pos (by norm_num)
    have hZwz_pos : 0 < ZMat G q w z := by
      by_contra hle
      have hmul := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hBzv_nn
      linarith
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hZwz_pos⟩, hvz, hzl⟩
  let f : V → V := fun v => if hv : v ∈ U_reg then (hcov v hv).choose else l
  have hf : ∀ v ∈ U_reg, f v ∈ posPartners G q w ∧ G.Adj v (f v) ∧ f v ≠ l := fun v hv => by
    dsimp only [f]
    rw [dite_eq_left hv]
    exact (hcov v hv).choose_spec
  have hinj : Set.InjOn f (U_reg : Set V) := by
    intro v1 hv1 v2 hv2 heq
    by_contra hne
    have h1 := hf v1 hv1
    have h2 := hf v2 hv2
    have hv1l : G.Adj l v1 :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp hv1).1).1 |> adj_of_mem_nf
    have hv2l : G.Adj l v2 :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1 |> adj_of_mem_nf
    have hmem1 : v1 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) :=
      mem_inter.mpr ⟨mem_nf_of_adj hv1l, mem_nf_of_adj h1.2.1.symm⟩
    have hmem2 : v2 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) :=
      mem_inter.mpr ⟨mem_nf_of_adj hv2l, mem_nf_of_adj (heq ▸ h2.2.1.symm)⟩
    have h2card := Finset.one_lt_card.mpr ⟨v1, hmem1, v2, hmem2, hne⟩
    exact absurd (hfree l (f v1) h1.2.2.symm) (by omega)
  have himg : U_reg.image f ⊆ posPartners G q w := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    exact (hf v hv).1
  have hU_le_Pw : U_reg.card ≤ (posPartners G q w).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hPw_bd := (posPartners_low_card_bounds hfree q hmax hcard hw_low).2
  have hcf_bd : cf G q w ≤ (K0 : ℤ) * ((G.neighborFinset w ∩ lowSet G q).card : ℤ) := by
    have h1 : cf G q w ≤ (cfPos G q w : ℤ) := cf_le_cfPos G q w
    have h2 : cfPos G q w ≤ K0 * (G.neighborFinset w ∩ lowSet G q).card := by
      unfold cfPos
      calc ∑ x ∈ G.neighborFinset w, (deficiency G q x).toNat
          = ∑ x ∈ G.neighborFinset w ∩ lowSet G q, (deficiency G q x).toNat := by
            have hsub : G.neighborFinset w ∩ lowSet G q ⊆ G.neighborFinset w :=
              Finset.inter_subset_left
            rw [← Finset.sum_subset hsub]
            intro x hx hnot
            have hx_nlow : x ∉ lowSet G q := fun hlx => hnot (mem_inter.mpr ⟨hx, hlx⟩)
            rw [mem_lowSet, not_lt] at hx_nlow
            exact Int.toNat_of_nonpos hx_nlow
        _ ≤ ∑ _x ∈ G.neighborFinset w ∩ lowSet G q, K0 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have := hL_nbr_K0 w hw x hx
            omega
        _ = (G.neighborFinset w ∩ lowSet G q).card * K0 := by simp
        _ = K0 * (G.neighborFinset w ∩ lowSet G q).card := mul_comm _ _
    omega
  have huw_le : triRegDeg G q w ≤ 16 + C_high := by
    have hdR_w : (1 - θ) * (q : ℚ) - (C_high : ℚ) ≤
        ((G.neighborFinset w ∩ regSet G q).card : ℚ) := by
      have hdeg_eq : G.degree w =
          (G.neighborFinset w ∩ regSet G q).card +
          (G.neighborFinset w ∩ lowSet G q).card +
          (G.neighborFinset w ∩ highSet G q).card := by
        rw [← card_neighborFinset_eq_degree]
        have h1 : G.neighborFinset w =
            (G.neighborFinset w ∩ regSet G q) ∪
            ((G.neighborFinset w ∩ lowSet G q) ∪ (G.neighborFinset w ∩ highSet G q)) := by
          ext x
          simp only [mem_union, mem_inter, mem_neighborFinset, mem_regSet, mem_lowSet, mem_highSet]
          by_cases hx : G.Adj w x <;> (simp [hx]; try omega)
        have hd1 : Disjoint (G.neighborFinset w ∩ regSet G q)
            ((G.neighborFinset w ∩ lowSet G q) ∪ (G.neighborFinset w ∩ highSet G q)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        have hd2 : Disjoint (G.neighborFinset w ∩ lowSet G q)
            (G.neighborFinset w ∩ highSet G q) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_inter, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
      have hdeg_w : (G.degree w : ℚ) = (q : ℚ) := by
        unfold deficiency at hfw1
        exact_mod_cast (by omega : G.degree w = q)
      have hhigh_N : ((G.neighborFinset w ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
      have hlow_N : ((G.neighborFinset w ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
        hw_light.2.1.le
      have hdeg_q : (G.degree w : ℚ) =
          ((G.neighborFinset w ∩ regSet G q).card : ℚ) +
          ((G.neighborFinset w ∩ lowSet G q).card : ℚ) +
          ((G.neighborFinset w ∩ highSet G q).card : ℚ) := by exact_mod_cast hdeg_eq
      linarith
    have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hw_low 1 (by omega)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    have hC_q : (C_high : ℚ) + 1 ≤ (q : ℚ) / 8 := by
      have h1 : C_high + 1 ≤ q / 8 := hCq
      have h2 : (q / 8 : ℕ) * 8 ≤ q := Nat.div_mul_le_self q 8
      have h3 : ((C_high + 1 : ℕ) : ℚ) * 8 ≤ (q : ℚ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right 8 h1) h2
      push_cast at h3; linarith
    have hθ14 : θ ≤ 1 / 4 := by linarith [hθ_small]
    have hgap : q / 4 ≤ (G.neighborFinset w ∩ regSet G q).card - triRegDeg G q w - 1 := by
      have huw_q : (triRegDeg G q w : ℚ) ≤ (q : ℚ) / 2 := by
        have : (2 * triRegDeg G q w : ℚ) ≤ (q : ℚ) := by exact_mod_cast huw_lt.le
        linarith
      have hθq : θ * (q : ℚ) ≤ (q : ℚ) / 8 := by
        nlinarith [hθ_small, hq_pos.le]
      have h1 : (q : ℚ) / 4 ≤ ((G.neighborFinset w ∩ regSet G q).card : ℚ) -
          (triRegDeg G q w : ℚ) - 1 := by linarith
      have h2 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
        have := Nat.div_mul_le_self q 4
        have hq4 : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast this
        linarith
      have h3 : ((q / 4 : ℕ) : ℤ) + (triRegDeg G q w : ℤ) + 1 ≤
          ((G.neighborFinset w ∩ regSet G q).card : ℤ) := by
        exact_mod_cast (by linarith : ((q / 4 : ℕ) : ℚ) + (triRegDeg G q w : ℚ) + 1 ≤
          ((G.neighborFinset w ∩ regSet G q).card : ℚ))
      omega
    have hmul : triRegDeg G q w * (q / 4) ≤ 1 * (q + 1) + 2 * q + C_high :=
      le_trans (Nat.mul_le_mul_left _ hgap) hdich
    have hq8 : 80 ≤ q := by omega
    have hq4_pos : 0 < q / 4 := by omega
    have hmul2 : triRegDeg G q w * (q / 4) ≤ (16 + C_high) * (q / 4) := by
      have hC_mul : C_high ≤ C_high * (q / 4) := Nat.le_mul_of_pos_right C_high hq4_pos
      have : 3 * q + 1 ≤ 16 * (q / 4) := by omega
      nlinarith only [hmul, this, hC_mul]
    exact Nat.le_of_mul_le_mul_right hmul2 hq4_pos
  have htri_w : 2 * triCount G w ≤
      triRegDeg G q w + (G.neighborFinset w ∩ lowSet G q).card +
        (G.neighborFinset w ∩ highSet G q).card := by
    have h2t := (two_mul_triCount_between_triRegDeg hfree (q := q) (l := w)).2
    exact h2t
  have hPw_q : ((posPartners G q w).card : ℚ) ≤
      1 + ((K0 : ℚ) + 1) * θ * (q : ℚ) + (16 + 3 * (C_high : ℚ)) := by
    have h1 : ((posPartners G q w).card : ℤ) ≤
        0 * (q : ℤ) + 1 + cf G q w + 2 * (triCount G w : ℤ) + ((highSet G q).card : ℤ) := by
      rw [hfw1] at hPw_bd; exact hPw_bd
    have hhigh_N : (G.neighborFinset w ∩ highSet G q).card ≤ C_high :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hhigh_q : (highSet G q).card ≤ C_high := hhigh
    have hlow_q : ((G.neighborFinset w ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) := hw_light.2.1.le
    have h2 : ((posPartners G q w).card : ℚ) ≤
        1 + (K0 : ℚ) * ((G.neighborFinset w ∩ lowSet G q).card : ℚ) +
        (triRegDeg G q w : ℚ) + ((G.neighborFinset w ∩ lowSet G q).card : ℚ) +
        ((G.neighborFinset w ∩ highSet G q).card : ℚ) + ((highSet G q).card : ℚ) := by
      have h2z : ((posPartners G q w).card : ℤ) ≤
          1 + (K0 : ℤ) * ((G.neighborFinset w ∩ lowSet G q).card : ℤ) +
          (triRegDeg G q w : ℤ) + ((G.neighborFinset w ∩ lowSet G q).card : ℤ) +
          ((G.neighborFinset w ∩ highSet G q).card : ℤ) + ((highSet G q).card : ℤ) := by omega
      exact_mod_cast h2z
    have hK0_nn : 0 ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have huw_q : (triRegDeg G q w : ℚ) ≤ 16 + (C_high : ℚ) := by exact_mod_cast huw_le
    have hhn_q : ((G.neighborFinset w ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
      exact_mod_cast hhigh_N
    have hhq_q : ((highSet G q).card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh_q
    nlinarith only [h2, hlow_q, hK0_nn, huw_q, hhn_q, hhq_q, hθ_pos]
  have hU_le_Pw_q : (U_reg.card : ℚ) ≤ ((posPartners G q w).card : ℚ) := by
    exact_mod_cast hU_le_Pw
  have hKθq : ((K0 : ℚ) + 2) * θ * (q : ℚ) ≤ (q : ℚ) / 4 :=
    (mul_le_mul_of_nonneg_right hθ_K0 (Nat.cast_nonneg q)).trans_eq (by ring)
  have hC_q8 : (C_high : ℚ) + 1 ≤ (q : ℚ) / 8 := by
    have h2 : (q / 8 : ℕ) * 8 ≤ q := Nat.div_mul_le_self q 8
    have h3 : ((C_high + 1 : ℕ) : ℚ) * 8 ≤ (q : ℚ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right 8 hCq) h2
    push_cast at h3; linarith only [h3]
  have hq300_q : (300 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq300
  nlinarith only [hU_card, hPw_q, hU_le_Pw_q, hKθq, hC_q8, hq300_q]

/-- Bounds on low neighbors, triangles, positive partners, and zero-codegree low partners for
any vertex in an independent light set `L`. -/
lemma lightSet_bounds_of {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ v, G.degree v ≤ q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (θ : ℚ) (_hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 8)
    (L : Finset V) (hL_sub : L ⊆ lightSet G q θ) (hL_indep : G.IsIndepSet (L : Set V))
    (hL_nbr_K0 : ∀ l ∈ L, ∀ w ∈ G.neighborFinset l ∩ lowSet G q, deficiency G q w ≤ (K0 : ℤ))
    (C_nl : ℕ) (hnl : ∀ l ∈ L, (G.neighborFinset l ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hq80 : 80 ≤ q) (hCq : C_high + 1 ≤ q / 8)
    {l : V} (hl : l ∈ L) :
    (G.neighborFinset l ∩ lowSet G q).card ≤ C_nl ∧
    triCount G l ≤ 16 + C_high + C_nl ∧
    (posPartners G q l).card ≤ 1 + (K0 + 1) * C_nl + 16 + 3 * C_high ∧
    ((lowSet G q).filter fun w => w ≠ l ∧ codeg G l w = 0).card ≤
      C_nl + (posPartners G q l).card := by
  have hl_light := hL_sub hl
  simp only [lightSet, mem_filter] at hl_light
  have hl_low := hl_light.1
  have hfl1 : deficiency G q l = 1 := hl_light.2.2.1
  have hul_lt : 2 * triRegDeg G q l < q := hl_light.2.2.2
  have hlow_nbr : (G.neighborFinset l ∩ lowSet G q).card ≤ C_nl := by
    have hsub : G.neighborFinset l ∩ lowSet G q ⊆ G.neighborFinset l ∩ (lowSet G q \ L) := by
      intro w hw
      rw [mem_inter] at hw
      refine mem_inter.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, fun hwL => ?_⟩⟩
      exact hL_indep hl hwL (G.ne_of_adj (adj_of_mem_nf hw.1)) (adj_of_mem_nf hw.1)
    exact le_trans (Finset.card_le_card hsub) (hnl l hl)
  have hul_le : triRegDeg G q l ≤ 16 + C_high := by
    have hdR_ge : (1 - θ) * (q : ℚ) - (C_high : ℚ) ≤
        ((G.neighborFinset l ∩ regSet G q).card : ℚ) := by
      have hdeg_eq : G.degree l =
          (G.neighborFinset l ∩ regSet G q).card +
          (G.neighborFinset l ∩ lowSet G q).card +
          (G.neighborFinset l ∩ highSet G q).card := by
        rw [← card_neighborFinset_eq_degree]
        have h1 : G.neighborFinset l =
            (G.neighborFinset l ∩ regSet G q) ∪
            ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
          ext x
          simp only [mem_union, mem_inter, mem_neighborFinset, mem_regSet, mem_lowSet, mem_highSet]
          by_cases hx : G.Adj l x <;> (simp [hx]; try omega)
        have hd1 : Disjoint (G.neighborFinset l ∩ regSet G q)
            ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        have hd2 : Disjoint (G.neighborFinset l ∩ lowSet G q)
            (G.neighborFinset l ∩ highSet G q) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          simp only [mem_inter, mem_lowSet, mem_highSet] at hx1 hx2
          omega
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
      have hdeg_l : (G.degree l : ℚ) = (q : ℚ) := by
        unfold deficiency at hfl1
        exact_mod_cast (by omega : G.degree l = q)
      have hhigh_N : ((G.neighborFinset l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
      have hlow_N : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
        hl_light.2.1.le
      have hdeg_q : (G.degree l : ℚ) =
          ((G.neighborFinset l ∩ regSet G q).card : ℚ) +
          ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
          ((G.neighborFinset l ∩ highSet G q).card : ℚ) := by exact_mod_cast hdeg_eq
      linarith
    have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hl_low 1 (by omega)
    have hgap : q / 4 ≤ (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1 := by
      have hul_q2 : (2 * triRegDeg G q l : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast (by omega : 2 * triRegDeg G q l ≤ q)
      have hul_q : (triRegDeg G q l : ℚ) ≤ (q : ℚ) / 2 := by linarith
      have hC_q : (C_high : ℚ) + 1 ≤ (q : ℚ) / 8 := by
        have h1 : C_high + 1 ≤ q / 8 := hCq
        have h2 : (q / 8 : ℕ) * 8 ≤ q := Nat.div_mul_le_self q 8
        have h3 : ((C_high + 1 : ℕ) : ℚ) * 8 ≤ (q : ℚ) := by
          exact_mod_cast le_trans (Nat.mul_le_mul_right 8 h1) h2
        push_cast at h3; linarith
      have hθq : θ * (q : ℚ) ≤ (q : ℚ) / 8 := by
        nlinarith [hθ_le, show (0 : ℚ) ≤ (q : ℚ) by positivity]
      have h1 : (q : ℚ) / 4 ≤ ((G.neighborFinset l ∩ regSet G q).card : ℚ) -
          (triRegDeg G q l : ℚ) - 1 := by linarith
      have h2 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
        have := Nat.div_mul_le_self q 4
        have hq4 : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast this
        linarith
      have h3 : ((q / 4 : ℕ) : ℤ) + (triRegDeg G q l : ℤ) + 1 ≤
          ((G.neighborFinset l ∩ regSet G q).card : ℤ) := by
        exact_mod_cast (by linarith : ((q / 4 : ℕ) : ℚ) + (triRegDeg G q l : ℚ) + 1 ≤
          ((G.neighborFinset l ∩ regSet G q).card : ℚ))
      omega
    have hmul : triRegDeg G q l * (q / 4) ≤ 1 * (q + 1) + 2 * q + C_high :=
      le_trans (Nat.mul_le_mul_left _ hgap) hdich
    have hq4_pos : 0 < q / 4 := by omega
    have hmul2 : triRegDeg G q l * (q / 4) ≤ (16 + C_high) * (q / 4) := by
      have : 3 * q + 1 ≤ 16 * (q / 4) := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul2 hq4_pos
  have htri_2 : 2 * triCount G l ≤
      triRegDeg G q l + (G.neighborFinset l ∩ lowSet G q).card +
        (G.neighborFinset l ∩ highSet G q).card :=
    (two_mul_triCount_between_triRegDeg hfree (q := q) (l := l)).2
  have hhigh_N : (G.neighborFinset l ∩ highSet G q).card ≤ C_high :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
  have htri_bd : triCount G l ≤ 16 + C_high + C_nl := by omega
  have hPw_bd := (posPartners_low_card_bounds hfree q hmax hcard hl_low).2
  have hcf_bd : cf G q l ≤ (K0 : ℤ) * (C_nl : ℤ) := by
    have h1 : cf G q l ≤ (cfPos G q l : ℤ) := cf_le_cfPos G q l
    have h2 : cfPos G q l ≤ K0 * C_nl := by
      unfold cfPos
      calc ∑ x ∈ G.neighborFinset l, (deficiency G q x).toNat
          = ∑ x ∈ G.neighborFinset l ∩ lowSet G q, (deficiency G q x).toNat := by
            have hsub : G.neighborFinset l ∩ lowSet G q ⊆ G.neighborFinset l :=
              Finset.inter_subset_left
            rw [← Finset.sum_subset hsub]
            intro x hx hnot
            have hx_nlow : x ∉ lowSet G q := fun hlx => hnot (mem_inter.mpr ⟨hx, hlx⟩)
            rw [mem_lowSet, not_lt] at hx_nlow
            exact Int.toNat_of_nonpos hx_nlow
        _ ≤ ∑ _x ∈ G.neighborFinset l ∩ lowSet G q, K0 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have := hL_nbr_K0 l hl x hx
            omega
        _ = (G.neighborFinset l ∩ lowSet G q).card * K0 := by simp
        _ ≤ C_nl * K0 := Nat.mul_le_mul_right K0 hlow_nbr
        _ = K0 * C_nl := mul_comm _ _
    omega
  have hpos_bd : (posPartners G q l).card ≤ 1 + (K0 + 1) * C_nl + 16 + 3 * C_high := by
    rw [hfl1] at hPw_bd
    have hhigh_q : (highSet G q).card ≤ C_high := hhigh
    have h_mul : (K0 : ℤ) * (C_nl : ℤ) ≤ ((K0 * C_nl : ℕ) : ℤ) := by push_cast; rfl
    nlinarith
  have hzero_bd : ((lowSet G q).filter fun w => w ≠ l ∧ codeg G l w = 0).card ≤
      C_nl + (posPartners G q l).card := by
    have hsub : ((lowSet G q).filter fun w => w ≠ l ∧ codeg G l w = 0) ⊆
        (G.neighborFinset l ∩ lowSet G q) ∪ posPartners G q l := by
      intro w hw
      simp only [mem_filter, mem_union, mem_inter, mem_neighborFinset] at hw ⊢
      by_cases hadj : G.Adj l w
      · exact Or.inl ⟨hadj, hw.1⟩
      · right
        simp only [posPartners, mem_filter, mem_univ, true_and]
        rw [ZMat_offDiag G q hw.2.1.symm, ite_eq_right hadj, hw.2.2]
        norm_num
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  exact ⟨hlow_nbr, htri_bd, hpos_bd, hzero_bd⟩

end Section5

end Erdos60Ws45
