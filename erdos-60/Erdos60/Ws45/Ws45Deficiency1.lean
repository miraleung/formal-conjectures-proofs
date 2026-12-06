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

/-!
# Deficiency Analysis and Bounded Structure for Erdős Problem 60 Disproof (WS45)

Proves Sections 3–6 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`) (Lemmas 3.1, 3.2, 4.1, 4.2, 5.1, 5.2, 6.1),
culminating in `exists_bounded_structure`.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Section3

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma adj_of_mem_nf {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (h : w ∈ G.neighborFinset v) : G.Adj v w := (mem_neighborFinset G v w).mp h

omit [DecidableEq V] in
lemma mem_nf_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (h : G.Adj v w) : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr h

lemma mem_lowSet {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {v : V} :
    v ∈ lowSet G q ↔ 0 < deficiency G q v := by
  simp [lowSet]

lemma mem_regSet {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {v : V} :
    v ∈ regSet G q ↔ deficiency G q v = 0 := by
  simp [regSet]

lemma mem_highSet {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {v : V} :
    v ∈ highSet G q ↔ deficiency G q v < 0 := by
  simp [highSet]

lemma deficiency_ge_neg_one {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hmax : ∀ v, G.degree v ≤ q + 2) (v : V) :
    -1 ≤ deficiency G q v := by
  have hv := hmax v
  unfold deficiency
  omega

lemma highSet_eq_neg_one {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hmax : ∀ v, G.degree v ≤ q + 2) {v : V} :
    v ∈ highSet G q ↔ deficiency G q v = -1 := by
  rw [mem_highSet]
  have hge := deficiency_ge_neg_one hmax v
  omega

lemma not_mem_highSet_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {v : V}
    (hv : v ∉ highSet G q) : 0 ≤ deficiency G q v := by
  rw [mem_highSet] at hv
  omega

lemma lowSet_card_le_Fpos (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (lowSet G q).card ≤ Fpos G q := by
  unfold Fpos
  calc (lowSet G q).card
      = ∑ _v ∈ lowSet G q, 1 := by simp
    _ ≤ ∑ v ∈ lowSet G q, (deficiency G q v).toNat := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [mem_lowSet] at hv
        omega
    _ ≤ ∑ v : V, (deficiency G q v).toNat :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma cf_le_cfPos (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) :
    cf G q v ≤ (cfPos G q v : ℤ) := by
  unfold cf cfPos
  push_cast
  refine Finset.sum_le_sum fun w _ => ?_
  omega

lemma cfPos_sub_high_le_cf {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hmax : ∀ v, G.degree v ≤ q + 2) (v : V) :
    (cfPos G q v : ℤ) - ((G.neighborFinset v ∩ highSet G q).card : ℤ) ≤ cf G q v := by
  unfold cfPos cf
  have hcard : ((G.neighborFinset v ∩ highSet G q).card : ℤ) =
      ∑ w ∈ G.neighborFinset v, if w ∈ highSet G q then (1 : ℤ) else 0 := by
    have : G.neighborFinset v ∩ highSet G q = (G.neighborFinset v).filter (· ∈ highSet G q) := by
      ext w; simp
    rw [this, Finset.card_filter, Nat.cast_sum]
    simp
  rw [hcard]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : w ∈ highSet G q
  · have hfw := (highSet_eq_neg_one hmax).mp hw
    simp [hw, hfw]
  · have hge := not_mem_highSet_nonneg hw
    simp [hw]
    omega

lemma sum_cfPos_neighbor_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) :
    ∑ x ∈ G.neighborFinset l, cfPos G q x ≤
      (deficiency G q l).toNat * G.degree l + Fpos G q := by
  unfold cfPos
  have hswap : ∑ x ∈ G.neighborFinset l, ∑ y ∈ G.neighborFinset x, (deficiency G q y).toNat =
      ∑ y : V, (deficiency G q y).toNat * (G.neighborFinset l ∩ G.neighborFinset y).card := by
    have h1 : ∀ x ∈ G.neighborFinset l,
        ∑ y ∈ G.neighborFinset x, (deficiency G q y).toNat =
        ∑ y : V, if G.Adj x y then (deficiency G q y).toNat else 0 := fun x _ => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : (∑ x ∈ G.neighborFinset l, if G.Adj x y then (deficiency G q y).toNat else 0) =
        ∑ _x ∈ (G.neighborFinset l).filter (fun x => G.Adj x y), (deficiency G q y).toNat := by
      rw [Finset.sum_filter]
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hflt : (G.neighborFinset l).filter (fun x => G.Adj x y) =
        G.neighborFinset l ∩ G.neighborFinset y := by
      ext x; simp [adj_comm]
    rw [hflt]
    simp only [Nat.cast_id]
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hl : (G.neighborFinset l ∩ G.neighborFinset l).card = G.degree l := by
    rw [Finset.inter_self, card_neighborFinset_eq_degree]
  rw [hl]
  refine Nat.add_le_add_left ?_ _
  calc ∑ y ∈ Finset.univ.erase l,
        (deficiency G q y).toNat * (G.neighborFinset l ∩ G.neighborFinset y).card
      ≤ ∑ y ∈ Finset.univ.erase l, (deficiency G q y).toNat * 1 := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hly : l ≠ y := (Finset.mem_erase.mp hy).1.symm
        exact Nat.mul_le_mul_left _ (hfree l y hly)
    _ ≤ Fpos G q := by
        simp only [mul_one]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma ZMat_is_int (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (u v : V) :
    ∃ z : ℤ, ZMat G q u v = (z : ℚ) := by
  by_cases huv : u = v
  · subst huv
    rw [ZMat_diag]
    exact ⟨deficiency G q u - deficiency G q u ^ 2, by push_cast; ring⟩
  · rw [ZMat_offDiag G q huv]
    refine ⟨1 - (codeg G u v : ℤ) -
      (if G.Adj u v then deficiency G q u + deficiency G q v else 0), ?_⟩
    split_ifs <;> push_cast <;> ring

lemma posPartners_card_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (v : V) :
    ((posPartners G q v).card : ℚ) ≤ ∑ w ∈ posPartners G q v, ZMat G q v w := by
  have h1 : ((posPartners G q v).card : ℚ) = ∑ _w ∈ posPartners G q v, (1 : ℚ) := by simp
  rw [h1]
  refine Finset.sum_le_sum fun w hw => ?_
  simp only [posPartners, mem_filter, mem_univ, true_and] at hw
  obtain ⟨z, hz⟩ := ZMat_is_int G q v w
  rw [hz] at hw ⊢
  have hz_pos : (0 : ℤ) < z := by exact_mod_cast hw
  have hz_ge : (1 : ℤ) ≤ z := by omega
  exact_mod_cast hz_ge

lemma not_mem_posPartners_self {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (v : V) :
    v ∉ posPartners G q v := by
  simp only [posPartners, mem_filter, mem_univ, true_and, not_lt]
  rw [ZMat_diag]
  have h1 : (0 : ℤ) ≤ deficiency G q v ^ 2 - deficiency G q v := by
    nlinarith [sq_nonneg (deficiency G q v), sq_nonneg (deficiency G q v - 1)]
  have h2 : (deficiency G q v : ℚ) - (deficiency G q v : ℚ) ^ 2 ≤ 0 := by
    have : (0 : ℚ) ≤ ((deficiency G q v ^ 2 - deficiency G q v : ℤ) : ℚ) := by exact_mod_cast h1
    push_cast at this
    linarith
  exact h2

lemma posPartners_low_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hfree : C4Free G) {q : ℕ} (hmax : ∀ v, G.degree v ≤ q + 2) {l : V}
    (hl : l ∈ lowSet G q) (w : V) :
    ZMat G q l w ≤ 1 := by
  by_cases hlw : l = w
  · subst hlw
    rw [ZMat_diag]
    have h1 : (deficiency G q l : ℚ) - (deficiency G q l : ℚ) ^ 2 ≤ 0 := by
      have : (0 : ℤ) ≤ deficiency G q l ^ 2 - deficiency G q l := by
        nlinarith [sq_nonneg (deficiency G q l - 1)]
      have : (0 : ℚ) ≤ ((deficiency G q l ^ 2 - deficiency G q l : ℤ) : ℚ) := by
        exact_mod_cast this
      push_cast at this; linarith
    linarith
  · rw [ZMat_offDiag G q hlw]
    have hfl : 1 ≤ deficiency G q l := by rw [mem_lowSet] at hl; omega
    have hfw : -1 ≤ deficiency G q w := deficiency_ge_neg_one hmax w
    have hcod : (0 : ℚ) ≤ (codeg G l w : ℚ) := Nat.cast_nonneg _
    split_ifs with hadj
    · have : (0 : ℤ) ≤ deficiency G q l + deficiency G q w := by omega
      have : (0 : ℚ) ≤ (deficiency G q l : ℚ) + (deficiency G q w : ℚ) := by
        exact_mod_cast this
      linarith
    · linarith

lemma posPartners_low_nonhigh {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {l w : V} (hl : l ∈ lowSet G q)
    (hw_pos : w ∈ posPartners G q l) (hw_nh : w ∉ highSet G q) :
    w ≠ l ∧ ¬ G.Adj l w ∧ codeg G l w = 0 := by
  have hne : w ≠ l := fun h => not_mem_posPartners_self q l (h ▸ hw_pos)
  simp only [posPartners, mem_filter, mem_univ, true_and] at hw_pos
  rw [ZMat_offDiag G q hne.symm] at hw_pos
  have hfl : 1 ≤ deficiency G q l := by rw [mem_lowSet] at hl; omega
  have hfw : 0 ≤ deficiency G q w := not_mem_highSet_nonneg hw_nh
  have hnadj : ¬ G.Adj l w := by
    intro hadj
    rw [ite_eq_left hadj] at hw_pos
    have hsum : (1 : ℚ) ≤ (deficiency G q l : ℚ) + (deficiency G q w : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ deficiency G q l + deficiency G q w)
    have hcod : (0 : ℚ) ≤ (codeg G l w : ℚ) := Nat.cast_nonneg _
    linarith
  rw [ite_eq_right hnadj] at hw_pos
  have hcod0 : codeg G l w = 0 := by
    by_contra hnz
    have h1 : (1 : ℚ) ≤ (codeg G l w : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hnz
    linarith
  exact ⟨hne, hnadj, hcod0⟩

lemma posPartners_reg_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    {v : V} (hv : v ∈ regSet G q) :
    (posPartners G q v).card ≤ 1 + cfPos G q v := by
  have hv0 : deficiency G q v = 0 := mem_regSet.mp hv
  have hsum := ZMat_row_sum G q hcard v
  have hsplit : ∑ w : V, ZMat G q v w =
      ∑ w ∈ posPartners G q v, ZMat G q v w +
      ∑ w ∈ Finset.univ \ posPartners G q v, ZMat G q v w := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (posPartners G q v)), add_comm]
  have hneg : ∑ w ∈ Finset.univ \ posPartners G q v, ZMat G q v w ≥ -(cfPos G q v : ℚ) := by
    have hle : ∑ w ∈ Finset.univ \ posPartners G q v, (-ZMat G q v w) ≤ (cfPos G q v : ℚ) := by
      have hterm : ∀ w ∈ Finset.univ \ posPartners G q v,
          -ZMat G q v w ≤ if G.Adj v w then ((deficiency G q w).toNat : ℚ) else 0 := by
        intro w hw
        by_cases hvw : v = w
        · subst hvw
          rw [ZMat_diag, hv0]
          simp
        · rw [ZMat_offDiag G q hvw]
          have hcod : codeg G v w ≤ 1 := hfree v w hvw
          have hcod_q : (codeg G v w : ℚ) ≤ 1 := by exact_mod_cast hcod
          by_cases hadj : G.Adj v w
          · rw [ite_eq_left hadj, ite_eq_left hadj, hv0, Int.cast_zero]
            have hfw_le : (deficiency G q w : ℚ) ≤ ((deficiency G q w).toNat : ℚ) := by
              exact_mod_cast Int.self_le_toNat (deficiency G q w)
            linarith
          · rw [ite_eq_right hadj, ite_eq_right hadj]
            linarith
      calc ∑ w ∈ Finset.univ \ posPartners G q v, (-ZMat G q v w)
          ≤ ∑ w ∈ Finset.univ \ posPartners G q v,
              if G.Adj v w then ((deficiency G q w).toNat : ℚ) else 0 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ w : V, if G.Adj v w then ((deficiency G q w).toNat : ℚ) else 0 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun w => ?_
            split_ifs <;> positivity
        _ = (cfPos G q v : ℚ) := by
            unfold cfPos
            rw [← Finset.sum_filter]
            push_cast
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext w; simp
    rw [Finset.sum_neg_distrib] at hle
    linarith
  have h1 : ((posPartners G q v).card : ℚ) ≤ ∑ w ∈ posPartners G q v, ZMat G q v w :=
    posPartners_card_le_sum q v
  exact_mod_cast (by linarith : ((posPartners G q v).card : ℚ) ≤ 1 + (cfPos G q v : ℚ))

lemma two_mul_triCount_eq {G : SimpleGraph V} [DecidableRel G.Adj] (l : V) :
    ∑ w ∈ G.neighborFinset l, codeg G l w = 2 * triCount G l := by
  let P : Finset (V × V) := (G.neighborFinset l ×ˢ G.neighborFinset l).filter fun p => G.Adj p.1 p.2
  let T : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj l u
  have hP_eq : ∑ w ∈ G.neighborFinset l, codeg G l w = P.card := by
    have h1 : ∀ w ∈ G.neighborFinset l,
        codeg G l w = ((G.neighborFinset l).filter fun u => G.Adj u w).card := fun w _ => by
      unfold codeg
      congr 1; ext u; simp [adj_comm]
    rw [Finset.sum_congr rfl h1]
    have hbij : P = (G.neighborFinset l).biUnion fun w =>
        ((G.neighborFinset l).filter fun u => G.Adj u w).map
          ⟨fun u => (u, w), fun u1 u2 h => (Prod.ext_iff.mp h).1⟩ := by
      ext ⟨u, w⟩
      simp only [P, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hu, hw⟩, huw⟩
        exact ⟨w, hw, u, ⟨hu, huw⟩, rfl⟩
      · rintro ⟨w', hw', u', ⟨hu', huw'⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨⟨hu', hw'⟩, huw'⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => (Finset.card_map _).symm
    · intro w1 _ w2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨u, w⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, h1eq⟩
      rcases h2 with ⟨_, _, h2eq⟩
      exact hne ((Prod.ext_iff.mp h1eq).2.trans (Prod.ext_iff.mp h2eq).2.symm)
  rw [hP_eq]
  unfold triCount
  change P.card = 2 * T.card
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ T := by
    rintro ⟨u, v⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have huv := Finset.mem_product.mp hp'.1
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp'.2, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact adj_of_mem_nf huv.1
    · exact adj_of_mem_nf huv.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ e ∈ T, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp he'.1
      have hne : a ≠ b := G.ne_of_adj hab
      have hla : G.Adj l a := he'.2 a (Sym2.mem_mk_left a b)
      have hlb : G.Adj l b := he'.2 b (Sym2.mem_mk_right a b)
      have hset : P.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
          Sym2.eq_iff, P, Finset.mem_product, mem_neighborFinset]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hla, hlb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hlb, hla⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h; exact hne (Prod.ext_iff.mp h).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [Nat.cast_id]

lemma posPartners_low_card_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2)
    {l : V} (hl : l ∈ lowSet G q) :
    ((deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
      2 * (triCount G l : ℤ) : ℤ) ≤ ((posPartners G q l).card : ℤ) ∧
    ((posPartners G q l).card : ℤ) ≤
      (deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
        2 * (triCount G l : ℤ) + ((highSet G q).card : ℤ) := by
  have hrow := ZMat_row_sum G q hcard l
  have hsplit : ∑ w : V, ZMat G q l w =
      ∑ w ∈ posPartners G q l, ZMat G q l w +
      ∑ w ∈ Finset.univ \ posPartners G q l, ZMat G q l w := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (posPartners G q l)), add_comm]
  have hpos_sum : ∑ w ∈ posPartners G q l, ZMat G q l w = ((posPartners G q l).card : ℚ) := by
    calc ∑ w ∈ posPartners G q l, ZMat G q l w
        = ∑ _w ∈ posPartners G q l, (1 : ℚ) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hle1 : ZMat G q l w ≤ 1 := posPartners_low_le_one hfree hmax hl w
          have hpos : 0 < ZMat G q l w := (Finset.mem_filter.mp hw).2
          obtain ⟨z, hz⟩ := ZMat_is_int G q l w
          rw [hz] at hle1 hpos ⊢
          have hz1 : z = 1 := by
            have : (0 : ℤ) < z := by exact_mod_cast hpos
            have : z ≤ (1 : ℤ) := by exact_mod_cast hle1
            omega
          rw [hz1]; norm_num
      _ = ((posPartners G q l).card : ℚ) := by simp
  have hpos_eq : ((posPartners G q l).card : ℚ) =
      1 - ∑ w ∈ Finset.univ \ posPartners G q l, ZMat G q l w := by linarith
  have hdiag : 1 - ZMat G q l l =
      1 + ((deficiency G q l ^ 2 - deficiency G q l : ℤ) : ℚ) := by
    rw [ZMat_diag]; push_cast; ring
  have hnonadj : ∀ w, w ≠ l → w ∉ posPartners G q l → ¬ G.Adj l w → ZMat G q l w = 0 := by
    intro w hwl hw_nP hnadj
    rw [ZMat_offDiag G q hwl.symm, ite_eq_right hnadj]
    have hcod_le : codeg G l w ≤ 1 := hfree l w hwl.symm
    have hw_le : ZMat G q l w ≤ 0 := by
      simpa [posPartners] using hw_nP
    rw [ZMat_offDiag G q hwl.symm, ite_eq_right hnadj] at hw_le
    have hcod1 : (codeg G l w : ℚ) = 1 := by
      have : (codeg G l w : ℚ) ≤ 1 := by exact_mod_cast hcod_le
      linarith
    linarith
  -- Compute ∑_{w ∈ N(l)} (deficiency l - 1 + deficiency w + codeg l w)
  have hNsum : (∑ w ∈ G.neighborFinset l,
      ((deficiency G q l - 1 : ℤ) + deficiency G q w + (codeg G l w : ℤ))) =
      (deficiency G q l - 1) * (G.degree l : ℤ) + cf G q l + 2 * (triCount G l : ℤ) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    have htri : ∑ x ∈ G.neighborFinset l, (codeg G l x : ℤ) = 2 * (triCount G l : ℤ) := by
      exact_mod_cast two_mul_triCount_eq l
    rw [htri]
    unfold cf
    ring
  have hbase : 1 + (deficiency G q l ^ 2 - deficiency G q l) +
      ((deficiency G q l - 1) * (G.degree l : ℤ) + cf G q l + 2 * (triCount G l : ℤ)) =
      (deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
        2 * (triCount G l : ℤ) := by
    have hd : (G.degree l : ℤ) = (q + 1 : ℤ) - deficiency G q l := by
      unfold deficiency; ring
    rw [hd]; ring
  -- Now compare -∑_{w ∉ posPartners} ZMat l w with the base formula.
  have hl_not : l ∉ posPartners G q l := not_mem_posPartners_self q l
  have h_diff : ((posPartners G q l).card : ℚ) =
      1 - ZMat G q l l - ∑ w ∈ (Finset.univ \ posPartners G q l).erase l, ZMat G q l w := by
    rw [hpos_eq]
    have hmem : l ∈ Finset.univ \ posPartners G q l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ l,
      hl_not⟩
    have h1 := Finset.add_sum_erase (Finset.univ \ posPartners G q l) (fun w => ZMat G q l w) hmem
    linarith
  have h_erase : ∑ w ∈ (Finset.univ \ posPartners G q l).erase l, ZMat G q l w =
      ∑ w ∈ G.neighborFinset l \ posPartners G q l, ZMat G q l w := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro w hw
      simp only [mem_sdiff, mem_neighborFinset] at hw
      rw [mem_erase, mem_sdiff]
      exact ⟨fun h => G.ne_of_adj hw.1 (h ▸ rfl), Finset.mem_univ w, hw.2⟩
    · intro w hw hnot
      rw [mem_erase, mem_sdiff] at hw
      rw [mem_sdiff, mem_neighborFinset, not_and] at hnot
      exact hnonadj w hw.1 hw.2.2 (fun hadj => hnot hadj hw.2.2)
  have h_split_N : ∑ w ∈ G.neighborFinset l \ posPartners G q l, ZMat G q l w =
      ∑ w ∈ G.neighborFinset l, ZMat G q l w -
      ∑ w ∈ G.neighborFinset l ∩ posPartners G q l, ZMat G q l w := by
    have h1 := Finset.sum_sdiff
      (Finset.inter_subset_left (s₁ := G.neighborFinset l) (s₂ := posPartners G q l))
      (f := fun w => ZMat G q l w)
    have h2 : G.neighborFinset l \ (G.neighborFinset l ∩ posPartners G q l) =
        G.neighborFinset l \ posPartners G q l := by
      ext w; simp
    rw [h2] at h1
    linarith
  have h_N_Z : ∑ w ∈ G.neighborFinset l, ZMat G q l w =
      -(((deficiency G q l - 1) * (G.degree l : ℤ) + cf G q l +
        2 * (triCount G l : ℤ) : ℤ) : ℚ) := by
    have hterm : ∀ w ∈ G.neighborFinset l, ZMat G q l w =
        -(((deficiency G q l - 1 : ℤ) + deficiency G q w + (codeg G l w : ℤ) : ℤ) : ℚ) := by
      intro w hw
      have hadj : G.Adj l w := adj_of_mem_nf hw
      rw [ZMat_offDiag G q (G.ne_of_adj hadj), ite_eq_left hadj]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    norm_cast
    rw [hNsum]
    push_cast
    ring
  have h_inter_ge : 0 ≤ ∑ w ∈ G.neighborFinset l ∩ posPartners G q l, ZMat G q l w := by
    refine Finset.sum_nonneg fun w hw => ?_
    rw [mem_inter] at hw
    simp only [posPartners, mem_filter, mem_univ, true_and] at hw
    exact hw.2.le
  have h_inter_le : ∑ w ∈ G.neighborFinset l ∩ posPartners G q l, ZMat G q l w ≤
      ((highSet G q).card : ℚ) := by
    have hsub : G.neighborFinset l ∩ posPartners G q l ⊆ highSet G q := by
      intro w hw
      rw [mem_inter] at hw
      by_contra hnh
      exact (posPartners_low_nonhigh hl hw.2 hnh).2.1 (adj_of_mem_nf hw.1)
    calc ∑ w ∈ G.neighborFinset l ∩ posPartners G q l, ZMat G q l w
        ≤ ∑ _w ∈ G.neighborFinset l ∩ posPartners G q l, (1 : ℚ) :=
          Finset.sum_le_sum fun w _ => posPartners_low_le_one hfree hmax hl w
      _ = ((G.neighborFinset l ∩ posPartners G q l).card : ℚ) := by simp
      _ ≤ ((highSet G q).card : ℚ) := by exact_mod_cast Finset.card_le_card hsub
  have h_eq : ((posPartners G q l).card : ℚ) =
      (((deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
        2 * (triCount G l : ℤ) : ℤ) : ℚ) +
      ∑ w ∈ G.neighborFinset l ∩ posPartners G q l, ZMat G q l w := by
    rw [h_diff, hdiag, h_erase, h_split_N, h_N_Z]
    have hbase_q : (1 : ℚ) + ((deficiency G q l ^ 2 - deficiency G q l : ℤ) : ℚ) +
        (((deficiency G q l - 1) * (G.degree l : ℤ) + cf G q l +
          2 * (triCount G l : ℤ) : ℤ) : ℚ) =
        (((deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
          2 * (triCount G l : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hbase
    linarith
  constructor
  · exact_mod_cast (by linarith : (((deficiency G q l - 1) * (q : ℤ) + deficiency G q l +
      cf G q l + 2 * (triCount G l : ℤ) : ℤ) : ℚ) ≤ ((posPartners G q l).card : ℚ))
  · push_cast at h_eq
    exact_mod_cast (by
      push_cast
      linarith : ((posPartners G q l).card : ℚ) ≤
      (((deficiency G q l - 1) * (q : ℤ) + deficiency G q l + cf G q l +
        2 * (triCount G l : ℤ) + ((highSet G q).card : ℤ) : ℤ) : ℚ))

lemma common_zero_codeg_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2)
    {v w : V} (hv : v ∈ lowSet G q) (hw : w ∈ lowSet G q)
    (hvw : v ≠ w) (hcod : 0 < codeg G v w) :
    (Finset.univ.filter fun z => z ≠ v ∧ z ≠ w ∧ codeg G v z = 0 ∧ codeg G w z = 0).card ≤
      2 + (deficiency G q v).toNat * (deficiency G q w).toNat + cfPos G q v + cfPos G q w := by
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let Y : Matrix V V ℚ := Z0Mat G + Matrix.diagonal (fun u => (deficiency G q u : ℚ))
  have hA2 : A * A = (q : ℚ) • (1 : Matrix V V ℚ) + J - Y := by
    ext u x
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, J, Y, Matrix.of_apply]
    by_cases hux : u = x
    · subst hux
      have hdiag : (A * A) u u = (G.degree u : ℚ) := by
        rw [Matrix.mul_apply]
        have h1 : ∀ z, A u z * A z u = if G.Adj u z then (1 : ℚ) else 0 := fun z => by
          simp only [A, SimpleGraph.adjMatrix_apply, adj_comm]
          split_ifs <;> ring
        simp_rw [h1, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
        congr 1; congr 1; ext z; simp
      rw [hdiag]
      simp only [↓reduceIte, mul_one, Z0Mat, Matrix.of_apply, ne_eq, not_true_eq_false,
        false_and, ↓reduceIte, zero_add, deficiency]
      push_cast; ring
    · have hoff : (A * A) u x = (codeg G u x : ℚ) := by
        rw [Matrix.mul_apply]
        have h1 : ∀ z, A u z * A z x = if G.Adj u z ∧ G.Adj x z then (1 : ℚ) else 0 := fun z => by
          simp only [A, SimpleGraph.adjMatrix_apply, adj_comm]
          split_ifs <;> simp_all
        simp_rw [h1, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [codeg]; congr 1; congr 1; ext z; simp
      rw [hoff]
      have hle1 : codeg G u x ≤ 1 := hfree u x hux
      simp only [hux, ↓reduceIte, mul_zero, zero_add, Z0Mat, Matrix.of_apply, ne_eq,
        not_false_eq_true,
        true_and, add_zero]
      interval_cases h : codeg G u x <;> simp
  have hcod1 : codeg G v w = 1 := by
    have hle : codeg G v w ≤ 1 := hfree v w hvw
    omega
  have hYvw : Y v w = 0 := by
    simp [Y, Z0Mat, hvw, hcod1]
  have hYsym : ∀ x y, Y x y = Y y x := fun x y => by
    simp only [Y, Matrix.add_apply, Z0Mat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx, codeg_comm]
  have hYrow : ∀ u, ∑ z : V, Y u z =
      1 + ((q : ℚ) + 1) * (deficiency G q u : ℚ) + (cf G q u : ℚ) := fun u => by
    simp only [Y, Matrix.add_apply, Matrix.diagonal_apply, Finset.sum_add_distrib]
    rw [Z0Mat_row_sum G hfree q hcard u]
    simp; ring
  have hAA2 : (A * A * (A * A)) v w = (A * (A * A) * A) v w := by
    simp only [Matrix.mul_assoc]
  have hLHS : (A * A * (A * A)) v w =
      2 * (q : ℚ) + ((q : ℚ) ^ 2 + (q : ℚ) + 2) -
        (1 + ((q : ℚ) + 1) * (deficiency G q v : ℚ) + (cf G q v : ℚ)) -
        (1 + ((q : ℚ) + 1) * (deficiency G q w : ℚ) + (cf G q w : ℚ)) + (Y * Y) v w := by
    rw [hA2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_apply, Matrix.add_apply]
    have hq1 : ((q : ℚ) • (1 : Matrix V V ℚ) * ((q : ℚ) • 1)) v w = 0 := by
      simp [hvw]
    have hqJ : ((q : ℚ) • (1 : Matrix V V ℚ) * J) v w = (q : ℚ) := by
      simp [J]
    have hJq : (J * ((q : ℚ) • (1 : Matrix V V ℚ))) v w = (q : ℚ) := by
      simp [J]
    have hJJ : (J * J) v w = (q : ℚ) ^ 2 + (q : ℚ) + 2 := by
      simp [Matrix.mul_apply, J, hcard]
    have hqY : ((q : ℚ) • (1 : Matrix V V ℚ) * Y) v w = 0 := by
      simp [hYvw]
    have hYq : (Y * ((q : ℚ) • (1 : Matrix V V ℚ))) v w = 0 := by
      simp [hYvw]
    have hJY : (J * Y) v w = 1 + ((q : ℚ) + 1) * (deficiency G q w : ℚ) + (cf G q w : ℚ) := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]
      simp_rw [fun z => hYsym z w]
      exact hYrow w
    have hYJ : (Y * J) v w = 1 + ((q : ℚ) + 1) * (deficiency G q v : ℚ) + (cf G q v : ℚ) := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]
      exact hYrow v
    rw [hq1, hqJ, hJq, hJJ, hqY, hYq, hJY, hYJ]
    ring
  have hRHS : (A * (A * A) * A) v w =
      (q : ℚ) + ((q : ℚ) + 1 - (deficiency G q v : ℚ)) *
        ((q : ℚ) + 1 - (deficiency G q w : ℚ)) - (A * Y * A) v w := by
    rw [hA2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_apply, Matrix.add_apply]
    have hAqA : (A * ((q : ℚ) • (1 : Matrix V V ℚ)) * A) v w = (q : ℚ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      have hA2vw : (A * A) v w = 1 := by
        rw [hA2]
        simp [Matrix.sub_apply, Matrix.add_apply, hvw, hYvw, J]
      rw [hA2vw, mul_one]
    have hAJA : (A * J * A) v w =
        ((q : ℚ) + 1 - (deficiency G q v : ℚ)) * ((q : ℚ) + 1 - (deficiency G q w : ℚ)) := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]
      have hAv : ∑ x : V, A v x = (q : ℚ) + 1 - (deficiency G q v : ℚ) := by
        have hdeg : ∑ x : V, A v x = (G.degree v : ℚ) := by
          simp only [A, SimpleGraph.adjMatrix_apply, ← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
          congr 1; congr 1; ext x; simp
        rw [hdeg]; unfold deficiency; push_cast; ring
      have hAw : ∑ x : V, A x w = (q : ℚ) + 1 - (deficiency G q w : ℚ) := by
        have hdeg : ∑ x : V, A x w = (G.degree w : ℚ) := by
          simp only [A, SimpleGraph.adjMatrix_apply, adj_comm, ← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
          congr 1; congr 1; ext x; simp
        rw [hdeg]; unfold deficiency; push_cast; ring
      calc ∑ x : V, (∑ y : V, A v y) * A x w
          = (∑ y : V, A v y) * ∑ x : V, A x w := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hAv, hAw]
    rw [hAqA, hAJA]
  have hid : (Y * Y) v w + (A * Y * A) v w =
      1 + (deficiency G q v : ℚ) * (deficiency G q w : ℚ) + (cf G q v : ℚ) + (cf G q w : ℚ) := by
    linarith
  let S0 := Finset.univ.filter fun z => z ≠ v ∧ z ≠ w ∧ codeg G v z = 0 ∧ codeg G w z = 0
  have hY2_ge : (S0.card : ℚ) ≤ (Y * Y) v w := by
    rw [Matrix.mul_apply]
    have hterm_nn : ∀ z : V, 0 ≤ Y v z * Y z w := fun z => by
      by_cases hzv : z = v
      · subst hzv; simp [hYvw]
      · by_cases hzw : z = w
        · subst hzw; simp [hYvw]
        · have hvz : Y v z = if codeg G v z = 0 then 1 else 0 := by
            simp [Y, Z0Mat, Ne.symm hzv]
          have hzw' : Y z w = if codeg G z w = 0 then 1 else 0 := by
            simp [Y, Z0Mat, hzw]
          rw [hvz, hzw']; split_ifs <;> norm_num
    have hS0 : (S0.card : ℚ) = ∑ z ∈ S0, Y v z * Y z w := by
      have h1 : (S0.card : ℚ) = ∑ _z ∈ S0, (1 : ℚ) := by simp
      rw [h1]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [S0, mem_filter] at hz
      have hzv : v ≠ z := hz.2.1.symm
      have hzw : z ≠ w := hz.2.2.1
      have h1 : Y v z = 1 := by simp [Y, Z0Mat, hzv, hz.2.2.2.1]
      have h2 : Y z w = 1 := by simp [Y, Z0Mat, hzw, codeg_comm G z w, hz.2.2.2.2]
      rw [h1, h2, mul_one]
    rw [hS0]
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
  have hAYA_ge : -1 ≤ (A * Y * A) v w := by
    rw [Matrix.mul_apply]
    have hsplit : ∑ y : V, (A * Y) v y * A y w =
        ∑ y : V, ∑ x : V, A v x * Y x y * A y w := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [hsplit]
    have hdiag_ge : -1 ≤ ∑ x : V, A v x * Y x x * A x w := by
      have hterm : ∀ x : V, A v x * Y x x * A x w =
          if x ∈ G.neighborFinset v ∩ G.neighborFinset w then (deficiency G q x : ℚ) else 0 := by
        intro x
        simp only [A, SimpleGraph.adjMatrix_apply, Y, Matrix.add_apply, Z0Mat, Matrix.of_apply,
          ne_eq, not_true_eq_false, false_and, ↓reduceIte, Matrix.diagonal_apply, zero_add,
          mem_inter, mem_neighborFinset]
        by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj w x
        · simp [h1, h2, (adj_comm G x w).mpr h2]
        · simp [h1, h2, mt (adj_comm G x w).mp h2]
        · simp [h1, h2, (adj_comm G x w).mpr h2]
        · simp [h1, h2, mt (adj_comm G x w).mp h2]
      simp_rw [hterm, ← Finset.sum_filter]
      have hsub : (Finset.univ.filter fun x => x ∈ G.neighborFinset v ∩ G.neighborFinset w) =
          G.neighborFinset v ∩ G.neighborFinset w := by ext x; simp
      rw [hsub]
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcod1
      rw [hx0, Finset.sum_singleton]
      exact_mod_cast deficiency_ge_neg_one hmax x0
    have hoff_nn : 0 ≤ ∑ y : V, ∑ x ∈ Finset.univ.erase y, A v x * Y x y * A y w := by
      refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x hx => ?_
      have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
      have hAx : 0 ≤ A v x := by simp [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      have hAy : 0 ≤ A y w := by simp [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      have hYxy : 0 ≤ Y x y := by
        simp [Y, Z0Mat, hxy]; split_ifs <;> norm_num
      positivity
    have hdecomp : ∑ y : V, ∑ x : V, A v x * Y x y * A y w =
        (∑ y : V, A v y * Y y y * A y w) +
        ∑ y : V, ∑ x ∈ Finset.univ.erase y, A v x * Y x y * A y w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
    linarith
  have hfv : (deficiency G q v : ℚ) = ((deficiency G q v).toNat : ℚ) := by
    rw [mem_lowSet] at hv
    exact_mod_cast (Int.toNat_of_nonneg hv.le).symm
  have hfw : (deficiency G q w : ℚ) = ((deficiency G q w).toNat : ℚ) := by
    rw [mem_lowSet] at hw
    exact_mod_cast (Int.toNat_of_nonneg hw.le).symm
  have hcfv : (cf G q v : ℚ) ≤ (cfPos G q v : ℚ) := by exact_mod_cast cf_le_cfPos G q v
  have hcfw : (cf G q w : ℚ) ≤ (cfPos G q w : ℚ) := by exact_mod_cast cf_le_cfPos G q w
  have hq_le : (S0.card : ℚ) ≤ 2 + ((deficiency G q v).toNat : ℚ) *
      ((deficiency G q w).toNat : ℚ) + (cfPos G q v : ℚ) + (cfPos G q w : ℚ) := by
    rw [← hfv, ← hfw]
    linarith
  exact_mod_cast hq_le

lemma common_zero_codeg_lows_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2)
    {v w : V} (hv : v ∈ lowSet G q) (hw : w ∈ lowSet G q)
    (hvw : v ≠ w) (hcod : 0 < codeg G v w) :
    ((lowSet G q).filter fun z => z ≠ v ∧ z ≠ w ∧ codeg G v z = 0 ∧ codeg G w z = 0).card ≤
      2 + (deficiency G q v).toNat * (deficiency G q w).toNat + cfPos G q v + cfPos G q w := by
  refine le_trans (Finset.card_le_card ?_) (common_zero_codeg_le hfree q hmax hcard hv hw hvw hcod)
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact hz.2

lemma triangle_cover {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    {l : V} (_hl : l ∈ lowSet G q) :
    triRegDeg G q l * ((G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1) ≤
      ∑ x ∈ G.neighborFinset l, cfPos G q x ∧
    ∑ x ∈ G.neighborFinset l, cfPos G q x ≤
      (deficiency G q l).toNat * G.degree l + Fpos G q := by
  refine ⟨?_, sum_cfPos_neighbor_le hfree q l⟩
  let T := (G.neighborFinset l ∩ regSet G q).filter fun x => ∃ w : V, G.Adj l w ∧ G.Adj x w
  let U := (G.neighborFinset l ∩ regSet G q) \ T
  have hU_card : U.card = (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l := by
    have hsub : T ⊆ G.neighborFinset l ∩ regSet G q := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    rfl
  have hbound : ∀ x ∈ T, U.card ≤ 1 + cfPos G q x := by
    intro x hx
    simp only [T, mem_filter, mem_inter, mem_neighborFinset, mem_regSet] at hx
    rcases hx with ⟨⟨hlx, hfx⟩, ⟨w0, hlw0, hxw0⟩⟩
    have hcomm := congrFun (congrFun (BMat_mul_ZMat_comm G q) x) l
    -- Wait: we need (BMat * ZMat) x v = (ZMat * BMat) x v for each v ∈ U!
    have hcov : ∀ v ∈ U, ∃ z ∈ posPartners G q x, G.Adj v z ∧ z ≠ l := by
      intro v hv
      simp only [U, T, mem_sdiff, mem_inter, mem_neighborFinset, mem_regSet, mem_filter,
        not_and, not_exists] at hv
      rcases hv with ⟨⟨hlv, hfv⟩, hnot⟩
      have hnot_tri : ∀ w, ¬ (G.Adj l w ∧ G.Adj v w) := fun w h => hnot ⟨hlv, hfv⟩ w h.1 h.2
      have hxv_ne : x ≠ v := by
        rintro rfl
        exact hnot_tri w0 ⟨hlw0, hxw0⟩
      have hxv_nadj : ¬ G.Adj x v := fun h => hnot_tri x ⟨hlx, h.symm⟩
      have hcod_lv : codeg G l v = 0 := by
        rw [codeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
        exact hnot_tri w ⟨hw.1, hw.2⟩
      have hcomm_xv := congrFun (congrFun (BMat_mul_ZMat_comm G q) x) v
      have hBZ : 1 - (deficiency G q l : ℚ) ≤ (BMat G q * ZMat G q) x v := by
        rw [Matrix.mul_apply]
        have hdiag_x : BMat G q x x = 0 := by
          simp [BMat, SimpleGraph.adjMatrix_apply, hfx]
        have hterm : ∀ z : V, BMat G q x z * ZMat G q z v =
            if G.Adj x z then ZMat G q z v else 0 := fun z => by
          simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
          by_cases hxz : x = z
          · subst hxz; simp [hfx]
          · simp [hxz]
        simp_rw [hterm]
        have hZlv : ZMat G q l v = 1 - (deficiency G q l : ℚ) := by
          have hlv_ne : l ≠ v := G.ne_of_adj hlv
          rw [ZMat_offDiag G q hlv_ne, ite_eq_left hlv, hcod_lv, hfv]
          norm_num
        have hother : ∀ z : V, z ≠ l → 0 ≤ if G.Adj x z then ZMat G q z v else 0 := by
          intro z hzl
          split_ifs with hxz
          · have hzv_ne : z ≠ v := by
              rintro rfl; exact hxv_nadj hxz
            have hzv_nadj : ¬ G.Adj z v := by
              intro hzv
              have hl_mem : l ∈ G.neighborFinset x ∩ G.neighborFinset v := by
                rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
                exact ⟨hlx.symm, hlv.symm⟩
              have hz_mem : z ∈ G.neighborFinset x ∩ G.neighborFinset v := by
                rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
                exact ⟨hxz, hzv.symm⟩
              have h2 := Finset.one_lt_card.mpr ⟨l, hl_mem, z, hz_mem, hzl.symm⟩
              exact absurd (hfree x v hxv_ne) (by omega)
            rw [ZMat_offDiag G q hzv_ne, ite_eq_right hzv_nadj]
            have hcod : codeg G z v ≤ 1 := hfree z v hzv_ne
            have : (codeg G z v : ℚ) ≤ 1 := by exact_mod_cast hcod
            linarith
          · exact le_rfl
        have hxl : G.Adj x l := hlx.symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ite_eq_left hxl, hZlv]
        have hrest : 0 ≤ ∑ z ∈ Finset.univ.erase l, if G.Adj x z then ZMat G q z v else 0 :=
          Finset.sum_nonneg fun z hz => hother z (Finset.mem_erase.mp hz).1
        linarith
      have hZB : (ZMat G q * BMat G q) x v =
          -(deficiency G q l : ℚ) +
            ∑ z ∈ Finset.univ.erase l, ZMat G q x z * BMat G q z v := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
        have hxl_ne : x ≠ l := G.ne_of_adj hlx.symm
        have hcod_xl : codeg G x l = 1 := by
          have hle := hfree x l hxl_ne
          have hpos : 0 < codeg G x l := Finset.card_pos.mpr ⟨w0, by
            rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
            exact ⟨hxw0, hlw0⟩⟩
          exact le_antisymm hle hpos
        have hZxl : ZMat G q x l = -(deficiency G q l : ℚ) := by
          rw [ZMat_offDiag G q hxl_ne, ite_eq_left hlx.symm, hcod_xl, hfx]
          norm_num
        have hBlv : BMat G q l v = 1 := by
          simp [BMat, SimpleGraph.adjMatrix_apply, hlv, G.ne_of_adj hlv]
        rw [hZxl, hBlv, mul_one]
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
      have hmem1 : v1 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hv1l, h1.2.1.symm⟩
      have hmem2 : v2 ∈ G.neighborFinset l ∩ G.neighborFinset (f v1) := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hv2l, heq ▸ h2.2.1.symm⟩
      have h2card := Finset.one_lt_card.mpr ⟨v1, hmem1, v2, hmem2, hne⟩
      exact absurd (hfree l (f v1) h1.2.2.symm) (by omega)
    have himg : U.image f ⊆ posPartners G q x := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact (hf v hv).1
    calc U.card = (U.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (posPartners G q x).card := Finset.card_le_card himg
      _ ≤ 1 + cfPos G q x := posPartners_reg_card_le hfree q hcard (mem_regSet.mpr hfx)
  calc triRegDeg G q l * ((G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1)
      = ∑ _x ∈ T, (U.card - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hU_card]
        rfl
    _ ≤ ∑ x ∈ T, cfPos G q x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have := hbound x hx
        omega
    _ ≤ ∑ x ∈ G.neighborFinset l, cfPos G q x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        exact Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_left

end Section3

section Section4

variable {V : Type*} [Fintype V] [DecidableEq V]

def mv (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℕ :=
  (G.neighborFinset v ∩ (posPartners G q l ∩ regSet G q)).card

def bv (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℕ :=
  (G.neighborFinset v ∩ (posPartners G q l ∩ lowSet G q)).card

def chiInd (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℕ :=
  if v ∉ insert l (G.neighborFinset l) ∧
      (v ∈ posPartners G q l ∨ ∃ w ∈ G.neighborFinset l ∩ G.neighborFinset v, 0 < codeg G l w)
  then 1 else 0

def etaInd (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℕ :=
  if v ∉ insert l (G.neighborFinset l) ∧
      ∃ w ∈ G.neighborFinset l ∩ G.neighborFinset v, w ∈ lowSet G q
  then 1 else 0

def Dv (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℕ :=
  if v ∈ insert l (G.neighborFinset l) then 0
  else ((deficiency G q l).toNat - 1) + chiInd G q l v + etaInd G q l v

noncomputable def RL (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℚ :=
  ∑ w ∈ G.neighborFinset l ∩ lowSet G q, max 0 (ZMat G q w v)

noncomputable def RN (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℚ :=
  ∑ w ∈ G.neighborFinset l \ lowSet G q, max 0 (ZMat G q w v)

lemma RL_is_nat {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (l v : V) :
    ∃ r : ℕ, RL G q l v = (r : ℚ) := by
  unfold RL
  have h : ∀ w ∈ G.neighborFinset l ∩ lowSet G q, ∃ n : ℕ, max 0 (ZMat G q w v) = (n : ℚ) := by
    intro w _
    obtain ⟨z, hz⟩ := ZMat_is_int G q w v
    rw [hz]
    refine ⟨z.toNat, ?_⟩
    by_cases h0 : (0 : ℤ) ≤ z
    · rw [max_eq_right (by exact_mod_cast h0), ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg h0]
    · have hlt : z < 0 := by omega
      rw [max_eq_left (by exact_mod_cast hlt.le)]
      have hz0 : z.toNat = 0 := Int.toNat_of_nonpos hlt.le
      simp [hz0]
  choose f hf using h
  have hsum : ∑ w ∈ G.neighborFinset l ∩ lowSet G q, max 0 (ZMat G q w v) =
      ∑ w ∈ (G.neighborFinset l ∩ lowSet G q).attach, (f w.1 w.2 : ℚ) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun w _ => hf w.1 w.2
  rw [hsum]
  exact ⟨∑ w ∈ (G.neighborFinset l ∩ lowSet G q).attach, f w.1 w.2, by push_cast; rfl⟩

lemma mv_bv_eq_zero_on_N {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {l v : V}
    (hl : l ∈ lowSet G q) (hv : v ∈ insert l (G.neighborFinset l)) :
    mv G q l v = 0 ∧ bv G q l v = 0 := by
  have hzero : ∀ S : Finset V, S ⊆ regSet G q ∪ lowSet G q →
      (G.neighborFinset v ∩ (posPartners G q l ∩ S)).card = 0 := by
    intro S hS
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [mem_inter, mem_neighborFinset] at hy
    have hnh : y ∉ highSet G q := by
      have := hS hy.2.2
      simp only [mem_union, mem_regSet, mem_lowSet, mem_highSet] at this ⊢
      omega
    have hprop := posPartners_low_nonhigh hl hy.2.1 hnh
    rcases Finset.mem_insert.mp hv with rfl | hvN
    · exact hprop.2.1 hy.1
    · have hmem1 : v ∈ G.neighborFinset l ∩ G.neighborFinset y := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨adj_of_mem_nf hvN, hy.1.symm⟩
      have hpos : 0 < codeg G l y := Finset.card_pos.mpr ⟨v, hmem1⟩
      omega
  refine ⟨hzero (regSet G q) Finset.subset_union_left,
    hzero (lowSet G q) Finset.subset_union_right⟩

lemma mv_add_bv_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) {q : ℕ} (hmax : ∀ v, G.degree v ≤ q + 2) {l v : V}
    (hl : l ∈ lowSet G q) (hv : v ∉ highSet G q) :
    (mv G q l v + bv G q l v : ℚ) ≤ (Dv G q l v : ℚ) + RL G q l v + RN G q l v := by
  by_cases hvN : v ∈ insert l (G.neighborFinset l)
  · have hz := mv_bv_eq_zero_on_N hl hvN
    rw [hz.1, hz.2]
    have hRL : 0 ≤ RL G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRN : 0 ≤ RN G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    simp only [Dv, hvN, ↓reduceIte, Nat.cast_zero, zero_add]
    linarith
  have hv_ne : v ≠ l := fun h => hvN (by subst h; exact Finset.mem_insert_self _ _)
  have hlv_nadj : ¬ G.Adj l v := fun h =>
    hvN (Finset.mem_insert_of_mem (mem_nf_of_adj h))
  let Nh := G.neighborFinset v ∩ (posPartners G q l \ highSet G q)
  have hsum_eq : (mv G q l v + bv G q l v : ℚ) = (Nh.card : ℚ) := by
    have hpart : G.neighborFinset v ∩ (posPartners G q l \ highSet G q) =
        (G.neighborFinset v ∩ (posPartners G q l ∩ regSet G q)) ∪
        (G.neighborFinset v ∩ (posPartners G q l ∩ lowSet G q)) := by
      ext y
      simp only [mem_inter, mem_sdiff, mem_union, mem_highSet, mem_regSet, mem_lowSet]
      by_cases hA : y ∈ posPartners G q l
      · simp only [hA, true_and]
        rcases lt_trichotomy (deficiency G q y) 0 with h | h | h
        · simp [h, not_lt.mpr h.le, ne_of_lt h]
        · simp [h]
        · simp [h, not_lt.mpr h.le, ne_of_gt h]
      · simp [hA]
    have hdisj : Disjoint (G.neighborFinset v ∩ (posPartners G q l ∩ regSet G q))
        (G.neighborFinset v ∩ (posPartners G q l ∩ lowSet G q)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 := mem_regSet.mp (mem_inter.mp (mem_inter.mp hy1).2).2
      have h2 := mem_lowSet.mp (mem_inter.mp (mem_inter.mp hy2).2).2
      rw [h1] at h2
      exact lt_irrefl 0 h2
    have hnat : mv G q l v + bv G q l v = Nh.card := by
      unfold mv bv
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    exact_mod_cast hnat
  have hB_nn : ∀ y : V, 0 ≤ BMat G q y v := fun y => by
    simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
    by_cases hyv : y = v
    · subst hyv
      have hv_nn : 0 ≤ deficiency G q y := by
        rw [mem_highSet, not_lt] at hv; exact hv
      simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
      exact_mod_cast hv_nn
    · simp only [hyv, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
  let S_neg := Finset.univ.filter fun y => ZMat G q l y < 0
  have hNh_le : (Nh.card : ℚ) ≤ ∑ y ∈ Finset.univ \ S_neg, ZMat G q l y * BMat G q y v := by
    have h1 : (Nh.card : ℚ) = ∑ y ∈ Nh, ZMat G q l y * BMat G q y v := by
      have hcard1 : (Nh.card : ℚ) = ∑ _y ∈ Nh, (1 : ℚ) := by simp
      rw [hcard1]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Nh, mem_inter, mem_neighborFinset, mem_sdiff] at hy
      have hy_ne : y ≠ v := (G.ne_of_adj hy.1).symm
      have hByv : BMat G q y v = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, hy_ne, hy.1.symm]
      obtain ⟨z, hz⟩ := ZMat_is_int G q l y
      have hle := posPartners_low_le_one hfree hmax hl y
      have hpos : 0 < ZMat G q l y := (Finset.mem_filter.mp hy.2.1).2
      rw [hz] at hle hpos ⊢
      have hz1 : z = 1 := by
        have : (0 : ℤ) < z := by exact_mod_cast hpos
        have : z ≤ 1 := by exact_mod_cast hle
        omega
      rw [hz1, hByv]; norm_num
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hy
      rw [mem_sdiff]
      refine ⟨Finset.mem_univ y, ?_⟩
      simp only [S_neg, mem_filter, mem_univ, true_and, not_lt]
      have hpos : 0 < ZMat G q l y :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1).2
      exact hpos.le
    · intro y hy _
      have hy_ge : 0 ≤ ZMat G q l y :=
        not_lt.mp fun hlt =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact mul_nonneg hy_ge (hB_nn y)
  have hcomm := congrFun (congrFun (BMat_mul_ZMat_comm G q) l) v
  have hsplit_Z : (ZMat G q * BMat G q) l v =
      (∑ y ∈ Finset.univ \ S_neg, ZMat G q l y * BMat G q y v) +
      ∑ y ∈ S_neg, ZMat G q l y * BMat G q y v := by
    rw [Matrix.mul_apply, ← Finset.sum_sdiff (Finset.subset_univ S_neg), add_comm]
  have hBZ_decomp : (BMat G q * ZMat G q) l v =
      (deficiency G q l : ℚ) * (if v ∈ posPartners G q l then 1 else 0) +
      ∑ w ∈ G.neighborFinset l, ZMat G q w v := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have hBl : BMat G q l l = (deficiency G q l : ℚ) := by
      simp [BMat, SimpleGraph.adjMatrix_apply]
    have hZlv : ZMat G q l v = if v ∈ posPartners G q l then 1 else 0 := by
      rw [ZMat_offDiag G q hv_ne.symm, ite_eq_right hlv_nadj]
      have hcod : codeg G l v ≤ 1 := hfree l v hv_ne.symm
      by_cases hvp : v ∈ posPartners G q l
      · rw [ite_eq_left hvp]
        simp only [posPartners, mem_filter, mem_univ, true_and] at hvp
        rw [ZMat_offDiag G q hv_ne.symm, ite_eq_right hlv_nadj] at hvp
        have : codeg G l v = 0 := by
          by_contra hnz
          have : (1 : ℚ) ≤ (codeg G l v : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hnz
          linarith
        simp [this]
      · rw [ite_eq_right hvp]
        simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hvp
        rw [ZMat_offDiag G q hv_ne.symm, ite_eq_right hlv_nadj] at hvp
        have : (codeg G l v : ℚ) ≤ 1 := by exact_mod_cast hcod
        linarith
    have hrest : ∑ w ∈ Finset.univ.erase l, BMat G q l w * ZMat G q w v =
        ∑ w ∈ G.neighborFinset l, ZMat G q w v := by
      have hterm : ∀ w ∈ Finset.univ.erase l,
          BMat G q l w * ZMat G q w v =
            if w ∈ G.neighborFinset l then ZMat G q w v else 0 := fun w hw => by
        rw [mem_erase] at hw
        simp [BMat, SimpleGraph.adjMatrix_apply, hw.1.symm, mem_neighborFinset]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext w
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
    rw [hBl, hZlv, hrest]
  have hneg_sum : ∑ y ∈ S_neg, (-ZMat G q l y) * BMat G q y v =
      ∑ w ∈ S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v), (-ZMat G q l w) := by
    have hsub : S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v) ⊆ S_neg :=
      Finset.inter_subset_left
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [mem_inter, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      have hwv_ne : w ≠ v := (G.ne_of_adj hw.2.2).symm
      have hBwv : BMat G q w v = 1 := by
        simp [BMat, SimpleGraph.adjMatrix_apply, hwv_ne, hw.2.2.symm]
      rw [hBwv, mul_one]
    · intro y hy hnot
      rw [mem_inter, not_and] at hnot
      by_cases hyl : y = l
      · subst hyl
        have hBlv : BMat G q y v = 0 := by
          simp [BMat, SimpleGraph.adjMatrix_apply, hv_ne.symm, hlv_nadj]
        rw [hBlv, mul_zero]
      · have hly : G.Adj l y := by
          by_contra hnadj
          simp only [S_neg, mem_filter, mem_univ, true_and] at hy
          rw [ZMat_offDiag G q (Ne.symm hyl), ite_eq_right hnadj] at hy
          have hcod : (codeg G l y : ℚ) ≤ 1 := by exact_mod_cast hfree l y (Ne.symm hyl)
          linarith
        have hyv : ¬ G.Adj y v := fun hadj =>
          hnot hy (mem_inter.mpr ⟨mem_nf_of_adj hly, mem_nf_of_adj hadj.symm⟩)
        have hyv_ne : y ≠ v := fun h => hlv_nadj (h ▸ hly)
        have hByv : BMat G q y v = 0 := by
          simp [BMat, SimpleGraph.adjMatrix_apply, hyv_ne, hyv]
        rw [hByv, mul_zero]
  have hfl : 1 ≤ deficiency G q l := by rw [mem_lowSet] at hl; omega
  have hF1 : (deficiency G q l : ℚ) - 1 = (((deficiency G q l).toNat - 1 : ℕ) : ℚ) := by
    have : (deficiency G q l : ℤ) = ((deficiency G q l).toNat : ℤ) :=
      (Int.toNat_of_nonneg (by omega)).symm
    have h1 : 1 ≤ (deficiency G q l).toNat := by omega
    conv_lhs => rw [this]
    push_cast [h1]; ring
  -- Now case split on whether G.neighborFinset l ∩ G.neighborFinset v is empty or singleton {w}.
  have hcod_lv : (G.neighborFinset l ∩ G.neighborFinset v).card ≤ 1 := hfree l v hv_ne.symm
  have hmain : (deficiency G q l : ℚ) * (if v ∈ posPartners G q l then 1 else 0) +
      (∑ w ∈ G.neighborFinset l, ZMat G q w v) +
      ∑ w ∈ S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v), (-ZMat G q l w) ≤
      (Dv G q l v : ℚ) + RL G q l v + RN G q l v := by
    by_cases h_empty : (G.neighborFinset l ∩ G.neighborFinset v).card = 0
    · rw [Finset.card_eq_zero] at h_empty
      rw [h_empty, Finset.inter_empty, Finset.sum_empty, add_zero]
      have hsum_Z : ∑ w ∈ G.neighborFinset l, ZMat G q w v ≤ RL G q l v + RN G q l v := by
        rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset l) (· ∈ lowSet G q)]
        have h1 : (G.neighborFinset l).filter (· ∈ lowSet G q) =
            G.neighborFinset l ∩ lowSet G q := by ext w; simp
        have h2 : (G.neighborFinset l).filter (· ∉ lowSet G q) =
            G.neighborFinset l \ lowSet G q := by ext w; simp
        rw [h1, h2]
        exact add_le_add
          (Finset.sum_le_sum fun w _ => le_max_right 0 _)
          (Finset.sum_le_sum fun w _ => le_max_right 0 _)
      have hDv_ge : (deficiency G q l : ℚ) * (if v ∈ posPartners G q l then 1 else 0) ≤
          (Dv G q l v : ℚ) := by
        simp only [Dv, hvN, ↓reduceIte, Nat.cast_add]
        rw [← hF1]
        by_cases hvp : v ∈ posPartners G q l
        · have hchi : chiInd G q l v = 1 := by simp [chiInd, hvN, hvp]
          rw [ite_eq_left hvp, hchi]
          have : (0 : ℚ) ≤ (etaInd G q l v : ℚ) := Nat.cast_nonneg _
          push_cast; linarith
        · rw [ite_eq_right hvp, mul_zero]
          have : (0 : ℚ) ≤ (deficiency G q l : ℚ) - 1 := by
            exact_mod_cast (by omega : 0 ≤ deficiency G q l - 1)
          positivity
      linarith
    · have hcard1 : (G.neighborFinset l ∩ G.neighborFinset v).card = 1 := by omega
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
      have hw0_mem : w0 ∈ G.neighborFinset l ∩ G.neighborFinset v := by rw [hw0]; simp
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw0_mem
      have hvp : v ∉ posPartners G q l := by
        intro hvp
        have hcod0 := (posPartners_low_nonhigh hl hvp hv).2.2
        unfold codeg at hcod0
        omega
      rw [ite_eq_right hvp, mul_zero, zero_add]
      have hlw0_ne : l ≠ w0 := G.ne_of_adj hw0_mem.1
      have hw0v_ne : w0 ≠ v := (G.ne_of_adj hw0_mem.2).symm
      have hZlw0 : -ZMat G q l w0 =
          (deficiency G q l : ℚ) - 1 + (deficiency G q w0 : ℚ) + (codeg G l w0 : ℚ) := by
        rw [ZMat_offDiag G q hlw0_ne, ite_eq_left hw0_mem.1]; ring
      by_cases hw0_low : w0 ∈ lowSet G q
      · have hw0_Sneg : w0 ∈ S_neg := by
          simp only [S_neg, mem_filter, mem_univ, true_and]
          have hfw0 : 1 ≤ deficiency G q w0 := by rw [mem_lowSet] at hw0_low; omega
          have hcod_nn : (0 : ℚ) ≤ (codeg G l w0 : ℚ) := Nat.cast_nonneg _
          have : (1 : ℚ) ≤ (deficiency G q l : ℚ) - 1 + (deficiency G q w0 : ℚ) := by
            exact_mod_cast (by omega : 1 ≤ deficiency G q l - 1 + deficiency G q w0)
          linarith
        have hinter : S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v) = {w0} := by
          rw [hw0]; ext z; simp [hw0_Sneg]
        rw [hinter, Finset.sum_singleton]
        have hZw0v : ZMat G q w0 v =
            1 - (codeg G w0 v : ℚ) - (deficiency G q w0 : ℚ) - (deficiency G q v : ℚ) := by
          rw [ZMat_offDiag G q hw0v_ne, ite_eq_left hw0_mem.2.symm]; ring
        have hcomb : ZMat G q w0 v + (-ZMat G q l w0) ≤
            (deficiency G q l : ℚ) - 1 + (if 0 < codeg G l w0 then 1 else 0) + 1 := by
          rw [hZw0v, hZlw0]
          have hfv : (0 : ℚ) ≤ (deficiency G q v : ℚ) := by
            exact_mod_cast not_mem_highSet_nonneg hv
          have hcwv : (0 : ℚ) ≤ (codeg G w0 v : ℚ) := Nat.cast_nonneg _
          have hclw0 : (codeg G l w0 : ℚ) ≤ if 0 < codeg G l w0 then 1 else 0 := by
            have hle1 : codeg G l w0 ≤ 1 := hfree l w0 hlw0_ne
            interval_cases h : codeg G l w0 <;> simp
          linarith
        have hrest_sum : ∑ w ∈ (G.neighborFinset l).erase w0, ZMat G q w v ≤
            RL G q l v + RN G q l v := by
          have hsplit1 : ∑ w ∈ (G.neighborFinset l).erase w0, ZMat G q w v =
              (∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∈ lowSet G q), ZMat G q w v) +
              (∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∉ lowSet G q), ZMat G q w v) :=
            (Finset.sum_filter_add_sum_filter_not _ (· ∈ lowSet G q) (fun w => ZMat G q w v)).symm
          rw [hsplit1]
          refine add_le_add ?_ ?_
          · calc ∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∈ lowSet G q), ZMat G q w v
                ≤ ∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∈ lowSet G q),
                    max 0 (ZMat G q w v) := Finset.sum_le_sum fun _ _ => le_max_right 0 _
              _ ≤ RL G q l v := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun w hw => by simp only [mem_filter, mem_erase,
                    mem_inter] at hw ⊢; exact ⟨hw.1.2, hw.2⟩)
                  (fun _ _ _ => le_max_left 0 _)
          · calc ∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∉ lowSet G q), ZMat G q w v
                ≤ ∑ w ∈ ((G.neighborFinset l).erase w0).filter (· ∉ lowSet G q),
                    max 0 (ZMat G q w v) := Finset.sum_le_sum fun _ _ => le_max_right 0 _
              _ ≤ RN G q l v := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun w hw => by simp only [mem_filter, mem_erase,
                    mem_sdiff] at hw ⊢; exact ⟨hw.1.2, hw.2⟩)
                  (fun _ _ _ => le_max_left 0 _)
        have hN_split : ∑ w ∈ G.neighborFinset l, ZMat G q w v =
            ZMat G q w0 v + ∑ w ∈ (G.neighborFinset l).erase w0, ZMat G q w v :=
          (Finset.add_sum_erase _ _ (mem_nf_of_adj hw0_mem.1)).symm
        have heta : etaInd G q l v = 1 := by
          simp only [etaInd, hvN, not_false_eq_true, true_and, ite_eq_left_iff, not_exists,
            not_and]
          intro hno
          exact absurd hw0_low (hno w0 (mem_inter.mpr ⟨mem_nf_of_adj hw0_mem.1,
            mem_nf_of_adj hw0_mem.2⟩))
        have hchi_ge : (if 0 < codeg G l w0 then (1 : ℚ) else 0) ≤ (chiInd G q l v : ℚ) := by
          split_ifs with hcod
          · have hchi : chiInd G q l v = 1 := by
              simp only [chiInd, hvN, not_false_eq_true, true_and, ite_eq_left_iff, not_or,
                not_exists, not_and, not_lt]
              intro hno
              have := hno.2 w0 (mem_inter.mpr ⟨mem_nf_of_adj hw0_mem.1,
                mem_nf_of_adj hw0_mem.2⟩)
              omega
            simp [hchi]
          · exact Nat.cast_nonneg _
        have hDv_ge : (deficiency G q l : ℚ) - 1 + (if 0 < codeg G l w0 then 1 else 0) + 1 ≤
            (Dv G q l v : ℚ) := by
          simp only [Dv, hvN, ↓reduceIte, Nat.cast_add, heta, Nat.cast_one]
          rw [← hF1]; linarith
        linarith
      · -- w0 ∉ lowSet G q
        have hsum_Z : ∑ w ∈ G.neighborFinset l, ZMat G q w v ≤ RL G q l v + RN G q l v := by
          rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset l) (· ∈ lowSet G q)]
          have h1 : (G.neighborFinset l).filter (· ∈ lowSet G q) =
              G.neighborFinset l ∩ lowSet G q := by ext w; simp
          have h2 : (G.neighborFinset l).filter (· ∉ lowSet G q) =
              G.neighborFinset l \ lowSet G q := by ext w; simp
          rw [h1, h2]
          exact add_le_add
            (Finset.sum_le_sum fun _ _ => le_max_right 0 _)
            (Finset.sum_le_sum fun _ _ => le_max_right 0 _)
        have hneg_w0 : ∑ w ∈ S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v), (-ZMat G q l w) ≤
            (deficiency G q l : ℚ) - 1 + (if 0 < codeg G l w0 then 1 else 0) := by
          by_cases hw0_Sneg : w0 ∈ S_neg
          · have hinter : S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v) = {w0} := by
              rw [hw0]; ext z; simp [hw0_Sneg]
            rw [hinter, Finset.sum_singleton, hZlw0]
            have hfw0 : (deficiency G q w0 : ℚ) ≤ 0 := by
              rw [mem_lowSet, not_lt] at hw0_low
              exact_mod_cast hw0_low
            have hclw0 : (codeg G l w0 : ℚ) ≤ if 0 < codeg G l w0 then 1 else 0 := by
              have hle1 : codeg G l w0 ≤ 1 := hfree l w0 hlw0_ne
              interval_cases h : codeg G l w0 <;> simp
            linarith
          · have hinter : S_neg ∩ (G.neighborFinset l ∩ G.neighborFinset v) = ∅ := by
              rw [hw0]; ext z; simp [hw0_Sneg]
            rw [hinter, Finset.sum_empty]
            have : (0 : ℚ) ≤ (deficiency G q l : ℚ) - 1 := by
              exact_mod_cast (by omega : 0 ≤ deficiency G q l - 1)
            split_ifs <;> linarith
        have hchi_ge : (if 0 < codeg G l w0 then (1 : ℚ) else 0) ≤ (chiInd G q l v : ℚ) := by
          split_ifs with hcod
          · have hchi : chiInd G q l v = 1 := by
              simp only [chiInd, hvN, not_false_eq_true, true_and, ite_eq_left_iff, not_or,
                not_exists, not_and, not_lt]
              intro hno
              have := hno.2 w0 (mem_inter.mpr ⟨mem_nf_of_adj hw0_mem.1,
                mem_nf_of_adj hw0_mem.2⟩)
              omega
            simp [hchi]
          · exact Nat.cast_nonneg _
        have hDv_ge : (deficiency G q l : ℚ) - 1 + (if 0 < codeg G l w0 then 1 else 0) ≤
            (Dv G q l v : ℚ) := by
          simp only [Dv, hvN, ↓reduceIte, Nat.cast_add]
          rw [← hF1]
          have : (0 : ℚ) ≤ (etaInd G q l v : ℚ) := Nat.cast_nonneg _
          linarith
        linarith
  rw [hsum_eq]
  have h1 : (Nh.card : ℚ) ≤ (ZMat G q * BMat G q) l v +
      ∑ y ∈ S_neg, (-ZMat G q l y) * BMat G q y v := by
    have : ∑ y ∈ S_neg, (-ZMat G q l y) * BMat G q y v =
        -(∑ y ∈ S_neg, ZMat G q l y * BMat G q y v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  rw [← hcomm, hBZ_decomp, hneg_sum] at h1
  linarith

lemma sum_chiInd_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2) (l : V) :
    ∑ v : V, chiInd G q l v ≤ (posPartners G q l).card + 2 * triCount G l * (q + 2) := by
  let W := (G.neighborFinset l).filter fun w => 0 < codeg G l w
  have hW_card : W.card ≤ 2 * triCount G l := by
    calc W.card = ∑ _w ∈ W, 1 := by simp
      _ ≤ ∑ w ∈ W, codeg G l w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ G.neighborFinset l, codeg G l w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le
            _
      _ = 2 * triCount G l := two_mul_triCount_eq (G := G) l
  let S := posPartners G q l ∪ W.biUnion (fun w => G.neighborFinset w)
  have hS_sub : Finset.univ.filter (fun v => chiInd G q l v = 1) ⊆ S := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    simp only [chiInd] at hv'
    split_ifs at hv' with hcond
    rw [mem_union, mem_biUnion]
    rcases hcond.2 with hvp | ⟨w, hw, hcod⟩
    · exact Or.inl hvp
    · rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact Or.inr ⟨w, mem_filter.mpr ⟨mem_nf_of_adj hw.1, hcod⟩, mem_nf_of_adj hw.2.symm⟩
  calc ∑ v : V, chiInd G q l v
      = (Finset.univ.filter fun v => chiInd G q l v = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [chiInd]
        split_ifs <;> first | rfl | simp_all
    _ ≤ S.card := Finset.card_le_card hS_sub
    _ ≤ (posPartners G q l).card + (W.biUnion (fun w => G.neighborFinset w)).card :=
        Finset.card_union_le _ _
    _ ≤ (posPartners G q l).card + ∑ w ∈ W, (G.neighborFinset w).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (posPartners G q l).card + ∑ _w ∈ W, (q + 2) := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun w _ => ?_) _
        rw [card_neighborFinset_eq_degree]
        exact hmax w
    _ = (posPartners G q l).card + W.card * (q + 2) := by simp
    _ ≤ (posPartners G q l).card + 2 * triCount G l * (q + 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_card) _

lemma sum_etaInd_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (q : ℕ) (l : V) :
    ∑ v : V, etaInd G q l v ≤ (G.neighborFinset l ∩ lowSet G q).card * q := by
  let W := G.neighborFinset l ∩ lowSet G q
  let S := W.biUnion (fun w => G.neighborFinset w)
  have hS_sub : Finset.univ.filter (fun v => etaInd G q l v = 1) ⊆ S := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    simp only [etaInd] at hv'
    split_ifs at hv' with h
    rcases h.2 with ⟨w, hw, hw_low⟩
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨mem_nf_of_adj hw.1, hw_low⟩,
      mem_nf_of_adj hw.2.symm⟩
  calc ∑ v : V, etaInd G q l v
      = (Finset.univ.filter fun v => etaInd G q l v = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [etaInd]
        split_ifs <;> first | rfl | simp_all
    _ ≤ S.card := Finset.card_le_card hS_sub
    _ ≤ ∑ w ∈ W, (G.neighborFinset w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ W, q := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [card_neighborFinset_eq_degree]
        have hw_low : 0 < deficiency G q w := mem_lowSet.mp (mem_inter.mp hw).2
        unfold deficiency at hw_low
        omega
    _ = W.card * q := by simp

lemma choose_two_add_two_ind_le (F1 a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (F1 + a + b).choose 2 ≤ F1.choose 2 + F1 * a + (F1 + 1) * b := by
  interval_cases a <;> interval_cases b
  · simp
  · simp [Nat.choose_succ_succ]
    omega
  · simp [Nat.choose_succ_succ]
    omega
  · have h1 : F1 + 1 + 1 = F1 + 2 := by ring
    rw [h1]
    simp [Nat.choose_succ_succ]
    omega

lemma sum_Dv_choose_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    {l : V} (hl : l ∈ lowSet G q) :
    ∑ v : V, (Dv G q l v).choose 2 ≤
      (q ^ 2 + (deficiency G q l).toNat) * ((deficiency G q l).toNat - 1).choose 2 +
      ((deficiency G q l).toNat - 1) * ((posPartners G q l).card + 2 * triCount G l * (q + 2)) +
      (deficiency G q l).toNat * ((G.neighborFinset l ∩ lowSet G q).card * q) := by
  let k := (deficiency G q l).toNat
  have hk_pos : 1 ≤ k := by
    have := mem_lowSet.mp hl
    omega
  let F1 := k - 1
  have hF1_add : F1 + 1 = k := Nat.sub_add_cancel hk_pos
  let B := Finset.univ \ insert l (G.neighborFinset l)
  have hB_card : B.card = q ^ 2 + k := by
    have hsub : insert l (G.neighborFinset l) ⊆ Finset.univ := Finset.subset_univ _
    have hl_not : l ∉ G.neighborFinset l := fun h => G.loopless.irrefl l (adj_of_mem_nf h)
    have hcard_ins : (insert l (G.neighborFinset l)).card = 1 + G.degree l := by
      rw [Finset.card_insert_of_notMem hl_not, card_neighborFinset_eq_degree, add_comm]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard, hcard_ins]
    have hk_le : k ≤ q + 1 := by
      dsimp only [k]
      unfold deficiency
      omega
    have hd : G.degree l = q + 1 - k := by
      have hfl := mem_lowSet.mp hl
      have : (deficiency G q l : ℤ) = (k : ℤ) := (Int.toNat_of_nonneg hfl.le).symm
      unfold deficiency at this
      omega
    omega
  have hterm : ∀ v : V, (Dv G q l v).choose 2 ≤
      (if v ∈ B then F1.choose 2 else 0) + F1 * chiInd G q l v + k * etaInd G q l v := by
    intro v
    by_cases hv : v ∈ insert l (G.neighborFinset l)
    · have hvB : v ∉ B := by simp [B, hv]
      simp [Dv, hv, hvB]
    · have hvB : v ∈ B := by simp [B, hv]
      simp only [Dv, hv, ↓reduceIte, hvB]
      rw [← hF1_add]
      exact choose_two_add_two_ind_le F1 (chiInd G q l v) (etaInd G q l v)
        (by simp only [chiInd]; split_ifs <;> omega)
        (by simp only [etaInd]; split_ifs <;> omega)
  calc ∑ v : V, (Dv G q l v).choose 2
      ≤ ∑ v : V, ((if v ∈ B then F1.choose 2 else 0) + F1 * chiInd G q l v +
          k * etaInd G q l v) := Finset.sum_le_sum fun v _ => hterm v
    _ = (∑ v ∈ B, F1.choose 2) + F1 * (∑ v : V, chiInd G q l v) +
          k * (∑ v : V, etaInd G q l v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        have hB_eq : Finset.univ.filter (· ∈ B) = B := by ext v; simp
        rw [hB_eq]
    _ ≤ B.card * F1.choose 2 + F1 * ((posPartners G q l).card + 2 * triCount G l * (q + 2)) +
          k * ((G.neighborFinset l ∩ lowSet G q).card * q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact Nat.add_le_add
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_chiInd_le q hmax l)) _)
          (Nat.mul_le_mul_left _ (sum_etaInd_le q l))
    _ = (q ^ 2 + k) * F1.choose 2 + F1 * ((posPartners G q l).card + 2 * triCount G l * (q + 2)) +
          k * ((G.neighborFinset l ∩ lowSet G q).card * q) := by rw [hB_card]

private lemma sum_cfPos_swap {G : SimpleGraph V} [DecidableRel G.Adj]
    (q : ℕ) (W : Finset V) :
    ∑ w ∈ W, ∑ y ∈ G.neighborFinset w, (deficiency G q y).toNat =
      ∑ y : V, (deficiency G q y).toNat * (W ∩ G.neighborFinset y).card := by
  have h1 : ∀ w ∈ W,
      ∑ y ∈ G.neighborFinset w, (deficiency G q y).toNat =
      ∑ y : V, if G.Adj w y then (deficiency G q y).toNat else 0 := fun w _ => by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hW_eq : W.filter (fun w => G.Adj w y) = W ∩ G.neighborFinset y := by
    ext w
    simp only [mem_filter, mem_inter, mem_neighborFinset, adj_comm]
  rw [hW_eq]

lemma sum_cfPos_subset_neighbor_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) {W : Finset V} (hW : W ⊆ G.neighborFinset l) :
    ∑ w ∈ W, cfPos G q w ≤ (deficiency G q l).toNat * W.card + Fpos G q := by
  unfold cfPos
  rw [sum_cfPos_swap, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hl : (W ∩ G.neighborFinset l).card = W.card := by
    rw [Finset.inter_eq_left.mpr hW]
  rw [hl]
  refine Nat.add_le_add_left ?_ _
  have hsum1 : ∑ y ∈ Finset.univ.erase l,
        (deficiency G q y).toNat * (W ∩ G.neighborFinset y).card ≤
      ∑ y ∈ Finset.univ.erase l, (deficiency G q y).toNat * 1 := by
    refine Finset.sum_le_sum fun y hy => ?_
    have hly : l ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hcod := hfree l y hly
    have hsub : W ∩ G.neighborFinset y ⊆ G.neighborFinset l ∩ G.neighborFinset y := fun z hz =>
      Finset.mem_inter.mpr ⟨hW (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
    have hcard_le :
        (W ∩ G.neighborFinset y).card ≤ (G.neighborFinset l ∩ G.neighborFinset y).card :=
      Finset.card_le_card hsub
    have hle1 : (W ∩ G.neighborFinset y).card ≤ 1 := le_trans hcard_le hcod
    exact Nat.mul_le_mul_left _ hle1
  have hsum2 : ∑ y ∈ Finset.univ.erase l, (deficiency G q y).toNat * 1 ≤ Fpos G q := by
    simp only [mul_one]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact le_trans hsum1 hsum2

lemma sum_cfPos_low_neighbor_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) :
    ∑ w ∈ G.neighborFinset l ∩ lowSet G q, cfPos G q w ≤
      (deficiency G q l).toNat * (G.neighborFinset l ∩ lowSet G q).card + Fpos G q :=
  sum_cfPos_subset_neighbor_le hfree q l Finset.inter_subset_left

lemma sum_RL_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2) (l : V) :
    ∑ v : V, RL G q l v ≤
      (q : ℚ) * (cfPos G q l : ℚ) + (cfPos G q l : ℚ) +
      ((deficiency G q l).toNat : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
      (Fpos G q : ℚ) + ((G.neighborFinset l ∩ lowSet G q).card : ℚ) * ((highSet G q).card : ℚ) := by
  let W := G.neighborFinset l ∩ lowSet G q
  have hswap : ∑ v : V, RL G q l v = ∑ w ∈ W, ∑ v : V, max 0 (ZMat G q w v) :=
    Finset.sum_comm
  rw [hswap]
  have hw_bd : ∀ w ∈ W, ∑ v : V, max 0 (ZMat G q w v) ≤
      (((deficiency G q w).toNat - 1 : ℤ) * (q : ℤ) + (deficiency G q w).toNat +
        (cfPos G q w : ℤ) + (q : ℤ) + ((highSet G q).card : ℤ) : ℚ) := by
    intro w hw
    have hw_low : w ∈ lowSet G q := (Finset.mem_inter.mp hw).2
    have hsum_pos : ∑ v : V, max 0 (ZMat G q w v) = ((posPartners G q w).card : ℚ) := by
      have h1 : ∀ v : V, max 0 (ZMat G q w v) =
          if v ∈ posPartners G q w then (1 : ℚ) else 0 := fun v => by
        by_cases hvp : v ∈ posPartners G q w
        · rw [ite_eq_left hvp]
          obtain ⟨z, hz⟩ := ZMat_is_int G q w v
          have hle := posPartners_low_le_one hfree hmax hw_low v
          have hpos : 0 < ZMat G q w v := (Finset.mem_filter.mp hvp).2
          rw [hz] at hle hpos ⊢
          have hz1 : z = 1 := by
            have : (0 : ℤ) < z := by exact_mod_cast hpos
            have : z ≤ 1 := by exact_mod_cast hle
            omega
          simp [hz1]
        · rw [ite_eq_right hvp]
          simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hvp
          exact max_eq_left hvp
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hP_eq : Finset.univ.filter (· ∈ posPartners G q w) = posPartners G q w := by
        ext v; simp
      rw [hP_eq]
    rw [hsum_pos]
    have hbd := (posPartners_low_card_bounds hfree q hmax hcard hw_low).2
    have htri : 2 * triCount G w ≤ q := by
      rw [← two_mul_triCount_eq (G := G) w]
      calc ∑ u ∈ G.neighborFinset w, codeg G w u
          ≤ ∑ _u ∈ G.neighborFinset w, 1 := by
            refine Finset.sum_le_sum fun u hu => hfree w u (G.ne_of_adj (adj_of_mem_nf hu))
        _ = G.degree w := by simp [card_neighborFinset_eq_degree]
        _ ≤ q := by
            have hfw := mem_lowSet.mp hw_low
            unfold deficiency at hfw
            omega
    have hfw_nat : (deficiency G q w : ℤ) = ((deficiency G q w).toNat : ℤ) :=
      (Int.toNat_of_nonneg (mem_lowSet.mp hw_low).le).symm
    have hcf : cf G q w ≤ (cfPos G q w : ℤ) := cf_le_cfPos G q w
    have h_int : ((posPartners G q w).card : ℤ) ≤
        ((deficiency G q w).toNat - 1 : ℤ) * (q : ℤ) + (deficiency G q w).toNat +
          (cfPos G q w : ℤ) + (q : ℤ) + ((highSet G q).card : ℤ) := by
      rw [← hfw_nat]
      linarith
    exact_mod_cast h_int
  calc ∑ w ∈ W, ∑ v : V, max 0 (ZMat G q w v)
      ≤ ∑ w ∈ W, ((((deficiency G q w).toNat : ℚ) - 1) * (q : ℚ) +
          ((deficiency G q w).toNat : ℚ) + (cfPos G q w : ℚ) + (q : ℚ) +
          ((highSet G q).card : ℚ)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have := hw_bd w hw
        push_cast at this ⊢
        exact this
    _ = ((q : ℚ) + 1) * (∑ w ∈ W, ((deficiency G q w).toNat : ℚ)) +
          (∑ w ∈ W, (cfPos G q w : ℚ)) + (W.card : ℚ) * ((highSet G q).card : ℚ) := by
        have h1 : ∀ w ∈ W, (((deficiency G q w).toNat : ℚ) - 1) * (q : ℚ) +
            ((deficiency G q w).toNat : ℚ) + (cfPos G q w : ℚ) + (q : ℚ) +
            ((highSet G q).card : ℚ) =
            ((q : ℚ) + 1) * ((deficiency G q w).toNat : ℚ) + (cfPos G q w : ℚ) +
            ((highSet G q).card : ℚ) := fun w _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q : ℚ) + 1) * (cfPos G q l : ℚ) +
          (((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ)) +
          (W.card : ℚ) * ((highSet G q).card : ℚ) := by
        have hsum_fw : ∑ w ∈ W, (deficiency G q w).toNat ≤ cfPos G q l := by
          unfold cfPos
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun _ _ _ => Nat.zero_le _
        have hsum_cf : ∑ w ∈ W, cfPos G q w ≤
            (deficiency G q l).toNat * W.card + Fpos G q := sum_cfPos_low_neighbor_le hfree q l
        have hq1 : (0 : ℚ) ≤ (q : ℚ) + 1 := by positivity
        have h1 : ((q : ℚ) + 1) * (∑ w ∈ W, ((deficiency G q w).toNat : ℚ)) ≤
            ((q : ℚ) + 1) * (cfPos G q l : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_fw) hq1
        have h2 : ∑ w ∈ W, (cfPos G q w : ℚ) ≤
            ((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ) := by
          exact_mod_cast hsum_cf
        linarith
    _ = (q : ℚ) * (cfPos G q l : ℚ) + (cfPos G q l : ℚ) +
          ((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ) +
          (W.card : ℚ) * ((highSet G q).card : ℚ) := by ring

lemma sum_RL_sq_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2) (l : V) :
    ∑ v ∈ Finset.univ \ highSet G q, (RL G q l v) ^ 2 ≤
      (∑ v : V, RL G q l v) + 2 * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ^ 2 +
      (cfPos G q l : ℚ) ^ 2 +
      2 * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) *
        (((deficiency G q l).toNat : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
          (Fpos G q : ℚ)) := by
  let W := G.neighborFinset l ∩ lowSet G q
  let Vnh := Finset.univ \ highSet G q
  have hRL_eq : ∀ v : V, RL G q l v =
      ∑ w ∈ W, if v ∈ posPartners G q w then (1 : ℚ) else 0 := fun v => by
    unfold RL
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_low : w ∈ lowSet G q := (Finset.mem_inter.mp hw).2
    by_cases hvp : v ∈ posPartners G q w
    · rw [ite_eq_left hvp]
      obtain ⟨z, hz⟩ := ZMat_is_int G q w v
      have hle := posPartners_low_le_one hfree hmax hw_low v
      have hpos : 0 < ZMat G q w v := (Finset.mem_filter.mp hvp).2
      rw [hz] at hle hpos ⊢
      have hz1 : z = 1 := by
        have : (0 : ℤ) < z := by exact_mod_cast hpos
        have : z ≤ 1 := by exact_mod_cast hle
        omega
      simp [hz1]
    · rw [ite_eq_right hvp]
      simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hvp
      exact max_eq_left hvp
  have hexpand : ∑ v ∈ Vnh, (RL G q l v) ^ 2 =
      ∑ w1 ∈ W, ∑ w2 ∈ W, ((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card := by
    have h1 : ∀ v ∈ Vnh, (RL G q l v) ^ 2 =
        ∑ w1 ∈ W, ∑ w2 ∈ W,
          if v ∈ (posPartners G q w1 ∩ posPartners G q w2) then (1 : ℚ) else 0 := fun v _ => by
      rw [hRL_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h_eq2 : Vnh.filter (fun v => v ∈ posPartners G q w1 ∩ posPartners G q w2) =
        (posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh := by
      ext v; simp [Vnh]; tauto
    rw [h_eq2]
  rw [hexpand]
  have hdiag : ∑ w ∈ W, ((posPartners G q w ∩ posPartners G q w) ∩ Vnh).card ≤
      ∑ v : V, RL G q l v := by
    have hsum_RL : ∑ v : V, RL G q l v = ∑ w ∈ W, ((posPartners G q w).card : ℚ) := by
      simp_rw [hRL_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h_eq : Finset.univ.filter (fun v => v ∈ posPartners G q w) = posPartners G q w := by
        ext v; simp
      rw [h_eq]
    rw [hsum_RL]
    push_cast
    refine Finset.sum_le_sum fun w _ => ?_
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_left)
  have hoff : ∑ w1 ∈ W, ∑ w2 ∈ W.erase w1,
        (((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card : ℚ) ≤
      2 * (W.card : ℚ) ^ 2 + (cfPos G q l : ℚ) ^ 2 +
      2 * (W.card : ℚ) * (((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ)) := by
    have hpair : ∀ w1 ∈ W, ∀ w2 ∈ W.erase w1,
        ((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card ≤
          2 + (deficiency G q w1).toNat * (deficiency G q w2).toNat +
            cfPos G q w1 + cfPos G q w2 := by
      intro w1 hw1 w2 hw2
      have hne : w2 ≠ w1 := (Finset.mem_erase.mp hw2).1
      have hw1_low : w1 ∈ lowSet G q := (Finset.mem_inter.mp hw1).2
      have hw2_low : w2 ∈ lowSet G q := (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).2
      have hcod : 0 < codeg G w1 w2 := Finset.card_pos.mpr ⟨l, by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨(adj_of_mem_nf (Finset.mem_inter.mp hw1).1).symm,
          (adj_of_mem_nf (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1).symm⟩⟩
      have hsub : (posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh ⊆
          Finset.univ.filter fun z => z ≠ w1 ∧ z ≠ w2 ∧ codeg G w1 z = 0 ∧ codeg G w2 z = 0 := by
        intro z hz
        simp only [mem_inter, Vnh, mem_sdiff, mem_univ, true_and] at hz
        have hz1 := posPartners_low_nonhigh hw1_low hz.1.1 hz.2
        have hz2 := posPartners_low_nonhigh hw2_low hz.1.2 hz.2
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hz1.1, hz2.1, hz1.2.2, hz2.2.2⟩
      exact le_trans (Finset.card_le_card hsub)
        (common_zero_codeg_le hfree q hmax hcard hw1_low hw2_low hne.symm hcod)
    have hsum_fw : ∑ w ∈ W, (deficiency G q w).toNat ≤ cfPos G q l := by
      unfold cfPos
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun _ _ _ => Nat.zero_le _
    have hsum_cf : ∑ w ∈ W, cfPos G q w ≤
        (deficiency G q l).toNat * W.card + Fpos G q := sum_cfPos_low_neighbor_le hfree q l
    have hsum_fw_q : ∑ w ∈ W, ((deficiency G q w).toNat : ℚ) ≤ (cfPos G q l : ℚ) := by
      exact_mod_cast hsum_fw
    have hsum_cf_q : ∑ w ∈ W, (cfPos G q w : ℚ) ≤
        ((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ) := by
      exact_mod_cast hsum_cf
    calc ∑ w1 ∈ W, ∑ w2 ∈ W.erase w1,
          (((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card : ℚ)
        ≤ ∑ w1 ∈ W, ∑ w2 ∈ W.erase w1,
            (2 + ((deficiency G q w1).toNat : ℚ) * ((deficiency G q w2).toNat : ℚ) +
              (cfPos G q w1 : ℚ) + (cfPos G q w2 : ℚ)) := by
          refine Finset.sum_le_sum fun w1 hw1 => Finset.sum_le_sum fun w2 hw2 => ?_
          exact_mod_cast hpair w1 hw1 w2 hw2
      _ ≤ ∑ w1 ∈ W, ∑ w2 ∈ W,
            (2 + ((deficiency G q w1).toNat : ℚ) * ((deficiency G q w2).toNat : ℚ) +
              (cfPos G q w1 : ℚ) + (cfPos G q w2 : ℚ)) := by
          refine Finset.sum_le_sum fun w1 _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = 2 * (W.card : ℚ) ^ 2 + (∑ w ∈ W, ((deficiency G q w).toNat : ℚ)) ^ 2 +
            2 * (W.card : ℚ) * (∑ w ∈ W, (cfPos G q w : ℚ)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ 2 * (W.card : ℚ) ^ 2 + (cfPos G q l : ℚ) ^ 2 +
            2 * (W.card : ℚ) * (((deficiency G q l).toNat : ℚ) * (W.card : ℚ) + (Fpos G q : ℚ)) :=
              by
          have hsq : (∑ w ∈ W, ((deficiency G q w).toNat : ℚ)) ^ 2 ≤ (cfPos G q l : ℚ) ^ 2 := by
            have h0 : 0 ≤ ∑ w ∈ W, ((deficiency G q w).toNat : ℚ) :=
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            nlinarith
          have h2W : 0 ≤ 2 * (W.card : ℚ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsum_cf_q h2W
          linarith
  have hsplit : ((∑ w1 ∈ W, ∑ w2 ∈ W,
      ((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card : ℕ) : ℚ) =
      ((∑ w ∈ W, ((posPartners G q w ∩ posPartners G q w) ∩ Vnh).card : ℕ) : ℚ) +
      ∑ w1 ∈ W, ∑ w2 ∈ W.erase w1,
        (((posPartners G q w1 ∩ posPartners G q w2) ∩ Vnh).card : ℚ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w1 hw1 => ?_
    exact (Finset.add_sum_erase W
      (fun x => (((posPartners G q w1 ∩ posPartners G q x) ∩ Vnh).card : ℚ)) hw1).symm
  rw [hsplit]
  linarith

lemma sum_RN_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card V = q ^ 2 + q + 2) {l : V} (hl : l ∈ lowSet G q) :
    ∑ v : V, RN G q l v ≤
      ((deficiency G q l).toNat : ℚ) * ((q : ℚ) + 1 - ((deficiency G q l).toNat : ℚ)) +
      ((q : ℚ) + 1) + (Fpos G q : ℚ) + ((highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) := by
  let k := (deficiency G q l).toNat
  have hfl : (deficiency G q l : ℤ) = (k : ℤ) := (Int.toNat_of_nonneg (mem_lowSet.mp hl).le).symm
  have hswap : ∑ v : V, RN G q l v =
      ∑ w ∈ G.neighborFinset l \ lowSet G q, ∑ v : V, max 0 (ZMat G q w v) :=
    Finset.sum_comm
  rw [hswap]
  have hw_bd : ∀ w : V, ∑ v : V, max 0 (ZMat G q w v) =
      ∑ v ∈ posPartners G q w, ZMat G q w v := fun w => by
    have h1 : ∀ v : V, max 0 (ZMat G q w v) =
        if v ∈ posPartners G q w then ZMat G q w v else 0 := fun v => by
      by_cases hvp : v ∈ posPartners G q w
      · rw [ite_eq_left hvp]
        have hpos : 0 < ZMat G q w v := (Finset.mem_filter.mp hvp).2
        exact max_eq_right hpos.le
      · rw [ite_eq_right hvp]
        simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hvp
        exact max_eq_left hvp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext v; simp
  simp_rw [hw_bd]
  -- Split G.neighborFinset l \ lowSet G q into regSet and highSet!
  have hpart : G.neighborFinset l \ lowSet G q =
      (G.neighborFinset l ∩ regSet G q) ∪ (G.neighborFinset l ∩ highSet G q) := by
    ext w
    simp only [mem_sdiff, mem_union, mem_inter, mem_neighborFinset, mem_lowSet, mem_regSet,
      mem_highSet]
    by_cases hA : G.Adj l w
    · simp only [hA, true_and]
      rcases lt_trichotomy (deficiency G q w) 0 with h | h | h
      · simp [h, not_lt.mpr h.le, ne_of_lt h]
      · simp [h]
      · simp [h, not_lt.mpr h.le, ne_of_gt h]
    · simp [hA]
  have hdisj : Disjoint (G.neighborFinset l ∩ regSet G q) (G.neighborFinset l ∩ highSet G q) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_inter, mem_regSet, mem_highSet] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hreg_each : ∀ w ∈ G.neighborFinset l ∩ regSet G q,
      ∑ v ∈ posPartners G q w, ZMat G q w v ≤ 1 + (cfPos G q w : ℚ) := by
    intro w hw
    have hw_reg : deficiency G q w = 0 := mem_regSet.mp (mem_inter.mp hw).2
    have hsum := ZMat_row_sum G q hcard w
    have hsplit : ∑ v : V, ZMat G q w v =
        ∑ v ∈ posPartners G q w, ZMat G q w v +
        ∑ v ∈ Finset.univ \ posPartners G q w, ZMat G q w v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (posPartners G q w)), add_comm]
    have hle : ∑ v ∈ Finset.univ \ posPartners G q w, (-ZMat G q w v) ≤ (cfPos G q w : ℚ) := by
      calc ∑ v ∈ Finset.univ \ posPartners G q w, (-ZMat G q w v)
          ≤ ∑ v ∈ Finset.univ \ posPartners G q w,
              if G.Adj w v then ((deficiency G q v).toNat : ℚ) else 0 := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hwv : w = v
            · subst hwv; rw [ZMat_diag, hw_reg]; simp
            · rw [ZMat_offDiag G q hwv]
              have hcod : (codeg G w v : ℚ) ≤ 1 := by exact_mod_cast hfree w v hwv
              by_cases hadj : G.Adj w v
              · rw [ite_eq_left hadj, ite_eq_left hadj, hw_reg]
                have : (deficiency G q v : ℚ) ≤ ((deficiency G q v).toNat : ℚ) := by
                  exact_mod_cast Int.self_le_toNat _
                simp only [Int.cast_zero]
                linarith
              · rw [ite_eq_right hadj, ite_eq_right hadj]; linarith
        _ ≤ (cfPos G q w : ℚ) := by
            calc _ ≤ ∑ v : V, if G.Adj w v then ((deficiency G q v).toNat : ℚ) else 0 :=
                  Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> positivity
              _ = (cfPos G q w : ℚ) := by
                  unfold cfPos; rw [← Finset.sum_filter]; push_cast
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext v; simp
    linarith [Finset.sum_neg_distrib (s := Finset.univ \ posPartners G q w) (f :=
      fun v => ZMat G q w v)]
  have hhigh_each : ∀ w ∈ G.neighborFinset l ∩ highSet G q,
      ∑ v ∈ posPartners G q w, ZMat G q w v ≤ 3 + (Fpos G q : ℚ) := by
    intro w hw
    have hw_high : deficiency G q w = -1 :=
      (highSet_eq_neg_one hmax).mp (mem_inter.mp hw).2
    have hsum := ZMat_row_sum G q hcard w
    have hsplit : ∑ v : V, ZMat G q w v =
        ∑ v ∈ posPartners G q w, ZMat G q w v +
        ∑ v ∈ Finset.univ \ posPartners G q w, ZMat G q w v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (posPartners G q w)), add_comm]
    have hle : ∑ v ∈ Finset.univ \ posPartners G q w, (-ZMat G q w v) ≤
        2 + (cfPos G q w : ℚ) := by
      calc ∑ v ∈ Finset.univ \ posPartners G q w, (-ZMat G q w v)
          ≤ ∑ v ∈ Finset.univ \ posPartners G q w,
              ((if v = w then (2 : ℚ) else 0) +
                if G.Adj w v then ((deficiency G q v).toNat : ℚ) else 0) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hwv : w = v
            · subst hwv; rw [ZMat_diag, hw_high]; simp; norm_num
            · have hvw : v ≠ w := Ne.symm hwv
              rw [ZMat_offDiag G q hwv]
              have hcod : (codeg G w v : ℚ) ≤ 1 := by exact_mod_cast hfree w v hwv
              by_cases hadj : G.Adj w v
              · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_right hvw, hw_high]
                have : (deficiency G q v : ℚ) ≤ ((deficiency G q v).toNat : ℚ) := by
                  exact_mod_cast Int.self_le_toNat _
                norm_num
                linarith
              · rw [ite_eq_right hadj, ite_eq_right hadj, ite_eq_right hvw]; linarith
        _ ≤ 2 + (cfPos G q w : ℚ) := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ v ∈ Finset.univ \ posPartners G q w, (if v = w then (2 : ℚ) else 0) ≤
                2 := by
              calc _ ≤ ∑ v : V, (if v = w then (2 : ℚ) else 0) :=
                    Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> norm_num
                _ = 2 := by simp
            have h2 : ∑ v ∈ Finset.univ \ posPartners G q w,
                  (if G.Adj w v then ((deficiency G q v).toNat : ℚ) else 0) ≤
                (cfPos G q w : ℚ) := by
              calc _ ≤ ∑ v : V, if G.Adj w v then ((deficiency G q v).toNat : ℚ) else 0 :=
                    Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> positivity
                _ = (cfPos G q w : ℚ) := by
                    unfold cfPos; rw [← Finset.sum_filter]; push_cast
                    refine Finset.sum_congr ?_ fun _ _ => rfl
                    ext v; simp
            linarith
    have hcf_le : cfPos G q w ≤ Fpos G q := by
      unfold cfPos Fpos
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hcf_q : (cfPos G q w : ℚ) ≤ (Fpos G q : ℚ) := by exact_mod_cast hcf_le
    linarith [Finset.sum_neg_distrib (s := Finset.univ \ posPartners G q w) (f :=
      fun v => ZMat G q w v)]
  have hreg_sum : ∑ w ∈ G.neighborFinset l ∩ regSet G q, ∑ v ∈ posPartners G q w, ZMat G q w v ≤
      (k : ℚ) * ((q : ℚ) + 1 - (k : ℚ)) + ((q : ℚ) + 1) + (Fpos G q : ℚ) := by
    let R_N := G.neighborFinset l ∩ regSet G q
    have hR_card : R_N.card ≤ q + 1 - k := by
      calc R_N.card ≤ (G.neighborFinset l).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree l := card_neighborFinset_eq_degree _ _
        _ = q + 1 - k := by unfold deficiency at hfl; omega
    have hcf_sum : ∑ w ∈ R_N, cfPos G q w ≤ k * R_N.card + Fpos G q :=
      sum_cfPos_subset_neighbor_le hfree q l Finset.inter_subset_left
    have hR_card_q : (R_N.card : ℚ) ≤ (q : ℚ) + 1 - (k : ℚ) := by
      have : k ≤ q + 1 := by unfold deficiency at hfl; omega
      exact_mod_cast hR_card
    calc ∑ w ∈ R_N, ∑ v ∈ posPartners G q w, ZMat G q w v
        ≤ ∑ w ∈ R_N, (1 + (cfPos G q w : ℚ)) := Finset.sum_le_sum hreg_each
      _ = (R_N.card : ℚ) + ∑ w ∈ R_N, (cfPos G q w : ℚ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (R_N.card : ℚ) + ((k : ℚ) * (R_N.card : ℚ) + (Fpos G q : ℚ)) := by
          linarith [(by exact_mod_cast hcf_sum : ∑ w ∈ R_N, (cfPos G q w : ℚ) ≤
            (k : ℚ) * (R_N.card : ℚ) + (Fpos G q : ℚ))]
      _ ≤ ((q : ℚ) + 1) + (k : ℚ) * ((q : ℚ) + 1 - (k : ℚ)) + (Fpos G q : ℚ) := by
          have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hR_card_q hk0]
      _ = (k : ℚ) * ((q : ℚ) + 1 - (k : ℚ)) + ((q : ℚ) + 1) + (Fpos G q : ℚ) := by ring
  have hhigh_sum : ∑ w ∈ G.neighborFinset l ∩ highSet G q,
        ∑ v ∈ posPartners G q w, ZMat G q w v ≤
      ((highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) := by
    calc ∑ w ∈ G.neighborFinset l ∩ highSet G q, ∑ v ∈ posPartners G q w, ZMat G q w v
        ≤ ∑ _w ∈ G.neighborFinset l ∩ highSet G q, (3 + (Fpos G q : ℚ)) :=
          Finset.sum_le_sum hhigh_each
      _ = ((G.neighborFinset l ∩ highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) := by
          have hsub : (G.neighborFinset l ∩ highSet G q).card ≤ (highSet G q).card :=
            Finset.card_le_card Finset.inter_subset_right
          have hpos : 0 ≤ 3 + (Fpos G q : ℚ) := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hpos
  linarith

lemma choose_two_sub_le (D b : ℕ) :
    ((D - b).choose 2 : ℚ) ≤
      (D.choose 2 : ℚ) - ((D : ℚ) - 1) * (b : ℚ) + (b.choose 2 : ℚ) := by
  by_cases hb : b ≤ D
  · have hcast : ((D - b : ℕ) : ℚ) = (D : ℚ) - (b : ℚ) := Nat.cast_sub hb
    have hD : ((D.choose 2 : ℕ) : ℚ) = (D : ℚ) * ((D : ℚ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      rcases D with _ | D
      · simp
      · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self D).two_dvd)
          (by norm_num)]; push_cast; ring
    have hb_eq : ((b.choose 2 : ℕ) : ℚ) = (b : ℚ) * ((b : ℚ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      rcases b with _ | b
      · simp
      · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self b).two_dvd)
          (by norm_num)]; push_cast; ring
    have hDb_eq : (((D - b).choose 2 : ℕ) : ℚ) = ((D - b : ℕ) : ℚ) * (((D - b : ℕ) : ℚ) - 1) / 2 :=
      by
      rw [Nat.choose_two_right]
      rcases D - b with _ | m
      · simp
      · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
          (by norm_num)]; push_cast; ring
    rw [hDb_eq, hD, hb_eq, hcast]
    linarith
  · have h0 : D - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hb)
    rw [h0]; simp
    have hD : ((D.choose 2 : ℕ) : ℚ) = (D : ℚ) * ((D : ℚ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      rcases D with _ | D
      · simp
      · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self D).two_dvd)
          (by norm_num)]; push_cast; ring
    have hb_eq : ((b.choose 2 : ℕ) : ℚ) = (b : ℚ) * ((b : ℚ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      rcases b with _ | b
      · simp
      · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self b).two_dvd)
          (by norm_num)]; push_cast; ring
    rw [hD, hb_eq]
    have hlt : (D : ℚ) + 1 ≤ (b : ℚ) := by
      have : D + 1 ≤ b := by omega
      exact_mod_cast this
    nlinarith [sq_nonneg ((b : ℚ) - (D : ℚ))]

lemma choose_two_cast (n : ℕ) :
    ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases n with _ | n
  · simp
  · rw [Nat.cast_div (by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd) (by norm_num)]
    push_cast
    ring

noncomputable def Ev (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℚ :=
  if (mv G q l v : ℚ) ≤ ((Dv G q l v - bv G q l v : ℕ) : ℚ) + RL G q l v then 0
  else ((mv G q l v : ℚ) + ((Dv G q l v - bv G q l v : ℕ) : ℚ) + RL G q l v) * RN G q l v / 2

lemma mv_choose_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) {q : ℕ} (hmax : ∀ v, G.degree v ≤ q + 2) {l v : V}
    (hl : l ∈ lowSet G q) (hv : v ∉ highSet G q) :
    ((mv G q l v).choose 2 : ℚ) ≤
      ((Dv G q l v).choose 2 : ℚ) - ((Dv G q l v : ℚ) - 1) * (bv G q l v : ℚ) +
      ((bv G q l v).choose 2 : ℚ) +
      (((deficiency G q l).toNat : ℚ) + 1) * RL G q l v +
      RL G q l v * (RL G q l v - 1) / 2 + Ev G q l v := by
  obtain ⟨r, hr⟩ := RL_is_nat (G := G) q l v
  let s := Dv G q l v - bv G q l v
  let M := s + r
  have hs_le : s ≤ (deficiency G q l).toNat + 1 := by
    have hfl : 1 ≤ (deficiency G q l).toNat := by
      have := mem_lowSet.mp hl; omega
    have hDv_le : Dv G q l v ≤ (deficiency G q l).toNat + 1 := by
      simp only [Dv]
      split_ifs
      · omega
      · have h1 : chiInd G q l v ≤ 1 := by simp [chiInd]; split_ifs <;> omega
        have h2 : etaInd G q l v ≤ 1 := by simp [etaInd]; split_ifs <;> omega
        omega
    omega
  have hM_choose : (M.choose 2 : ℚ) ≤
      (s.choose 2 : ℚ) + (((deficiency G q l).toNat : ℚ) + 1) * (r : ℚ) +
      (r : ℚ) * ((r : ℚ) - 1) / 2 := by
    rw [choose_two_cast M, choose_two_cast s]
    have hM_cast : (M : ℚ) = (s : ℚ) + (r : ℚ) := by push_cast [M]; ring
    rw [hM_cast]
    have hs_q : (s : ℚ) ≤ ((deficiency G q l).toNat : ℚ) + 1 := by exact_mod_cast hs_le
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hs_q hr0]
  have hm_bd : (mv G q l v : ℚ) ≤ (M : ℚ) + RN G q l v := by
    have h1 := mv_add_bv_le hfree hmax hl hv
    rw [hr] at h1
    have hM_cast : (M : ℚ) = (s : ℚ) + (r : ℚ) := by push_cast [M]; ring
    rw [hM_cast]
    by_cases hbv : bv G q l v ≤ Dv G q l v
    · have : (s : ℚ) = (Dv G q l v : ℚ) - (bv G q l v : ℚ) := Nat.cast_sub hbv
      linarith
    · have hs0 : s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hbv)
      have hbv_gt : (Dv G q l v : ℚ) < (bv G q l v : ℚ) := by exact_mod_cast lt_of_not_ge hbv
      rw [hs0, Nat.cast_zero]
      linarith
  have hm_M : ((mv G q l v).choose 2 : ℚ) ≤ (M.choose 2 : ℚ) + Ev G q l v := by
    unfold Ev
    rw [hr]
    have hM_cast : (M : ℚ) = ((Dv G q l v - bv G q l v : ℕ) : ℚ) + (r : ℚ) := by
      push_cast [M, s]; ring
    by_cases hle : (mv G q l v : ℚ) ≤ ((Dv G q l v - bv G q l v : ℕ) : ℚ) + (r : ℚ)
    · rw [ite_eq_left hle, add_zero]
      have hmM : mv G q l v ≤ M := by exact_mod_cast hM_cast ▸ hle
      exact_mod_cast Nat.choose_le_choose 2 hmM
    · rw [ite_eq_right hle, add_assoc ((mv G q l v : ℚ)), ← hM_cast]
      rw [choose_two_cast (mv G q l v), choose_two_cast M]
      have hdiff_nn : 0 ≤ (mv G q l v : ℚ) + (M : ℚ) - 1 := by
        have hlt : (M : ℚ) < (mv G q l v : ℚ) := lt_of_not_ge (hM_cast ▸ hle)
        have hm1 : (1 : ℚ) ≤ (mv G q l v : ℚ) := by
          have : 1 ≤ mv G q l v := by
            have : M < mv G q l v := by exact_mod_cast hlt
            omega
          exact_mod_cast this
        have hM0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg _
        linarith
      have hsub_le : (mv G q l v : ℚ) - (M : ℚ) ≤ RN G q l v := by linarith
      have hprod : ((mv G q l v : ℚ) - (M : ℚ)) * ((mv G q l v : ℚ) + (M : ℚ) - 1) ≤
          RN G q l v * ((mv G q l v : ℚ) + (M : ℚ)) := by
        calc ((mv G q l v : ℚ) - (M : ℚ)) * ((mv G q l v : ℚ) + (M : ℚ) - 1)
            ≤ RN G q l v * ((mv G q l v : ℚ) + (M : ℚ) - 1) :=
              mul_le_mul_of_nonneg_right hsub_le hdiff_nn
          _ ≤ RN G q l v * ((mv G q l v : ℚ) + (M : ℚ)) := by
              have hRN : 0 ≤ RN G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
              nlinarith
      linarith
  have hs_bd := choose_two_sub_le (Dv G q l v) (bv G q l v)
  rw [hr]
  linarith

lemma bv_sum_ge {G : SimpleGraph V} [DecidableRel G.Adj] (q : ℕ) (l : V) :
    ((q : ℚ) + 1 - ((highSet G q).card : ℚ)) * ((posPartners G q l ∩ lowSet G q).card : ℚ) -
      (Fpos G q : ℚ) ≤
    ∑ v ∈ Finset.univ \ highSet G q, (bv G q l v : ℚ) := by
  let B := posPartners G q l ∩ lowSet G q
  let Vnh := Finset.univ \ highSet G q
  have hswap : ∑ v ∈ Vnh, (bv G q l v : ℚ) =
      ∑ y ∈ B, ((G.neighborFinset y ∩ Vnh).card : ℚ) := by
    have h1 : ∀ v ∈ Vnh, (bv G q l v : ℚ) =
        ∑ y ∈ B, if G.Adj y v then (1 : ℚ) else 0 := fun v _ => by
      unfold bv
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      congr 1; ext y; simp only [B, mem_filter, mem_inter, mem_neighborFinset, adj_comm]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    congr 1; ext v; simp [Vnh]; tauto
  rw [hswap]
  have hy_bd : ∀ y ∈ B,
      (q : ℚ) + 1 - (deficiency G q y : ℚ) - ((highSet G q).card : ℚ) ≤
        ((G.neighborFinset y ∩ Vnh).card : ℚ) := by
    intro y hy
    have hpart : G.neighborFinset y =
        (G.neighborFinset y ∩ Vnh) ∪ (G.neighborFinset y ∩ highSet G q) := by
      ext v; simp [Vnh]; tauto
    have hdisj : Disjoint (G.neighborFinset y ∩ Vnh) (G.neighborFinset y ∩ highSet G q) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp [Vnh] at h1 h2; exact h1.2 h2.2
    have hcard_eq : G.degree y =
        (G.neighborFinset y ∩ Vnh).card + (G.neighborFinset y ∩ highSet G q).card := by
      conv_lhs => rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
    have hhigh_le : (G.neighborFinset y ∩ highSet G q).card ≤ (highSet G q).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hdeg_eq : (G.degree y : ℚ) = (q : ℚ) + 1 - (deficiency G q y : ℚ) := by
      unfold deficiency; push_cast; ring
    have hcard_q : (G.degree y : ℚ) =
        ((G.neighborFinset y ∩ Vnh).card : ℚ) + ((G.neighborFinset y ∩ highSet G q).card : ℚ) := by
      exact_mod_cast hcard_eq
    have hhigh_q : ((G.neighborFinset y ∩ highSet G q).card : ℚ) ≤ ((highSet G q).card : ℚ) := by
      exact_mod_cast hhigh_le
    linarith
  have hsum_fy : ∑ y ∈ B, (deficiency G q y : ℚ) ≤ (Fpos G q : ℚ) := by
    have h1 : ∀ y ∈ B, (deficiency G q y : ℚ) = ((deficiency G q y).toNat : ℚ) := fun y hy => by
      have hy_low : y ∈ lowSet G q := (Finset.mem_inter.mp hy).2
      exact_mod_cast (Int.toNat_of_nonneg (mem_lowSet.mp hy_low).le).symm
    rw [Finset.sum_congr rfl h1]
    unfold Fpos
    push_cast
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  calc ((q : ℚ) + 1 - ((highSet G q).card : ℚ)) * (B.card : ℚ) - (Fpos G q : ℚ)
      ≤ ∑ y ∈ B, ((q : ℚ) + 1 - ((highSet G q).card : ℚ)) - ∑ y ∈ B, (deficiency G q y : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; linarith
    _ = ∑ y ∈ B, ((q : ℚ) + 1 - (deficiency G q y : ℚ) - ((highSet G q).card : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ y ∈ B, ((G.neighborFinset y ∩ Vnh).card : ℚ) := Finset.sum_le_sum hy_bd

lemma sum_bv_choose_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) :
    ∑ v : V, (bv G q l v).choose 2 ≤ ((posPartners G q l ∩ lowSet G q).card).choose 2 := by
  let B := posPartners G q l ∩ lowSet G q
  let F : V → Finset (Finset V) := fun v => (G.neighborFinset v ∩ B).powersetCard 2
  have hcard : ∀ v : V, (bv G q l v).choose 2 = (F v).card := fun v => by
    unfold bv F
    rw [Finset.card_powersetCard]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) F := by
    intro v1 _ v2 _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    simp only [F, Finset.mem_powersetCard, Finset.subset_iff, mem_inter,
      mem_neighborFinset] at he1 he2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he1.2
    have hx1 : G.Adj x v1 := (he1.1 (by simp)).1.symm
    have hy1 : G.Adj y v1 := (he1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1.symm
    have hx2 : G.Adj x v2 := (he2.1 (by simp)).1.symm
    have hy2 : G.Adj y v2 := (he2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1.symm
    have hmem1 : v1 ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      mem_inter.mpr ⟨mem_nf_of_adj hx1, mem_nf_of_adj hy1⟩
    have hmem2 : v2 ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      mem_inter.mpr ⟨mem_nf_of_adj hx2, mem_nf_of_adj hy2⟩
    have h2 := Finset.one_lt_card.mpr ⟨v1, hmem1, v2, hmem2, hne⟩
    exact absurd (hfree x y hxy) (by omega)
  rw [← Finset.card_biUnion hdisj, ← Finset.card_powersetCard 2 B]
  refine Finset.card_le_card ?_
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨v, _, hv⟩
  simp only [F, Finset.mem_powersetCard] at hv
  rw [Finset.mem_powersetCard]
  exact ⟨hv.1.trans Finset.inter_subset_right, hv.2⟩

lemma missing_reg_pairs_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2) (l : V) :
    ((posPartners G q l ∩ regSet G q).card).choose 2 ≤
      (∑ v : V, (mv G q l v).choose 2) +
      ((posPartners G q l ∩ regSet G q).card +
        ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v) / 2 := by
  let S_m := posPartners G q l ∩ regSet G q
  let F : V → Finset (Finset V) := fun v => (G.neighborFinset v ∩ S_m).powersetCard 2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) F := by
    intro v1 _ v2 _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    simp only [F, Finset.mem_powersetCard, Finset.subset_iff, mem_inter,
      mem_neighborFinset] at he1 he2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he1.2
    have hmem1 : v1 ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      mem_inter.mpr ⟨mem_nf_of_adj (he1.1 (by simp)).1.symm,
        mem_nf_of_adj (he1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1.symm⟩
    have hmem2 : v2 ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      mem_inter.mpr ⟨mem_nf_of_adj (he2.1 (by simp)).1.symm,
        mem_nf_of_adj (he2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1.symm⟩
    have h2 := Finset.one_lt_card.mpr ⟨v1, hmem1, v2, hmem2, hne⟩
    exact absurd (hfree x y hxy) (by omega)
  let Cov := (Finset.univ : Finset V).biUnion F
  let Miss := S_m.powersetCard 2 \ Cov
  have hcov_sub : Cov ⊆ S_m.powersetCard 2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, _, hv⟩
    simp only [F, Finset.mem_powersetCard] at hv
    exact Finset.mem_powersetCard.mpr ⟨hv.1.trans Finset.inter_subset_right, hv.2⟩
  have hsplit : (S_m.card).choose 2 = Cov.card + Miss.card := by
    rw [← Finset.card_powersetCard 2 S_m, Finset.card_sdiff_of_subset hcov_sub]
    have hle : Cov.card ≤ (S_m.powersetCard 2).card := Finset.card_le_card hcov_sub
    omega
  have hcov_card : Cov.card = ∑ v : V, (mv G q l v).choose 2 := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold F mv
    rw [Finset.card_powersetCard]
  have hmiss_bd : 2 * Miss.card ≤
      S_m.card + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v := by
    let P := (S_m ×ˢ S_m).filter fun p => p.1 ≠ p.2 ∧ p.2 ∈ posPartners G q p.1
    have hmiss_inj : 2 * Miss.card ≤ P.card := by
      let g : Finset V → Finset (V × V) := fun e => (e ×ˢ e).filter fun p => p.1 ≠ p.2
      have hg_card : ∀ e ∈ Miss, (g e).card = 2 := by
        intro e he
        rw [mem_sdiff, Finset.mem_powersetCard] at he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he.1.2
        have hge : g {a, b} = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [g, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩ <;> simp_all
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm]
        rw [hge, Finset.card_pair]
        intro h
        exact hab (Prod.mk.inj h).1
      have hg_disj : (Miss : Set (Finset V)).PairwiseDisjoint g := by
        intro e1 he1 e2 he2 hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        simp only [g, mem_filter, mem_product] at h1 h2
        rw [mem_coe, mem_sdiff, Finset.mem_powersetCard] at he1 he2
        obtain ⟨a1, b1, hab1, rfl⟩ := Finset.card_eq_two.mp he1.1.2
        obtain ⟨a2, b2, hab2, rfl⟩ := Finset.card_eq_two.mp he2.1.2
        have hx1 : x = a1 ∨ x = b1 := by simpa using h1.1.1
        have hy1 : y = a1 ∨ y = b1 := by simpa using h1.1.2
        have hx2 : x = a2 ∨ x = b2 := by simpa using h2.1.1
        have hy2 : y = a2 ∨ y = b2 := by simpa using h2.1.2
        have heq1 : ({a1, b1} : Finset V) = {x, y} := by
          rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
          · exact absurd rfl h1.2
          · rfl
          · exact Finset.pair_comm _ _
          · exact absurd rfl h1.2
        have heq2 : ({a2, b2} : Finset V) = {x, y} := by
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact absurd rfl h2.2
          · rfl
          · exact Finset.pair_comm _ _
          · exact absurd rfl h2.2
        exact hne (heq1.trans heq2.symm)
      have himg : Miss.biUnion g ⊆ P := by
        intro ⟨x, y⟩ hp
        rcases Finset.mem_biUnion.mp hp with ⟨e, he, hxy⟩
        rw [mem_sdiff, Finset.mem_powersetCard] at he
        simp only [g, mem_filter, mem_product] at hxy
        have hxS : x ∈ S_m := he.1.1 hxy.1.1
        have hyS : y ∈ S_m := he.1.1 hxy.1.2
        have hcod0 : codeg G x y = 0 := by
          by_contra hnz
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hv
          apply he.2
          refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_powersetCard.mpr ⟨?_,
            he.1.2⟩⟩
          intro z hz
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he.1.2
          have hx_ab : x = a ∨ x = b := by simpa using hxy.1.1
          have hy_ab : y = a ∨ y = b := by simpa using hxy.1.2
          have hz_ab : z = a ∨ z = b := by simpa using hz
          have hadj_z : G.Adj v z := by
            rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl <;>
              rcases hz_ab with rfl | rfl
            all_goals first | exact absurd rfl hxy.2 | exact hv.1.symm | exact hv.2.symm
          exact mem_inter.mpr ⟨mem_nf_of_adj hadj_z, he.1.1 hz⟩
        have hx_reg : deficiency G q x = 0 := mem_regSet.mp (mem_inter.mp hxS).2
        have hy_reg : deficiency G q y = 0 := mem_regSet.mp (mem_inter.mp hyS).2
        have hZ : 0 < ZMat G q x y := by
          rw [ZMat_offDiag G q hxy.2, hcod0, hx_reg, hy_reg]
          split_ifs <;> norm_num
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, hxy.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hZ⟩⟩
      calc 2 * Miss.card = ∑ _e ∈ Miss, 2 := by simp [mul_comm]
        _ = ∑ e ∈ Miss, (g e).card := (Finset.sum_congr rfl hg_card).symm
        _ = (Miss.biUnion g).card := (Finset.card_biUnion hg_disj).symm
        _ ≤ P.card := Finset.card_le_card himg
    have hP_bd : P.card ≤ S_m.card + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v := by
      have hfib : P.card ≤ ∑ x ∈ S_m, (posPartners G q x).card := by
        have hpart : P = S_m.biUnion (fun x => P.filter fun p => p.1 = x) := by
          ext ⟨x, y⟩
          simp only [P, mem_biUnion, mem_filter, mem_product]
          tauto
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        · refine Finset.sum_le_sum fun x _ => ?_
          have himg : (P.filter fun p => p.1 = x).image Prod.snd ⊆ posPartners G q x := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨⟨x', y'⟩, hp, rfl⟩
            simp only [P, mem_filter] at hp
            rw [← hp.2]
            exact hp.1.2.2
          have hinj : Set.InjOn Prod.snd ((P.filter fun p => p.1 = x) : Set (V × V)) := by
            rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
            simp only [mem_coe, mem_filter] at h1 h2
            simp only at heq
            ext <;> simp [h1.2, h2.2, heq]
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card himg
        · intro x1 _ x2 _ hne
          refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
          simp only [mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hsum_reg : ∑ x ∈ S_m, (posPartners G q x).card ≤
          S_m.card + ∑ x ∈ S_m, cfPos G q x := by
        calc ∑ x ∈ S_m, (posPartners G q x).card
            ≤ ∑ x ∈ S_m, (1 + cfPos G q x) := Finset.sum_le_sum fun x hx =>
              posPartners_reg_card_le hfree q hcard (Finset.mem_inter.mp hx).2
          _ = S_m.card + ∑ x ∈ S_m, cfPos G q x := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hswap : ∑ x ∈ S_m, cfPos G q x =
          ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v := by
        have h1 : ∀ x ∈ S_m, cfPos G q x =
            ∑ v ∈ lowSet G q, if G.Adj x v then (deficiency G q v).toNat else 0 := fun x _ => by
          unfold cfPos
          rw [← Finset.sum_filter]
          have hsub : (G.neighborFinset x).filter (· ∈ lowSet G q) ⊆ G.neighborFinset x :=
            Finset.filter_subset _ _
          refine (Finset.sum_subset hsub ?_).symm.trans ?_
          · intro v hv hnot
            rw [mem_neighborFinset] at hv
            rw [mem_filter, not_and] at hnot
            have hv_nlow : v ∉ lowSet G q := fun h => hnot (mem_nf_of_adj hv) h
            rw [mem_lowSet, not_lt] at hv_nlow
            exact Int.toNat_of_nonpos hv_nlow
          · congr 1; ext a; simp [mem_neighborFinset]; tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h2 : (∑ x ∈ S_m, if G.Adj x v then (deficiency G q v).toNat else 0) =
            ∑ _x ∈ S_m.filter (fun x => G.Adj x v), (deficiency G q v).toNat := by
          rw [Finset.sum_filter]
        rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 1; unfold mv; congr 1; ext x; simp [S_m, adj_comm]; tauto
      linarith
    linarith
  have h_eq : (posPartners G q l ∩ regSet G q).card.choose 2 =
      (∑ v : V, (mv G q l v).choose 2) + Miss.card := by
    rw [← hcov_card]; exact hsplit
  have h_miss : 2 * Miss.card ≤ (posPartners G q l ∩ regSet G q).card +
      ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v := by
    linarith
  omega

lemma large_blocks_total_size {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (l : V) (T : Finset V) (t : ℕ)
    (ht_pos : 0 < t) (hT : ∀ v ∈ T, t ≤ mv G q l v)
    (hm_lt : ((posPartners G q l ∩ regSet G q).card : ℚ) < (t : ℚ) ^ 2) :
    (∑ v ∈ T, (mv G q l v : ℚ)) ≤
      ((posPartners G q l ∩ regSet G q).card : ℚ) /
        (1 - ((posPartners G q l ∩ regSet G q).card : ℚ) / (t : ℚ) ^ 2) ∧
    (T.card : ℚ) ≤ (∑ v ∈ T, (mv G q l v : ℚ)) / (t : ℚ) := by
  let S_m := posPartners G q l ∩ regSet G q
  let I : ℚ := ∑ v ∈ T, (mv G q l v : ℚ)
  have hT_le : (T.card : ℚ) ≤ I / (t : ℚ) := by
    have h1 : (T.card : ℚ) * (t : ℚ) ≤ I := by
      calc (T.card : ℚ) * (t : ℚ)
          = ∑ _v ∈ T, (t : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T, (mv G q l v : ℚ) := Finset.sum_le_sum fun v hv => by
            exact_mod_cast hT v hv
    have ht_q : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht_pos
    exact (le_div_iff₀ ht_q).mpr h1
  refine ⟨?_, hT_le⟩
  let p : V → ℕ := fun i => (T.filter fun v => G.Adj v i).card
  have hI_eq : I = ∑ i ∈ S_m, (p i : ℚ) := by
    have h1 : ∀ v ∈ T, (mv G q l v : ℚ) = ∑ i ∈ S_m, if G.Adj v i then (1 : ℚ) else 0 :=
      fun v _ => by
        unfold mv
        rw [Finset.sum_boole]
        norm_cast
        congr 1; ext i; simp [S_m]; tauto
    rw [show I = ∑ v ∈ T, (mv G q l v : ℚ) from rfl, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_boole]
  have hCS : I ^ 2 ≤ (S_m.card : ℚ) * ∑ i ∈ S_m, (p i : ℚ) ^ 2 := by
    rw [hI_eq]
    have hdiff : 0 ≤ ∑ i ∈ S_m, ∑ j ∈ S_m, ((p i : ℚ) - (p j : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ i ∈ S_m, ∑ j ∈ S_m, ((p i : ℚ) - (p j : ℚ)) ^ 2 =
        2 * ((S_m.card : ℚ) * ∑ i ∈ S_m, (p i : ℚ) ^ 2) - 2 * (∑ i ∈ S_m, (p i : ℚ)) ^ 2 := by
      have h1 : ∀ i ∈ S_m, ∑ j ∈ S_m, ((p i : ℚ) - (p j : ℚ)) ^ 2 =
          (S_m.card : ℚ) * (p i : ℚ) ^ 2 - 2 * (p i : ℚ) * (∑ j ∈ S_m, (p j : ℚ)) +
            ∑ j ∈ S_m, (p j : ℚ) ^ 2 := fun i _ => by
        have hsq : ∀ j ∈ S_m, ((p i : ℚ) - (p j : ℚ)) ^ 2 =
            (p i : ℚ) ^ 2 - 2 * (p i : ℚ) * (p j : ℚ) + (p j : ℚ) ^ 2 := fun j _ => by ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      simp only [← Finset.mul_sum]
      ring
    linarith
  have hsum_p2 : ∑ i ∈ S_m, (p i : ℚ) ^ 2 ≤ I + (T.card : ℚ) * ((T.card : ℚ) - 1) := by
    have h2 : ∀ i ∈ S_m, (p i : ℚ) ^ 2 = (p i : ℚ) + 2 * ((p i).choose 2 : ℚ) := fun i _ => by
      rw [choose_two_cast (p i)]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← hI_eq]
    have hpair : ∑ i ∈ S_m, (p i).choose 2 ≤ T.card.choose 2 := by
      let G_inc := S_m.biUnion fun i =>
        ((T.filter fun v => G.Adj v i).powersetCard 2).map
          ⟨fun e => (i, e), fun e1 e2 h => (Prod.mk.inj h).2⟩
      have hsum_eq : ∑ i ∈ S_m, (p i).choose 2 = G_inc.card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_map, Finset.card_powersetCard]
        · intro i1 _ i2 _ hne
          refine Finset.disjoint_left.mpr fun ⟨j, e⟩ h1 h2 => ?_
          simp only [Finset.mem_map] at h1 h2
          rcases h1 with ⟨e1, _, he1⟩
          rcases h2 with ⟨e2, _, he2⟩
          exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
      have hinj : Set.InjOn Prod.snd (G_inc : Set (V × Finset V)) := by
        rintro ⟨i1, e1⟩ h1 ⟨i2, e2⟩ h2 heq
        simp only at heq
        subst heq
        by_contra hne
        have hi_ne : i1 ≠ i2 := fun h => hne (by rw [h])
        rcases Finset.mem_biUnion.mp h1 with ⟨j1, _, hj1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨j2, _, hj2⟩
        simp only [Finset.mem_map, Finset.mem_powersetCard] at hj1 hj2
        rcases hj1 with ⟨e1', he1', hpe1⟩
        rcases hj2 with ⟨e2', he2', hpe2⟩
        have h_e1 : e1' = e1 := (Prod.mk.inj hpe1).2
        have h_e2 : e2' = e1 := (Prod.mk.inj hpe2).2
        have h_i1 : j1 = i1 := (Prod.mk.inj hpe1).1
        have h_i2 : j2 = i2 := (Prod.mk.inj hpe2).1
        rw [h_e1] at he1'
        rw [h_e2] at he2'
        rw [h_i1] at he1'
        rw [h_i2] at he2'
        obtain ⟨v1, v2, hv12, he1_eq⟩ := Finset.card_eq_two.mp he1'.2
        have hv1_1 : G.Adj v1 i1 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
        have hv2_1 : G.Adj v2 i1 := (Finset.mem_filter.mp (he1'.1 (by rw [he1_eq]; simp))).2
        have hv1_2 : G.Adj v1 i2 := (Finset.mem_filter.mp (he2'.1 (by rw [he1_eq]; simp))).2
        have hv2_2 : G.Adj v2 i2 := (Finset.mem_filter.mp (he2'.1 (by rw [he1_eq]; simp))).2
        have hm1 : i1 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
          mem_inter.mpr ⟨mem_nf_of_adj hv1_1, mem_nf_of_adj hv2_1⟩
        have hm2 : i2 ∈ G.neighborFinset v1 ∩ G.neighborFinset v2 :=
          mem_inter.mpr ⟨mem_nf_of_adj hv1_2, mem_nf_of_adj hv2_2⟩
        have h2card := Finset.one_lt_card.mpr ⟨i1, hm1, i2, hm2, hi_ne⟩
        exact absurd (hfree v1 v2 hv12) (by omega)
      have himg : G_inc.image Prod.snd ⊆ T.powersetCard 2 := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨i, e'⟩, hi, rfl⟩
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        simp only [Finset.mem_map, Finset.mem_powersetCard] at hj
        rcases hj with ⟨e1, he1, hpe⟩
        rw [← (Prod.mk.inj hpe).2]
        exact Finset.mem_powersetCard.mpr ⟨he1.1.trans (Finset.filter_subset _ _), he1.2⟩
      calc ∑ i ∈ S_m, (p i).choose 2
          = G_inc.card := hsum_eq
        _ = (G_inc.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (T.powersetCard 2).card := Finset.card_le_card himg
        _ = T.card.choose 2 := Finset.card_powersetCard 2 T
    have hpair_q : ∑ i ∈ S_m, ((p i).choose 2 : ℚ) ≤ (T.card.choose 2 : ℚ) := by
      exact_mod_cast hpair
    rw [choose_two_cast T.card] at hpair_q
    linarith
  have hT_prod : (T.card : ℚ) * ((T.card : ℚ) - 1) ≤ I ^ 2 / (t : ℚ) ^ 2 := by
    have hT0 : 0 ≤ (T.card : ℚ) := Nat.cast_nonneg _
    have ht_q : 0 < (t : ℚ) := by exact_mod_cast ht_pos
    have hT_sq : (T.card : ℚ) ^ 2 ≤ I ^ 2 / (t : ℚ) ^ 2 := by
      have : (T.card : ℚ) ^ 2 ≤ (I / (t : ℚ)) ^ 2 := by nlinarith
      rwa [div_pow] at this
    nlinarith
  have hI_quad : I ^ 2 ≤ (S_m.card : ℚ) * (I + I ^ 2 / (t : ℚ) ^ 2) := by
    have hm0 : 0 ≤ (S_m.card : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hden_pos : 0 < 1 - (S_m.card : ℚ) / (t : ℚ) ^ 2 := by
    have ht2 : 0 < (t : ℚ) ^ 2 := by positivity
    rw [sub_pos, div_lt_one ht2]
    exact hm_lt
  have hI_le : I * (1 - (S_m.card : ℚ) / (t : ℚ) ^ 2) ≤ (S_m.card : ℚ) := by
    by_cases hI0 : I = 0
    · rw [hI0, zero_mul]; exact Nat.cast_nonneg _
    · have hI_pos : 0 < I := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Ne.symm hI0)
      have hdiv : I ^ 2 * (1 - (S_m.card : ℚ) / (t : ℚ) ^ 2) ≤ (S_m.card : ℚ) * I := by
        have hrew : I ^ 2 * (1 - (S_m.card : ℚ) / (t : ℚ) ^ 2) =
            I ^ 2 - (S_m.card : ℚ) * (I ^ 2 / (t : ℚ) ^ 2) := by ring
        linarith
      nlinarith
  exact (le_div_iff₀ hden_pos).mpr hI_le

lemma mv_add_defPos_le_of_hgamma {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2)
    (eps : ℚ) (hgamma : ∀ u v : V, u ≠ v → ¬ G.Adj u v → eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
    {l v : V} (hl : l ∈ lowSet G q) (hmv : 0 < mv G q l v) :
    (mv G q l v : ℚ) + ((deficiency G q v).toNat : ℚ) ≤ (1 - eps) * (q : ℚ) + 2 := by
  have hv_not : v ∉ insert l (G.neighborFinset l) := by
    intro hmem
    have := (mv_bv_eq_zero_on_N hl hmem).1
    omega
  have hne : l ≠ v := fun h => hv_not (Finset.mem_insert_self l _ |> fun hm => h ▸ hm)
  have hnadj : ¬ G.Adj l v := fun h =>
    hv_not (Finset.mem_insert_of_mem (mem_nf_of_adj h))
  have hN4 := N4_addEdge_le G hfree hne hnadj
  have hsub : G.neighborFinset v ∩ (posPartners G q l ∩ regSet G q) ⊆
      (G.neighborFinset v).filter fun y => codeg G l y = 0 := by
    intro y hy
    simp only [mem_inter] at hy
    have hy_nh : y ∉ highSet G q := by
      have hy_reg := mem_regSet.mp hy.2.2
      rw [mem_highSet]; omega
    exact mem_filter.mpr ⟨hy.1, (posPartners_low_nonhigh hl hy.2.1 hy_nh).2.2⟩
  have hcard_le : mv G q l v ≤ ((G.neighborFinset v).filter fun y => codeg G l y = 0).card :=
    Finset.card_le_card hsub
  have hg := hgamma l v hne hnadj
  have hN4_q : (N4 (addEdge G l v) : ℚ) ≤
      (G.degree v : ℚ) - (mv G q l v : ℚ) := by
    have : N4 (addEdge G l v) ≤ G.degree v - mv G q l v :=
      le_trans hN4 (Nat.sub_le_sub_left hcard_le _)
    have hmv_le : mv G q l v ≤ G.degree v := by
      unfold mv
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    have := (Nat.cast_le (α := ℚ)).mpr this
    rwa [Nat.cast_sub hmv_le] at this
  by_cases hv_low : v ∈ lowSet G q
  · have hfv := mem_lowSet.mp hv_low
    have hdeg_eq : (G.degree v : ℚ) = (q : ℚ) + 1 - ((deficiency G q v).toNat : ℚ) := by
      have h1 : (deficiency G q v : ℤ) = ((deficiency G q v).toNat : ℤ) :=
        (Int.toNat_of_nonneg hfv.le).symm
      have h2 : deficiency G q v = (q : ℤ) + 1 - (G.degree v : ℤ) := rfl
      have h3 : (G.degree v : ℤ) = (q : ℤ) + 1 - ((deficiency G q v).toNat : ℤ) := by omega
      exact_mod_cast h3
    linarith
  · have hfv0 : (deficiency G q v).toNat = 0 := by
      rw [mem_lowSet, not_lt] at hv_low
      exact Int.toNat_of_nonpos hv_low
    have hdeg_le : (G.degree v : ℚ) ≤ (q : ℚ) + 2 := by exact_mod_cast hmax v
    rw [hfv0, Nat.cast_zero, add_zero]
    linarith

lemma triRegDeg_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hFpos : Fpos G q ≤ 2 * q + C_high)
    {l : V} (hl : l ∈ lowSet G q) (K0 : ℕ) (hK0 : deficiency G q l ≤ (K0 : ℤ)) :
    triRegDeg G q l * ((G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1) ≤
      K0 * (q + 1) + 2 * q + C_high := by
  have hcov := triangle_cover hfree q hcard hl
  have hdeg : G.degree l ≤ q + 1 := by
    have := mem_lowSet.mp hl
    unfold deficiency at this
    omega
  have htoNat : (deficiency G q l).toNat ≤ K0 := by omega
  calc triRegDeg G q l * ((G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1)
      ≤ ∑ x ∈ G.neighborFinset l, cfPos G q x := hcov.1
    _ ≤ (deficiency G q l).toNat * G.degree l + Fpos G q := hcov.2
    _ ≤ K0 * (q + 1) + (2 * q + C_high) :=
        Nat.add_le_add (Nat.mul_le_mul htoNat hdeg) hFpos
    _ = K0 * (q + 1) + 2 * q + C_high := by ring

noncomputable def EvNoBv (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l v : V) : ℚ :=
  if (mv G q l v : ℚ) ≤ (Dv G q l v : ℚ) + RL G q l v then 0
  else ((mv G q l v : ℚ) + (Dv G q l v : ℚ) + RL G q l v) * RN G q l v / 2

lemma mv_choose_two_le_no_bv {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) {l v : V}
    (hl : l ∈ lowSet G q) (hv : v ∉ highSet G q) :
    ((mv G q l v).choose 2 : ℚ) ≤
      ((Dv G q l v).choose 2 : ℚ) +
      (((deficiency G q l).toNat : ℚ) + 1) * RL G q l v +
      RL G q l v * (RL G q l v - 1) / 2 + EvNoBv G q l v := by
  obtain ⟨r, hr⟩ := RL_is_nat (G := G) q l v
  let D := Dv G q l v
  let M := D + r
  have hD_le : D ≤ (deficiency G q l).toNat + 1 := by
    have hhl := mem_lowSet.mp hl
    simp only [D, Dv]
    split_ifs
    · omega
    · have h1 : chiInd G q l v ≤ 1 := by simp [chiInd]; split_ifs <;> omega
      have h2 : etaInd G q l v ≤ 1 := by simp [etaInd]; split_ifs <;> omega
      omega
  have hM_choose : (M.choose 2 : ℚ) ≤
      (D.choose 2 : ℚ) + (((deficiency G q l).toNat : ℚ) + 1) * (r : ℚ) +
      (r : ℚ) * ((r : ℚ) - 1) / 2 := by
    rw [choose_two_cast M, choose_two_cast D]
    have hM_cast : (M : ℚ) = (D : ℚ) + (r : ℚ) := by push_cast [M]; ring
    rw [hM_cast]
    have hD_q : (D : ℚ) ≤ ((deficiency G q l).toNat : ℚ) + 1 := by exact_mod_cast hD_le
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hD_q hr0]
  have hm_bd : (mv G q l v : ℚ) ≤ (M : ℚ) + RN G q l v := by
    have h1 := mv_add_bv_le hfree hmax hl hv
    rw [hr] at h1
    have hM_cast : (M : ℚ) = (D : ℚ) + (r : ℚ) := by push_cast [M]; ring
    have hbv0 : (0 : ℚ) ≤ (bv G q l v : ℚ) := Nat.cast_nonneg _
    linarith
  have hm_M : ((mv G q l v).choose 2 : ℚ) ≤ (M.choose 2 : ℚ) + EvNoBv G q l v := by
    unfold EvNoBv
    rw [hr]
    have hM_cast : (M : ℚ) = (D : ℚ) + (r : ℚ) := by push_cast [M]; ring
    by_cases hle : (mv G q l v : ℚ) ≤ (D : ℚ) + (r : ℚ)
    · rw [ite_eq_left hle, add_zero]
      have hmM : mv G q l v ≤ M := by exact_mod_cast hM_cast ▸ hle
      exact_mod_cast Nat.choose_le_choose 2 hmM
    · rw [ite_eq_right hle, choose_two_cast (mv G q l v), choose_two_cast M]
      have hdiff_nn : 0 ≤ (mv G q l v : ℚ) + (M : ℚ) - 1 := by
        have hlt : (M : ℚ) < (mv G q l v : ℚ) := lt_of_not_ge (hM_cast ▸ hle)
        have hm1 : (1 : ℚ) ≤ (mv G q l v : ℚ) := by
          have : 1 ≤ mv G q l v := by
            have : M < mv G q l v := by exact_mod_cast hlt
            omega
          exact_mod_cast this
        have hM0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg _
        linarith
      have hsub_le : (mv G q l v : ℚ) - (M : ℚ) ≤ RN G q l v := by linarith
      have hprod : ((mv G q l v : ℚ) - (M : ℚ)) * ((mv G q l v : ℚ) + (M : ℚ) - 1) ≤
          RN G q l v * ((mv G q l v : ℚ) + (M : ℚ)) := by
        calc ((mv G q l v : ℚ) - (M : ℚ)) * ((mv G q l v : ℚ) + (M : ℚ) - 1)
            ≤ RN G q l v * ((mv G q l v : ℚ) + (M : ℚ) - 1) :=
              mul_le_mul_of_nonneg_right hsub_le hdiff_nn
          _ ≤ RN G q l v * ((mv G q l v : ℚ) + (M : ℚ)) := by
              have hRN : 0 ≤ RN G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
              nlinarith
      have hD_eq : (D : ℚ) = (Dv G q l v : ℚ) := rfl
      have hsq_id : (mv G q l v : ℚ) * ((mv G q l v : ℚ) - 1) - (M : ℚ) * ((M : ℚ) - 1) =
          ((mv G q l v : ℚ) - (M : ℚ)) * ((mv G q l v : ℚ) + (M : ℚ) - 1) := by ring
      have hRN_eq : RN G q l v * ((mv G q l v : ℚ) + (M : ℚ)) =
          ((mv G q l v : ℚ) + (Dv G q l v : ℚ) + (r : ℚ)) * RN G q l v := by
        rw [hM_cast, hD_eq]; ring
      linarith only [hprod, hsq_id, hRN_eq]
  rw [hr]
  linarith only [hm_M, hM_choose]

lemma two_mul_triCount_between_triRegDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) {q : ℕ} {l : V} :
    triRegDeg G q l ≤ 2 * triCount G l ∧
    2 * triCount G l ≤ triRegDeg G q l +
      (G.neighborFinset l ∩ lowSet G q).card + (G.neighborFinset l ∩ highSet G q).card := by
  rw [← two_mul_triCount_eq (G := G) l]
  let T := (G.neighborFinset l ∩ regSet G q).filter fun x => ∃ w : V, G.Adj l w ∧ G.Adj x w
  have hT_eq : triRegDeg G q l = T.card := rfl
  have h1 : T.card ≤ ∑ x ∈ G.neighborFinset l, codeg G l x := by
    calc T.card = ∑ _x ∈ T, 1 := by simp
      _ ≤ ∑ x ∈ T, codeg G l x := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases (Finset.mem_filter.mp hx).2 with ⟨w, hlw, hxw⟩
          exact Finset.card_pos.mpr ⟨w, mem_inter.mpr
            ⟨mem_nf_of_adj hlw, mem_nf_of_adj hxw⟩⟩
      _ ≤ ∑ x ∈ G.neighborFinset l, codeg G l x :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
            fun _ _ _ => Nat.zero_le _
  have h2 : ∑ x ∈ G.neighborFinset l, codeg G l x ≤
      T.card + (G.neighborFinset l ∩ lowSet G q).card + (G.neighborFinset l ∩ highSet G q).card :=
        by
    have hterm : ∀ x ∈ G.neighborFinset l, codeg G l x ≤
        (if x ∈ T then 1 else 0) +
        (if x ∈ G.neighborFinset l ∩ lowSet G q then 1 else 0) +
        (if x ∈ G.neighborFinset l ∩ highSet G q then 1 else 0) := by
      intro x hx
      have hcod_le : codeg G l x ≤ 1 := hfree l x (G.ne_of_adj (adj_of_mem_nf hx))
      by_cases hx_reg : x ∈ regSet G q
      · by_cases hx_tri : ∃ w : V, G.Adj l w ∧ G.Adj x w
        · have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx, hx_reg⟩, hx_tri⟩
          simp [hxT]; omega
        · have hcod0 : codeg G l x = 0 := by
            rw [codeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
            exact hx_tri ⟨w, hw.1, hw.2⟩
          omega
      · rw [mem_regSet] at hx_reg
        by_cases hx_low : x ∈ lowSet G q
        · have hxL : x ∈ G.neighborFinset l ∩ lowSet G q := Finset.mem_inter.mpr ⟨hx, hx_low⟩
          simp [hxL]; omega
        · rw [mem_lowSet, not_lt] at hx_low
          have hxH : x ∈ G.neighborFinset l ∩ highSet G q :=
            Finset.mem_inter.mpr ⟨hx, mem_highSet.mpr (by omega)⟩
          simp [hxH]; omega
    calc ∑ x ∈ G.neighborFinset l, codeg G l x
        ≤ ∑ x ∈ G.neighborFinset l, ((if x ∈ T then 1 else 0) +
            (if x ∈ G.neighborFinset l ∩ lowSet G q then 1 else 0) +
            (if x ∈ G.neighborFinset l ∩ highSet G q then 1 else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ x ∈ G.neighborFinset l, if x ∈ T then 1 else 0) +
          (∑ x ∈ G.neighborFinset l, if x ∈ G.neighborFinset l ∩ lowSet G q then 1 else 0) +
          (∑ x ∈ G.neighborFinset l, if x ∈ G.neighborFinset l ∩ highSet G q then 1 else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ T.card + (G.neighborFinset l ∩ lowSet G q).card +
            (G.neighborFinset l ∩ highSet G q).card := by
          have hT_sub : T ⊆ G.neighborFinset l :=
            (Finset.filter_subset _ _).trans Finset.inter_subset_left
          simp_rw [← Finset.card_filter]
          refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
          · exact Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
          · exact Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
          · exact Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  exact ⟨h1, h2⟩

lemma nat_sqrt_fourth_bounds (q : ℕ) (hq : 4 ≤ q) :
    let t := Nat.sqrt (Nat.sqrt (q ^ 3)) + 1
    q ^ 3 / 4 ≤ t ^ 4 ∧ (t - 1) ^ 4 ≤ q ^ 3 := by
  intro t
  have h1 : (t - 1) ^ 2 ≤ Nat.sqrt (q ^ 3) := by
    change (Nat.sqrt (Nat.sqrt (q ^ 3))) ^ 2 ≤ Nat.sqrt (q ^ 3)
    rw [sq]; exact Nat.sqrt_le _
  have h2 : (Nat.sqrt (q ^ 3)) ^ 2 ≤ q ^ 3 := by rw [sq]; exact Nat.sqrt_le _
  have h3 : (t - 1) ^ 4 ≤ q ^ 3 := by
    calc (t - 1) ^ 4 = ((t - 1) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (q ^ 3)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ q ^ 3 := h2
  have h4 : Nat.sqrt (q ^ 3) < t ^ 2 := by
    change Nat.sqrt (q ^ 3) < (Nat.sqrt (Nat.sqrt (q ^ 3)) + 1) ^ 2
    rw [sq]; exact Nat.lt_succ_sqrt _
  have h5 : q ^ 3 < (Nat.sqrt (q ^ 3) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h6 : 2 ≤ Nat.sqrt (q ^ 3) := by
    rw [Nat.le_sqrt]
    have : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  have h7 : (Nat.sqrt (q ^ 3) + 1) ^ 2 ≤ 4 * (Nat.sqrt (q ^ 3)) ^ 2 := by nlinarith
  have h8 : q ^ 3 ≤ 4 * t ^ 4 := by
    calc q ^ 3 ≤ (Nat.sqrt (q ^ 3) + 1) ^ 2 := h5.le
      _ ≤ 4 * (Nat.sqrt (q ^ 3)) ^ 2 := h7
      _ ≤ 4 * (t ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h4.le 2)
      _ = 4 * t ^ 4 := by ring
  exact ⟨Nat.div_le_of_le_mul h8, h3⟩

end Section4

end Erdos60Ws45
