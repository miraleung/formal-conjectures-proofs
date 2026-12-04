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
public import Erdos60.Ws45.Ws45HmyPart0

/-!
# HMY Stability Theorem (Part 1): Preliminaries, Max-Degree Reduction, and Section 5.1

Formalizes the preliminary hypergraph/projective-plane lemmas (HMY Section 2),
the reduction of HMY Theorem 3.1 to `Δ(G) = q + 1` (HMY Section 4, Claims 4.1–4.5),
and the initiatory `1`-intersecting hypergraph bound (HMY Section 5.1, Claims 5.1–5.8)
from He–Ma–Yang (arXiv:1912.00986v4).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset


section HmySection4

/-- HMY Claim 4.4: for large `q`, there are at most 7 vertices of degree at most `q / 2`. -/
lemma hmy_claim_4_4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) (hq_big : 10 ≤ (1 - c) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 2)
    (he : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    (Finset.univ.filter fun v : V => 2 * G.degree v ≤ q).card ≤ 7 := by
  have hq10 : 10 ≤ q := by
    have : (1 - c) * (q : ℚ) < (q : ℚ) := by nlinarith
    exact_mod_cast (by linarith : (10 : ℚ) ≤ q)
  let S' := Finset.univ.filter fun v : V => 2 * G.degree v ≤ q
  by_contra hno
  push Not at hno
  have hS'_ge : 8 ≤ S'.card := hno
  let d0 : V → ℕ := fun v => ((Finset.univ.erase v).filter fun u => codeg G v u = 0).card
  have hsum_codeg : ∀ v : V,
      ∑ u ∈ Finset.univ.erase v, codeg G v u =
        ∑ x ∈ G.neighborFinset v, (G.degree x - 1) := by
    intro v
    have h1 : ∀ u ∈ Finset.univ.erase v,
        codeg G v u = ∑ x ∈ G.neighborFinset v, if G.Adj x u then 1 else 0 := fun u _ => by
      unfold codeg
      rw [← Finset.card_filter]
      congr 1; ext x; simp [adj_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
    have hvx : v ∈ G.neighborFinset x := (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _
      _).mp hx).symm
    have heq : (Finset.univ.erase v).filter (G.Adj x) = (G.neighborFinset x).erase v := by
      ext w; simp [and_comm]
    rw [heq, card_erase_of_mem hvx]
  have hd0_eq : ∀ v : V, d0 v + ∑ u ∈ Finset.univ.erase v, codeg G v u = q ^ 2 + q := by
    intro v
    have hpart := card_filter_add_card_filter_not' (Finset.univ.erase v) (fun u => codeg G v u = 0)
    have hfilt1 : (Finset.univ.erase v).filter (fun u => ¬ codeg G v u = 0) =
        (Finset.univ.erase v).filter (fun u => codeg G v u = 1) := by
      ext u
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨hne, _⟩, h0⟩
        have hle : codeg G v u ≤ 1 := hfree v u hne.symm
        exact ⟨⟨hne, mem_univ u⟩, by omega⟩
      · rintro ⟨⟨hne, _⟩, h1⟩
        exact ⟨⟨hne, mem_univ u⟩, by omega⟩
    have hsum1 : ∑ u ∈ Finset.univ.erase v, codeg G v u =
        ((Finset.univ.erase v).filter (fun u => codeg G v u = 1)).card := by
      have : ∀ u ∈ Finset.univ.erase v,
          codeg G v u = if codeg G v u = 1 then 1 else 0 := fun u hu => by
        have hle : codeg G v u ≤ 1 := hfree v u (mem_erase.mp hu).1.symm
        interval_cases h : codeg G v u <;> simp
      rw [Finset.sum_congr rfl this, ← Finset.card_filter]
    rw [hfilt1] at hpart
    rw [← hsum1] at hpart
    rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, hV, Nat.add_sub_cancel] at hpart
    omega
  have hd0_lo : ∀ v ∈ S', (q + 1) * (q / 2) ≤ d0 v := by
    intro v hv
    have hdv : 2 * G.degree v ≤ q := (mem_filter.mp hv).2
    have hle : ∑ x ∈ G.neighborFinset v, (G.degree x - 1) ≤ G.degree v * (q + 1) := by
      calc ∑ x ∈ G.neighborFinset v, (G.degree x - 1)
          ≤ ∑ _x ∈ G.neighborFinset v, (q + 1) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := hmax x; omega
        _ = G.degree v * (q + 1) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    have heq := hd0_eq v
    rw [hsum_codeg v] at heq
    obtain ⟨m, hm_eq⟩ := hq_even
    have hm : q / 2 = m := by omega
    rw [hm]
    subst hm_eq
    nlinarith
  have hsum_d0_lo : 4 * q * (q + 1) ≤ ∑ v : V, d0 v := by
    have h1 : ∑ v ∈ S', (q + 1) * (q / 2) ≤ ∑ v ∈ S', d0 v := Finset.sum_le_sum hd0_lo
    have h2 : ∑ v ∈ S', d0 v ≤ ∑ v : V, d0 v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_const, smul_eq_mul] at h1
    obtain ⟨m, rfl⟩ := hq_even
    have hm2 : (m + m) / 2 = m := by omega
    rw [hm2] at h1
    have h3 : 8 * ((m + m + 1) * m) ≤ S'.card * ((m + m + 1) * m) :=
      Nat.mul_le_mul_right _ hS'_ge
    have h4 : 4 * (m + m) * (m + m + 1) = 8 * ((m + m + 1) * m) := by ring
    omega
  have hsum_codeg_all : ∑ v : V, ∑ u ∈ Finset.univ.erase v, codeg G v u =
      2 * ∑ x : V, (G.degree x).choose 2 := by
    simp_rw [hsum_codeg]
    have hswap : (∑ v : V, ∑ x ∈ G.neighborFinset v, (G.degree x - 1)) =
        ∑ x : V, ∑ v ∈ G.neighborFinset x, (G.degree x - 1) := by
      have h1 : ∀ v : V, ∑ x ∈ G.neighborFinset v, (G.degree x - 1) =
          ∑ x : V, if G.Adj v x then (G.degree x - 1) else 0 := fun v => by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp
      have h2 : ∀ x : V, ∑ v ∈ G.neighborFinset x, (G.degree x - 1) =
          ∑ v : V, if G.Adj v x then (G.degree x - 1) else 0 := fun x => by
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [adj_comm]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ x : V, ∑ _v ∈ G.neighborFinset x, (G.degree x - 1) =
        2 * (G.degree x).choose 2 := fun x => by
      rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))).symm
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  have htotal : (∑ v : V, d0 v) + 2 * ∑ x : V, (G.degree x).choose 2 =
      (q ^ 2 + q + 1) * (q ^ 2 + q) := by
    rw [← hsum_codeg_all, ← Finset.sum_add_distrib]
    simp_rw [hd0_eq]
    rw [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul]
  have hconv := sum_choose_two_ge Finset.univ (fun v => G.degree v) (q + 1)
  have hhs : ∑ x : V, G.degree x = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  rw [hhs, Finset.card_univ, hV] at hconv
  have hq12 : q + 1 + 1 = q + 2 := by omega
  rw [hq12] at hconv
  have h_ineq : (4 * (q : ℚ) * ((q : ℚ) + 1)) +
      2 * ((q : ℚ) + 1) * (2 * (G.edgeFinset.card : ℚ)) -
      ((q : ℚ) ^ 2 + (q : ℚ) + 1) * (((q : ℚ) + 1) * ((q : ℚ) + 2)) ≤
      ((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ)) := by
    have h1 : ((∑ v : V, d0 v : ℕ) : ℚ) +
        (2 * (q + 1) * (2 * G.edgeFinset.card) : ℕ) ≤
        (((q ^ 2 + q + 1) * (q ^ 2 + q) + (q ^ 2 + q + 1) * ((q + 1) * (q + 2)) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : (∑ v : V, d0 v) + 2 * (q + 1) * (2 * G.edgeFinset.card) ≤
        (q ^ 2 + q + 1) * (q ^ 2 + q) + (q ^ 2 + q + 1) * ((q + 1) * (q + 2)))
    have h2 : (4 * (q : ℚ) * ((q : ℚ) + 1)) ≤ ((∑ v : V, d0 v : ℕ) : ℚ) := by
      exact_mod_cast hsum_d0_lo
    push_cast at h1 h2
    linarith
  have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
      exact_mod_cast two_mul_EqNum hq_even
    linarith
  have hq_nonneg : (0 : ℚ) ≤ q := by positivity
  have h_mul : 2 * ((q : ℚ) + 1) * ((q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ)) ≤
      2 * ((q : ℚ) + 1) * (2 * (G.edgeFinset.card : ℚ)) := by
    nlinarith
  nlinarith

private lemma hmy_45_arith (q : ℚ) (hq : 100 ≤ q) :
    (26 / 25 : ℚ) * (441 * q ^ 3) + 26 * (4 * q + 2) ^ 2 < 484 * q * (q - 2) ^ 2 := by
  have hdiff : 484 * q * (q - 2) ^ 2 -
      ((26 / 25 : ℚ) * (441 * q ^ 3) + 26 * (4 * q + 2) ^ 2) =
      (q - 100) * ((634 / 25 : ℚ) * q ^ 2 + 184 * q + 19920) + 1991896 := by ring
  have hpos : 0 < (q - 100) * ((634 / 25 : ℚ) * q ^ 2 + 184 * q + 19920) + 1991896 := by
    nlinarith [sq_nonneg q]
  linarith

/-- HMY Claim 4.5: for large `q`, `|S_{q+2}|^2 ≤ 484 * q`. -/
lemma hmy_claim_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) (hq_big : 100 ≤ (1 - c) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 2)
    (he : (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    (Finset.univ.filter fun v : V => G.degree v = q + 2).card ^ 2 ≤ 484 * q := by
  have hq100 : 100 ≤ q := by
    have : (1 - c) * (q : ℚ) < (q : ℚ) := by nlinarith
    exact_mod_cast (by linarith : (100 : ℚ) ≤ q)
  let S2 := Finset.univ.filter fun v : V => G.degree v = q + 2
  let S := Finset.univ.filter fun v : V => G.degree v ≤ q
  let S' := Finset.univ.filter fun v : V => 2 * G.degree v ≤ q
  have hS'_card : S'.card ≤ 7 := hmy_claim_4_4 hq_even hV hc0 hc1 (by linarith) G hfree hmax he
  have hF_bd : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + c * (q : ℚ) + 1 + (S2.card : ℚ) := by
    have hsum := hmy_prop_2_11_sum G hmax
    rw [hV] at hsum
    have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - c * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
      have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
        exact_mod_cast two_mul_EqNum hq_even
      linarith
    have hsum_q : (∑ v : V, (hmyDef G q v : ℚ)) =
        ((q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) - 2 * (G.edgeFinset.card : ℚ) +
          (S2.card : ℚ) := by
      exact_mod_cast hsum
    linarith
  have hf_zero : ∀ v : V, v ∉ S → hmyDef G q v = 0 := fun v hv => by
    simp only [S, mem_filter, mem_univ, true_and, not_le] at hv
    unfold hmyDef; omega
  have hfS_eq : ∑ v ∈ S, hmyDef G q v = ∑ v : V, hmyDef G q v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => G.degree v ≤ q)]
    have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ G.degree v ≤ q), hmyDef G q v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      exact hf_zero v (by simpa [S] using (mem_filter.mp hv).2)
    rw [h0, add_zero]
  -- Helper: for any T ⊆ S2 such that ∀ y ∈ S \ S', |N(y) ∩ T| ≤ 2, and |T ∩ N(S')| ≤ M:
  have hweight : ∀ M : ℕ, (S2.filter fun x => ∃ y ∈ S', G.Adj x y).card ≤ M →
      q * (S2.card - M) ≤ 2 * ∑ v ∈ S, hmyDef G q v := by
    intro M hM
    let S2' := S2.filter fun x => ∀ y ∈ S', ¬ G.Adj x y
    have hS2'_ge : S2.card - M ≤ S2'.card := by
      have hpart := card_filter_add_card_filter_not' S2 (fun x => ∃ y ∈ S', G.Adj x y)
      have hsub : S2.filter (fun x => ¬ ∃ y ∈ S', G.Adj x y) = S2' := by
        ext x; simp [S2']
      rw [hsub] at hpart
      omega
    have h_lo : q * S2'.card ≤ ∑ x ∈ S2', ∑ y ∈ G.neighborFinset x ∩ S, hmyDef G q y := by
      calc q * S2'.card
          = ∑ _x ∈ S2', q := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ x ∈ S2', ∑ y ∈ G.neighborFinset x ∩ S, hmyDef G q y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxdeg : G.degree x = q + 2 := (mem_filter.mp (mem_filter.mp hx).1).2
            have h1 := hmy_prop_2_11_high hV G hfree hxdeg
            have h2 : ∑ y ∈ G.neighborFinset x, hmyDef G q y =
                ∑ y ∈ G.neighborFinset x ∩ S, hmyDef G q y := by
              rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset x)
                (fun y => G.degree y ≤ q)]
              have h0 : ∑ y ∈ (G.neighborFinset x).filter (fun y => ¬ G.degree y ≤ q),
                  hmyDef G q y = 0 := by
                refine Finset.sum_eq_zero fun y hy => hf_zero y (by
                  simpa [S] using (mem_filter.mp hy).2)
              rw [h0, add_zero]
              congr 1; ext y; simp [S]
            omega
    have h_swap : (∑ x ∈ S2', ∑ y ∈ G.neighborFinset x ∩ S, hmyDef G q y) =
        ∑ y ∈ S, (S2'.filter fun x => G.Adj x y).card * hmyDef G q y := by
      have h1 : ∀ x ∈ S2', ∑ y ∈ G.neighborFinset x ∩ S, hmyDef G q y =
          ∑ y ∈ S, if G.Adj x y then hmyDef G q y else 0 := fun x _ => by
        rw [← Finset.sum_filter]
        congr 1; ext y; simp [S, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have h_hi : (∑ y ∈ S, (S2'.filter fun x => G.Adj x y).card * hmyDef G q y) ≤
        2 * ∑ y ∈ S, hmyDef G q y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases hyS' : y ∈ S'
      · have h0 : (S2'.filter fun x => G.Adj x y).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [mem_filter, S2'] at hx
          exact hx.1.2 y hyS' hx.2
        rw [h0, zero_mul]
        exact Nat.zero_le _
      · refine Nat.mul_le_mul_right _ ?_
        by_contra h3
        push Not at h3
        obtain ⟨x1, x2, x3, hx1, hx2, hx3, h12, h13, h23⟩ :=
          Finset.two_lt_card_iff.mp h3
        simp only [mem_filter, S2', S2] at hx1 hx2 hx3
        have hle := hmy_claim_4_3 hq_even hV hc0 hc1 hq_big G hfree he h12 h13 h23
          hx1.1.1.2 hx2.1.1.2 hx3.1.1.2 hx1.2 hx2.2 hx3.2
        exact hyS' (mem_filter.mpr ⟨mem_univ y, hle⟩)
    calc q * (S2.card - M) ≤ q * S2'.card := Nat.mul_le_mul_left q hS2'_ge
      _ ≤ 2 * ∑ y ∈ S, hmyDef G q y := le_trans h_lo (h_swap ▸ h_hi)
  -- First pass: M = 7 * (q / 2)
  have hM1 : (S2.filter fun x => ∃ y ∈ S', G.Adj x y).card ≤ 7 * (q / 2) := by
    have hsub : S2.filter (fun x => ∃ y ∈ S', G.Adj x y) ⊆
        S'.biUnion (fun y => G.neighborFinset y) := by
      intro x hx
      rcases (mem_filter.mp hx).2 with ⟨y, hyS', hxy⟩
      exact mem_biUnion.mpr ⟨y, hyS', (mem_neighborFinset _ _ _).mpr hxy.symm⟩
    calc (S2.filter fun x => ∃ y ∈ S', G.Adj x y).card
        ≤ (S'.biUnion (fun y => G.neighborFinset y)).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ S', (G.neighborFinset y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S', (q / 2) := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [card_neighborFinset_eq_degree]
          have := (mem_filter.mp hy).2
          omega
      _ = S'.card * (q / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 7 * (q / 2) := Nat.mul_le_mul_right _ hS'_card
  have hS2_le_4q : S2.card ≤ 4 * q := by
    have hw1 := hweight (7 * (q / 2)) hM1
    rw [hfS_eq] at hw1
    have hw1_q : (q : ℚ) * ((S2.card : ℚ) - 7 * ((q / 2 : ℕ) : ℚ)) ≤
        2 * ((q : ℚ) + c * (q : ℚ) + 1 + (S2.card : ℚ)) := by
      have h_nat : ((q * (S2.card - 7 * (q / 2)) : ℕ) : ℚ) ≤
          2 * ∑ v : V, (hmyDef G q v : ℚ) := by
        have h1 : ((q * (S2.card - 7 * (q / 2)) : ℕ) : ℚ) ≤
            ((2 * ∑ v : V, hmyDef G q v : ℕ) : ℚ) := by exact_mod_cast hw1
        simpa [Nat.cast_mul, Nat.cast_sum] using h1
      have hsub_q : (S2.card : ℚ) - 7 * ((q / 2 : ℕ) : ℚ) ≤ ((S2.card - 7 * (q / 2) : ℕ) : ℚ) := by
        by_cases hle : 7 * (q / 2) ≤ S2.card
        · rw [Nat.cast_sub hle]; push_cast; rfl
        · push Not at hle
          rw [Nat.sub_eq_zero_of_le (by omega : S2.card ≤ 7 * (q / 2))]
          simp; exact_mod_cast (by omega : S2.card ≤ 7 * (q / 2))
      have hmul : (q : ℚ) * ((S2.card : ℚ) - 7 * ((q / 2 : ℕ) : ℚ)) ≤
          ((q * (S2.card - 7 * (q / 2)) : ℕ) : ℚ) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsub_q (by positivity)
      linarith [hF_bd, h_nat, hmul]
    have hq2_q : ((q / 2 : ℕ) : ℚ) = (q : ℚ) / 2 := by
      obtain ⟨m, rfl⟩ := hq_even
      have : (m + m) / 2 = m := by omega
      rw [this]; push_cast; ring
    rw [hq2_q] at hw1_q
    have hq_q : (100 : ℚ) ≤ q := by exact_mod_cast hq100
    have : (S2.card : ℚ) ≤ 4 * (q : ℚ) := by nlinarith
    exact_mod_cast this
  -- Second pass: for each v ∈ S', |N(v) ∩ S2|^2 ≤ 9 * q
  have hS'_deg_S2 : ∀ v ∈ S', (G.neighborFinset v ∩ S2).card ^ 2 ≤ 9 * q := by
    intro v hv
    let T := G.neighborFinset v ∩ S2
    let t := T.card
    by_cases ht0 : t = 0
    · simp [t] at ht0; change T.card ^ 2 ≤ 9 * q; rw [ht0]; simp
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    -- Sets (N(u) \ {v}) for u ∈ T are pairwise disjoint and disjoint from {v}
    have hdisj : (T : Set V).PairwiseDisjoint fun u => (G.neighborFinset u).erase v := by
      intro u1 hu1 u2 hu2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [mem_erase, mem_neighborFinset] at hw1 hw2
      have h1 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          hu1).1).symm,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hu2).1).symm⟩
      have h2 : w ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw1.2, (mem_neighborFinset _ _ _).mpr hw2.2⟩
      have := Finset.one_lt_card.mpr ⟨v, h1, w, h2, hw1.1.symm⟩
      have := hfree u1 u2 hne
      omega
    have hv_nmem : ∀ u ∈ T, v ∉ (G.neighborFinset u).erase v := fun u _ h =>
      (mem_erase.mp h).1 rfl
    have hF_lo : hmyDef G q v + ∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w ≤
        ∑ x : V, hmyDef G q x := by
      have hsub : insert v (T.biUnion fun u => (G.neighborFinset u).erase v) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hv_nbi : v ∉ T.biUnion fun u => (G.neighborFinset u).erase v := by
        intro h
        rcases mem_biUnion.mp h with ⟨u, hu, hwu⟩
        exact hv_nmem u hu hwu
      calc hmyDef G q v + ∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w
          = hmyDef G q v + ∑ w ∈ T.biUnion (fun u => (G.neighborFinset u).erase v),
              hmyDef G q w := by rw [Finset.sum_biUnion hdisj]
        _ = ∑ w ∈ insert v (T.biUnion fun u => (G.neighborFinset u).erase v), hmyDef G q w := by
            rw [Finset.sum_insert hv_nbi]
        _ ≤ ∑ w : V, hmyDef G q w := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h_each : ∀ u ∈ T, q ≤ hmyDef G q v + ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w := by
      intro u hu
      have hu_deg : G.degree u = q + 2 := (mem_filter.mp (mem_inter.mp hu).2).2
      have h1 := hmy_prop_2_11_high hV G hfree hu_deg
      have hvu : v ∈ G.neighborFinset u :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hu).1).symm
      rw [← Finset.add_sum_erase _ _ hvu] at h1
      exact h1
    have hsum_T : t * q ≤ t * hmyDef G q v +
        ∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w := by
      calc t * q = ∑ _u ∈ T, q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ T, (hmyDef G q v + ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w) :=
            Finset.sum_le_sum h_each
        _ = t * hmyDef G q v + ∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hdv_ge : t ≤ G.degree v := by
      calc t ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree v := card_neighborFinset_eq_degree G v
    have hF_6q : (∑ x : V, hmyDef G q x : ℚ) ≤ 6 * (q : ℚ) + 1 := by
      have : (S2.card : ℚ) ≤ 4 * (q : ℚ) := by exact_mod_cast hS2_le_4q
      nlinarith [hF_bd]
    have hF_lo_q : (t : ℚ) * (q : ℚ) - ((t : ℚ) - 1) * (hmyDef G q v : ℚ) ≤
        6 * (q : ℚ) + 1 := by
      have h1 : (t : ℚ) * (q : ℚ) ≤ (t : ℚ) * (hmyDef G q v : ℚ) +
          ((∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w : ℕ) : ℚ) := by
        exact_mod_cast hsum_T
      have h2 : (hmyDef G q v : ℚ) +
          ((∑ u ∈ T, ∑ w ∈ (G.neighborFinset u).erase v, hmyDef G q w : ℕ) : ℚ) ≤
          ((∑ x : V, hmyDef G q x : ℕ) : ℚ) := by
        exact_mod_cast hF_lo
      push_cast at h1
      push_cast at h2
      linarith
    have hfv_le : (hmyDef G q v : ℚ) ≤ (q : ℚ) + 1 - (t : ℚ) := by
      unfold hmyDef
      have : G.degree v ≤ q + 1 := by have := (mem_filter.mp hv).2; omega
      rw [Nat.cast_sub (by omega)]
      push_cast
      have : (t : ℚ) ≤ (G.degree v : ℚ) := by exact_mod_cast hdv_ge
      linarith
    have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht1
      linarith
    have hquad : ((t : ℚ) - 1) ^ 2 + (q : ℚ) ≤ 6 * (q : ℚ) + 1 := by nlinarith
    have hq_q : (100 : ℚ) ≤ q := by exact_mod_cast hq100
    have ht_le : (t : ℚ) ^ 2 ≤ 9 * (q : ℚ) := by nlinarith
    exact_mod_cast ht_le
  -- Sum over S': |S2 ∩ N(S')| ≤ 7 * 3 * √q = 21 √q, i.e., |S2 ∩ N(S')|^2 ≤ 441 * q
  let M_set := S2.filter fun x => ∃ y ∈ S', G.Adj x y
  have hM_sq : M_set.card ^ 2 ≤ 441 * q := by
    have hsub : M_set ⊆ S'.biUnion (fun y => G.neighborFinset y ∩ S2) := by
      intro x hx
      simp only [M_set, mem_filter] at hx
      rcases hx.2 with ⟨y, hyS', hxy⟩
      exact mem_biUnion.mpr ⟨y, hyS', mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxy.symm, hx.1⟩⟩
    have hM_sum : M_set.card ≤ ∑ y ∈ S', (G.neighborFinset y ∩ S2).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcs := sq_sum_le_card_mul_sum_sq (s := S')
      (f := fun y => (G.neighborFinset y ∩ S2).card)
    calc M_set.card ^ 2
        ≤ (∑ y ∈ S', (G.neighborFinset y ∩ S2).card) ^ 2 := Nat.pow_le_pow_left hM_sum 2
      _ ≤ S'.card * ∑ y ∈ S', (G.neighborFinset y ∩ S2).card ^ 2 := hcs
      _ ≤ 7 * ∑ _y ∈ S', (9 * q) :=
          Nat.mul_le_mul hS'_card (Finset.sum_le_sum fun y hy => hS'_deg_S2 y hy)
      _ = 7 * (S'.card * (9 * q)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 7 * (7 * (9 * q)) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ hS'_card)
      _ = 441 * q := by ring
  have hw2 := hweight M_set.card (le_refl _)
  rw [hfS_eq] at hw2
  have hw2_q : (q : ℚ) * ((S2.card : ℚ) - (M_set.card : ℚ)) ≤
      2 * ((q : ℚ) + c * (q : ℚ) + 1 + (S2.card : ℚ)) := by
    have h1 : ((q * (S2.card - M_set.card) : ℕ) : ℚ) ≤
        2 * ∑ v : V, (hmyDef G q v : ℚ) := by
      have h0 : ((q * (S2.card - M_set.card) : ℕ) : ℚ) ≤
          ((2 * ∑ v : V, hmyDef G q v : ℕ) : ℚ) := by exact_mod_cast hw2
      simpa [Nat.cast_mul, Nat.cast_sum] using h0
    have hsub_q : (S2.card : ℚ) - (M_set.card : ℚ) ≤ ((S2.card - M_set.card : ℕ) : ℚ) := by
      by_cases hle : M_set.card ≤ S2.card
      · rw [Nat.cast_sub hle]
      · push Not at hle
        rw [Nat.sub_eq_zero_of_le (by omega : S2.card ≤ M_set.card)]
        simp; exact_mod_cast (by omega : S2.card ≤ M_set.card)
    have hmul : (q : ℚ) * ((S2.card : ℚ) - (M_set.card : ℚ)) ≤
        ((q * (S2.card - M_set.card) : ℕ) : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hsub_q (by positivity)
    linarith [hF_bd, h1, hmul]
  have hM_q : (M_set.card : ℚ) ^ 2 ≤ 441 * (q : ℚ) := by exact_mod_cast hM_sq
  have hq_q : (100 : ℚ) ≤ q := by exact_mod_cast hq100
  -- From q * S2 ≤ q * M + 4q + 2 + 2 * S2, so (q - 2) * S2 ≤ q * M + 4q + 2
  -- Squaring: (q - 2)^2 * S2^2 ≤ (q * M + 4q + 2)^2 ≤ ... ≤ 484 * q * (q - 2)^2
  have hS2_lin : ((q : ℚ) - 2) * (S2.card : ℚ) ≤ (q : ℚ) * (M_set.card : ℚ) + 4 * (q : ℚ) + 2 := by
    nlinarith
  have hS2_sq_q : ((S2.card : ℚ) ^ 2) ≤ 484 * (q : ℚ) := by
    by_contra hlt
    push Not at hlt
    -- Actually simpler: M_set.card^2 ≤ 441 * q implies q * M_set.card ≤ 21 * q * √q
    -- Wait: we don't have √q, just square hS2_lin!
    have h_nonneg : (0 : ℚ) ≤ (q : ℚ) * (M_set.card : ℚ) + 4 * (q : ℚ) + 2 := by positivity
    have hq2_nn : (0 : ℚ) ≤ (q : ℚ) - 2 := by linarith
    have h_lhs_nn : (0 : ℚ) ≤ ((q : ℚ) - 2) * (S2.card : ℚ) := by positivity
    have hsq1 : ((q : ℚ) - 2) ^ 2 * (S2.card : ℚ) ^ 2 ≤
        ((q : ℚ) * (M_set.card : ℚ) + 4 * (q : ℚ) + 2) ^ 2 := by
      have h_sq := mul_self_le_mul_self h_lhs_nn hS2_lin
      linarith
    have hsq2 : 484 * (q : ℚ) * ((q : ℚ) - 2) ^ 2 <
        ((q : ℚ) - 2) ^ 2 * (S2.card : ℚ) ^ 2 := by
      have hpos : 0 < ((q : ℚ) - 2) ^ 2 := sq_pos_of_pos (by linarith)
      have hlt' := mul_lt_mul_of_pos_left hlt hpos
      linarith
    -- Also (q * M + 4q + 2)^2 = q^2 * M^2 + 2*q*M*(4q+2) + (4q+2)^2
    -- ≤ 441 * q^3 + 2 * (4q+2) * q * M + (4q+2)^2
    -- Wait: 2 * (4q+2) * q * M ≤ (4q+2) * (q^2 + M^2)? Better:
    -- 2 * q * M * (4q + 2) ≤ 42 * q^{3/2} * (4q+2), or by AM-GM:
    -- 2 * (4q+2) * (q * M) ≤ (1/10) * q^2 * M^2 + 10 * (4q+2)^2?
    -- Check: 441 * 1.1 = 485.1 > 484! Too close! Use 1/1000? Wait: 441 * 1.01 = 445.41 < 484!
    -- Even better: 484 - 441 = 43.
    -- 2 * (4q+2) * (q * M) ≤ (1/22) * (q^2 * M^2 / q) ... wait:
    -- Let's use AM-GM: 2 * a * b ≤ ε * a^2 + b^2 / ε with a = q * M, b = 4q + 2, ε = 1/25!
    -- Then (1 + 1/25) * q^2 * M^2 + 26 * (4q + 2)^2 ≤ (26/25) * 441 * q^3 + 26 * (4q + 2)^2
    -- Compare with 484 * q * (q - 2)^2 = 484 * q^3 - 1936 * q^2 + 1936 * q:
    -- (484 - 26*441/25) = 484 - 458.64 = 25.36!
    --Wait: 25.36 * q^3 vs 1936 * q^2 + 26 * 16 * q^2 = 2352 * q^2: for q = 100, 2536 > 2352!
    have h_amgm : 2 * ((q : ℚ) * (M_set.card : ℚ)) * (4 * (q : ℚ) + 2) ≤
        (1 / 25 : ℚ) * ((q : ℚ) * (M_set.card : ℚ)) ^ 2 + 25 * (4 * (q : ℚ) + 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 5 : ℚ) * ((q : ℚ) * (M_set.card : ℚ)) - 5 * (4 * (q : ℚ) + 2))]
    have h_rhs : ((q : ℚ) * (M_set.card : ℚ) + 4 * (q : ℚ) + 2) ^ 2 ≤
        (26 / 25 : ℚ) * (441 * (q : ℚ) ^ 3) + 26 * (4 * (q : ℚ) + 2) ^ 2 := by
      have : ((q : ℚ) * (M_set.card : ℚ)) ^ 2 ≤ 441 * (q : ℚ) ^ 3 := by nlinarith
      linarith
    have h_cmp : (26 / 25 : ℚ) * (441 * (q : ℚ) ^ 3) + 26 * (4 * (q : ℚ) + 2) ^ 2 <
        484 * (q : ℚ) * ((q : ℚ) - 2) ^ 2 := hmy_45_arith q hq_q
    linarith only [hsq1, hsq2, h_rhs, h_cmp]
  exact_mod_cast hS2_sq_q

/-- Reduction of HMY Theorem 3.1 to Theorem 3.2 (HMY Section 4). -/
lemma hmy_reduce_to_thm32 (hthm32 : HmyThm32Stmt) : HmyStabilityStmt := by
  intro c hc0 hc1
  let ε : ℚ := (c + 1) / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by dsimp only [ε]; linarith
  obtain ⟨Q32, hQ32⟩ := hthm32 ε hε0 hε1
  -- Choose Q0 large enough so all Claims 4.1-4.5 and edge-deletion bound hold
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℕ, Q32 ≤ Q0 ∧ 100 ≤ (1 - c) * (Q0 : ℚ) ∧
      (∀ q : ℕ, Q0 ≤ q → 484 * (q : ℚ) ≤ ((1 - c) * (q : ℚ) / 4) ^ 2) ∧
      (∀ q : ℕ, Q0 ≤ q → ε * (q : ℚ) / 2 < (q : ℚ) - 1) := by
    -- Pick K : ℕ with 100 ≤ (1 - c) * K and 7744 ≤ (1 - c)^2 * K and 2 / (1 - ε) + 1 ≤ K
    obtain ⟨K, hK⟩ := exists_nat_gt (max (max (100 / (1 - c)) (7744 / ((1 - c) ^ 2)))
      (2 / (1 - ε) + 1))
    refine ⟨max Q32 K, le_max_left _ _, ?_, ?_, ?_⟩
    · have hK1 : 100 / (1 - c) < (K : ℚ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK
      have h1 : 100 < (1 - c) * (K : ℚ) := by
        linarith [(div_lt_iff₀ (by linarith)).mp hK1]
      have h2 : (K : ℚ) ≤ (max Q32 K : ℕ) := by exact_mod_cast le_max_right Q32 K
      nlinarith
    · intro q hq
      have hK2 : 7744 / (1 - c) ^ 2 < (K : ℚ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK
      have h1 : 7744 < (1 - c) ^ 2 * (K : ℚ) := by
        linarith [(div_lt_iff₀ (sq_pos_of_pos (by linarith))).mp hK2]
      have h2 : (K : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_trans (le_max_right Q32 K) hq
      have h3 : 7744 * (q : ℚ) ≤ (1 - c) ^ 2 * (q : ℚ) ^ 2 := by
        have hq0 : (0 : ℚ) ≤ q := by positivity
        have h1' : 7744 * (q : ℚ) ≤ (1 - c) ^ 2 * (K : ℚ) * (q : ℚ) := by
          have := mul_le_mul_of_nonneg_right h1.le hq0
          linarith
        have h2' : (1 - c) ^ 2 * (K : ℚ) * (q : ℚ) ≤ (1 - c) ^ 2 * (q : ℚ) ^ 2 := by
          have hnn : (0 : ℚ) ≤ (1 - c) ^ 2 * (q : ℚ) := by positivity
          have := mul_le_mul_of_nonneg_left h2 hnn
          linarith
        linarith
      linarith
    · intro q hq
      have hK3 : 2 / (1 - ε) + 1 < (K : ℚ) := lt_of_le_of_lt (le_max_right _ _) hK
      have h2 : (K : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_trans (le_max_right Q32 K) hq
      have : 2 / (1 - ε) < (q : ℚ) - 1 := by linarith
      have : 2 < (1 - ε) * ((q : ℚ) - 1) := by linarith [(div_lt_iff₀ (by linarith)).mp this]
      linarith
  refine ⟨Q0, fun q hq hq_even G _ hfree he => ?_⟩
  have hV : Fintype.card (Fin (q ^ 2 + q + 1)) = q ^ 2 + q + 1 := Fintype.card_fin _
  have hq_big : 100 ≤ (1 - c) * (q : ℚ) := by
    have : (Q0 : ℚ) ≤ q := by exact_mod_cast hq
    nlinarith [hQ0.2.1]
  have hmax2 := hmy_claim_4_1 hq_even hV hc0 hc1 (by linarith) G hfree he
  have hS2_sq := hmy_claim_4_5 hq_even hV hc0 hc1 hq_big G hfree hmax2 he
  let S2 := Finset.univ.filter fun v : Fin (q ^ 2 + q + 1) => G.degree v = q + 2
  have hS2_le_eps : (S2.card : ℚ) ≤ (ε - c) * (q : ℚ) / 2 := by
    have h1 : ((S2.card : ℚ) ^ 2) ≤ 484 * (q : ℚ) := by exact_mod_cast hS2_sq
    have h2 : 484 * (q : ℚ) ≤ ((1 - c) * (q : ℚ) / 4) ^ 2 := hQ0.2.2.1 q hq
    have h3 : (ε - c) * (q : ℚ) / 2 = (1 - c) * (q : ℚ) / 4 := by unfold ε; ring
    rw [h3]
    have h_nonneg : (0 : ℚ) ≤ (1 - c) * (q : ℚ) / 4 := by linarith
    nlinarith [sq_nonneg ((S2.card : ℚ) - (1 - c) * (q : ℚ) / 4)]
  -- Delete one edge incident to each v ∈ S2 to obtain G' ≤ G with Δ(G') ≤ q + 1
  have h_ex_edge : ∀ v ∈ S2, ∃ u : Fin (q ^ 2 + q + 1), G.Adj v u := fun v hv => by
    have hdeg : G.degree v = q + 2 := (mem_filter.mp hv).2
    have hpos : 0 < (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree, hdeg]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (mem_neighborFinset _ _ _).mp hu⟩
  choose f_nb hf_nb using h_ex_edge
  let delEdges : Finset (Sym2 (Fin (q ^ 2 + q + 1))) :=
    S2.attach.image fun v => s(v.1, f_nb v.1 v.2)
  have hdel_card : delEdges.card ≤ S2.card := by
    calc delEdges.card ≤ S2.attach.card := Finset.card_image_le
      _ = S2.card := Finset.card_attach
  let G' : SimpleGraph (Fin (q ^ 2 + q + 1)) := G.deleteEdges delEdges
  have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hG'_free : C4Free G' := fun u v huv => by
    have hsub : G'.neighborFinset u ∩ G'.neighborFinset v ⊆
        G.neighborFinset u ∩ G.neighborFinset v := by
      intro w hw
      simp only [mem_inter, mem_neighborFinset] at hw ⊢
      exact ⟨hG'_le hw.1, hG'_le hw.2⟩
    exact le_trans (Finset.card_le_card hsub) (hfree u v huv)
  have hG'_max : ∀ v, G'.degree v ≤ q + 1 := by
    intro v
    by_cases hv : v ∈ S2
    · have he_mem : s(v, f_nb v hv) ∈ delEdges :=
        mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
      have hadj : G.Adj v (f_nb v hv) := hf_nb v hv
      have hnot : ¬ G'.Adj v (f_nb v hv) := by
        simp [G', SimpleGraph.deleteEdges_adj, he_mem]
      have hsub : G'.neighborFinset v ⊆ (G.neighborFinset v).erase (f_nb v hv) := by
        intro w hw
        rw [mem_neighborFinset] at hw
        refine mem_erase.mpr ⟨fun heq => hnot (heq ▸ hw), (mem_neighborFinset _ _ _).mpr (hG'_le
          hw)⟩
      calc G'.degree v = (G'.neighborFinset v).card := (card_neighborFinset_eq_degree G' v).symm
        _ ≤ ((G.neighborFinset v).erase (f_nb v hv)).card := Finset.card_le_card hsub
        _ = G.degree v - 1 := by
            rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj),
              card_neighborFinset_eq_degree]
        _ = q + 1 := by have := (mem_filter.mp hv).2; omega
    · have hsub : G'.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
        (mem_neighborFinset _ _ _).mpr (hG'_le ((mem_neighborFinset _ _ _).mp hw))
      have hle : G'.degree v ≤ G.degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have hne : G.degree v ≠ q + 2 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
      have := hmax2 v
      omega
  have hG'_edges : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G'.edgeFinset.card : ℚ) := by
    have hcard_eq : G'.edgeFinset = G.edgeFinset \ delEdges := by
      ext e
      rcases e with ⟨a, b⟩
      simp [G', SimpleGraph.mem_edgeFinset]
    have hge : G.edgeFinset.card - delEdges.card ≤ G'.edgeFinset.card := by
      rw [hcard_eq]
      have h1 := Finset.card_sdiff_add_card_inter G.edgeFinset delEdges
      have h2 : (G.edgeFinset ∩ delEdges).card ≤ delEdges.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hge_q : (G.edgeFinset.card : ℚ) - (delEdges.card : ℚ) ≤ (G'.edgeFinset.card : ℚ) := by
      have : ((G.edgeFinset.card - delEdges.card : ℕ) : ℚ) ≤ (G'.edgeFinset.card : ℚ) := by
        exact_mod_cast hge
      by_cases hle : delEdges.card ≤ G.edgeFinset.card
      · rw [Nat.cast_sub hle] at this; exact this
      · push Not at hle
        have hle_q : (G.edgeFinset.card : ℚ) ≤ (delEdges.card : ℚ) := by
          exact_mod_cast (by omega : G.edgeFinset.card ≤ delEdges.card)
        linarith [show (0 : ℚ) ≤ (G'.edgeFinset.card : ℚ) by positivity]
    have hdel_q : (delEdges.card : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hdel_card
    linarith
  obtain ⟨P, hP⟩ := hQ32 q (le_trans hQ0.1 hq) hq_even G' hG'_free hG'_max hG'_edges
  refine ⟨P, ?_⟩
  by_contra hnot_le
  have h_ex : ∃ u v, G.Adj u v ∧ ¬ P.graph.Adj u v := by
    by_contra hno
    push Not at hno
    exact hnot_le (fun {u v} huv => hno u v huv)
  obtain ⟨u, v, huvG, huvP⟩ := h_ex
  have huv_ne : u ≠ v := G.ne_of_adj huvG
  let H := addEdge G' u v
  have hH_le_G : H ≤ G := by
    intro a b hab
    rcases (addEdge_adj G' u v a b).mp hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG'_le h
    · exact huvG
    · exact huvG.symm
  have hH_free : C4Free H := fun a b hab => by
    have hsub : H.neighborFinset a ∩ H.neighborFinset b ⊆
        G.neighborFinset a ∩ G.neighborFinset b := fun w hw =>
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
        (mem_inter.mp hw).1 |> hH_le_G),
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          hw).2 |> hH_le_G)⟩
    exact le_trans (Finset.card_le_card hsub) (hfree a b hab)
  have hH_le_P : H ≤ addEdge P.graph u v := fun a b hab => by
    rcases (addEdge_adj G' u v a b).mp hab with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact (addEdge_adj P.graph u v a b).mpr (Or.inl (hP h))
    · exact (addEdge_adj P.graph a b a b).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · exact (addEdge_adj P.graph b a a b).mpr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩)
  have hmiss := P.lemma_2_8_missing_edges huv_ne huvP H hH_free hH_le_P
    ((addEdge_adj G' u v u v).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩))
  have hG'_sub_P : G'.edgeFinset ⊆ P.graph.edgeFinset := fun e he => by
    rcases e with ⟨a, b⟩
    exact mem_edgeFinset.mpr (hP (mem_edgeFinset.mp he))
  have hG'_sub_H : G'.edgeFinset ⊆ H.edgeFinset := fun e he => by
    rcases e with ⟨a, b⟩
    exact mem_edgeFinset.mpr ((addEdge_adj G' u v a b).mpr (Or.inl (mem_edgeFinset.mp he)))
  have hdiff_le : (P.graph.edgeFinset \ H.edgeFinset).card ≤
      P.graph.edgeFinset.card - G'.edgeFinset.card := by
    have h1 : P.graph.edgeFinset \ H.edgeFinset ⊆ P.graph.edgeFinset \ G'.edgeFinset :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hG'_sub_H
    calc (P.graph.edgeFinset \ H.edgeFinset).card
        ≤ (P.graph.edgeFinset \ G'.edgeFinset).card := Finset.card_le_card h1
      _ = P.graph.edgeFinset.card - G'.edgeFinset.card := Finset.card_sdiff_of_subset hG'_sub_P
  have hP_le := P.card_edges_le hq_even
  have h_final : (q : ℚ) - 1 ≤ ε * (q : ℚ) / 2 := by
    have h1 : ((q - 1 : ℕ) : ℚ) ≤ ((P.graph.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℚ) := by
      exact_mod_cast le_trans hmiss hdiff_le
    have hq1 : 1 ≤ q := by
      have : (100 : ℚ) ≤ q := by nlinarith [hc0, hq_big]
      exact_mod_cast (by linarith : (1 : ℚ) ≤ q)
    have hGP : G'.edgeFinset.card ≤ P.graph.edgeFinset.card := Finset.card_le_card hG'_sub_P
    rw [Nat.cast_sub hq1, Nat.cast_sub hGP] at h1
    push_cast at h1
    have hP_q : (P.graph.edgeFinset.card : ℚ) ≤ (EqNum q : ℚ) := by exact_mod_cast hP_le
    linarith
  linarith [hQ0.2.2.2 q hq]

end HmySection4

section HmySection5_1

/-- Low-degree vertices `S = {v : d(v) ≤ q}`. -/
def hmyS {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.degree v ≤ q

/-- Degree-`(q+1)` vertices `S_{q+1}`. -/
def hmySq1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.degree v = q + 1

/-- Degree-`q` vertices `S_q`. -/
def hmySq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.degree v = q

/-- Bad vertices `B = {x : |N(x) ∩ S| ≥ δ q}`. -/
def hmyB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V :=
  Finset.univ.filter fun x => δ * (q : ℚ) ≤ ((G.neighborFinset x ∩ hmyS G q).card : ℚ)

/-- Good degree-`(q+1)` vertices `A = S_{q+1} \ B`. -/
def hmyA {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V :=
  hmySq1 G q \ hmyB G q δ

/-- Hypergraph `R = {N(x) : x ∈ A}`. -/
def hmyR {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) :=
  (hmyA G q δ).image (fun v => G.neighborFinset v)

/-- Property-1 vertices `V₁`: `v ∈ S_{q+1}` with `|N(v) ∩ S_{q+1}| = q` and `|N(v) ∩ S_q| = 1`. -/
def hmyV1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  (hmySq1 G q).filter fun v =>
    (G.neighborFinset v ∩ hmySq1 G q).card = q ∧
    (G.neighborFinset v ∩ hmySq G q).card = 1

/-- `V₁* = V₁ \ N(B)`. -/
def hmyV1star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V :=
  (hmyV1 G q).filter fun v => Disjoint (G.neighborFinset v) (hmyB G q δ)

/-- `L = {insert u (N(u)) : u ∈ S_q ∧ ∃ v ∈ V₁*, G.Adj v u}`. -/
def hmyL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset (Finset V) :=
  ((hmySq G q).filter fun u => ∃ v ∈ hmyV1star G q δ, G.Adj v u).image
    (fun u => insert u (G.neighborFinset u))

/-- HMY Section 5.1 basic bounds (8), (9), (10). -/
lemma hmy_5_1_basic {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    ((∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1) ∧
    (q + 1 ≤ (hmyS G q).card) ∧
    (((hmyS G q).card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1) ∧
    ((q : ℚ) ^ 2 - ε * (q : ℚ) ≤ ((hmySq1 G q).card : ℚ)) ∧
    ((hmySq1 G q).card ≤ q ^ 2) ∧
    (∀ T ⊆ hmyS G q, (∑ v ∈ T, hmyDef G q v : ℚ) ≤ (T.card : ℚ) + ε * (q : ℚ)) ∧
    (∀ x : V, (1 - ε) * (q : ℚ) ≤ (G.degree x : ℚ)) ∧
    (∀ x y : V, x ≠ y → (2 - ε) * (q : ℚ) ≤ (G.degree x : ℚ) + (G.degree y : ℚ)) := by
  have hsum_f : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
    have hsum := hmy_prop_2_11_sum G (fun v => Nat.le_succ_of_le (hmax v))
    have h0 : (Finset.univ.filter fun v : V => G.degree v = q + 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have := hmax v
      have := (mem_filter.mp hv).2
      omega
    rw [h0, hV] at hsum
    have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - ε * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
      have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
        exact_mod_cast two_mul_EqNum hq_even
      linarith
    have hsum_q : (∑ v : V, (hmyDef G q v : ℚ)) =
        ((q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) - 2 * (G.edgeFinset.card : ℚ) := by
      push_cast at hsum
      exact_mod_cast (by simpa using hsum : (∑ v : V, (hmyDef G q v : ℤ)) =
        ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) - 2 * (G.edgeFinset.card : ℤ))
    linarith
  have hS_ge : q + 1 ≤ (hmyS G q).card := (hmy_lemma_2_12 hq_even hq1 hV G hfree hmax).2
  have hS_le_f : (hmyS G q).card ≤ ∑ v : V, hmyDef G q v := by
    calc (hmyS G q).card = ∑ _v ∈ hmyS G q, 1 := by simp
      _ ≤ ∑ v ∈ hmyS G q, hmyDef G q v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have := (mem_filter.mp hv).2
          unfold hmyDef; omega
      _ ≤ ∑ v : V, hmyDef G q v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hS_le_q : ((hmyS G q).card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 :=
    le_trans (by exact_mod_cast hS_le_f) hsum_f
  have hpart : (hmyS G q).card + (hmySq1 G q).card = q ^ 2 + q + 1 := by
    rw [← hV, ← Finset.card_univ]
    have hdisj : Disjoint (hmyS G q) (hmySq1 G q) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [hmyS, hmySq1, mem_filter] at hv1 hv2
      omega
    have hunion : hmyS G q ∪ hmySq1 G q = Finset.univ := by
      ext v
      simp only [hmyS, hmySq1, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hmax v; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hSq1_lo : (q : ℚ) ^ 2 - ε * (q : ℚ) ≤ ((hmySq1 G q).card : ℚ) := by
    have : ((hmyS G q).card : ℚ) + ((hmySq1 G q).card : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 1 := by
      exact_mod_cast hpart
    linarith
  have hSq1_hi : (hmySq1 G q).card ≤ q ^ 2 := by omega
  have hT_bd : ∀ T ⊆ hmyS G q, (∑ v ∈ T, hmyDef G q v : ℚ) ≤ (T.card : ℚ) + ε * (q : ℚ) := by
    intro T hT
    have h1 : (∑ v ∈ T, hmyDef G q v) + ((hmyS G q).card - T.card) ≤ ∑ v : V, hmyDef G q v := by
      have hdiff_le : (hmyS G q \ T).card ≤ ∑ v ∈ hmyS G q \ T, hmyDef G q v := by
        calc (hmyS G q \ T).card = ∑ _v ∈ hmyS G q \ T, 1 := by simp
          _ ≤ ∑ v ∈ hmyS G q \ T, hmyDef G q v := by
              refine Finset.sum_le_sum fun v hv => ?_
              have := (mem_filter.mp (mem_sdiff.mp hv).1).2
              unfold hmyDef; omega
      rw [Finset.card_sdiff_of_subset hT] at hdiff_le
      have hsum_eq : (∑ v ∈ T, hmyDef G q v) + ∑ v ∈ hmyS G q \ T, hmyDef G q v =
          ∑ v ∈ hmyS G q, hmyDef G q v := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hT]
      have hsub_all : ∑ v ∈ hmyS G q, hmyDef G q v ≤ ∑ v : V, hmyDef G q v :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have h1_q : (∑ v ∈ T, hmyDef G q v : ℚ) + ((hmyS G q).card : ℚ) - (T.card : ℚ) ≤
        (∑ v : V, hmyDef G q v : ℚ) := by
      have hle_card := Finset.card_le_card hT
      have : ((∑ v ∈ T, hmyDef G q v + ((hmyS G q).card - T.card) : ℕ) : ℚ) ≤
          ((∑ v : V, hmyDef G q v : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast [hle_card] at this
      linarith [this]
    have hS_ge_q : (q : ℚ) + 1 ≤ ((hmyS G q).card : ℚ) := by exact_mod_cast hS_ge
    linarith
  have hdeg_x : ∀ x : V, (1 - ε) * (q : ℚ) ≤ (G.degree x : ℚ) := by
    intro x
    by_cases hx : x ∈ hmyS G q
    · have h1 := hT_bd {x} (Finset.singleton_subset_iff.mpr hx)
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h1
      have hfx : (hmyDef G q x : ℚ) = (q : ℚ) + 1 - (G.degree x : ℚ) := by
        unfold hmyDef
        have := hmax x
        rw [Nat.cast_sub this]; push_cast; ring
      linarith
    · simp only [hmyS, mem_filter, mem_univ, true_and, not_le] at hx
      have : (q : ℚ) + 1 ≤ (G.degree x : ℚ) := by exact_mod_cast hx
      linarith [mul_le_of_le_one_left (by positivity : (0 : ℚ) ≤ q) (by linarith : 1 - ε ≤ 1)]
  have hdeg_xy : ∀ x y : V, x ≠ y → (2 - ε) * (q : ℚ) ≤ (G.degree x : ℚ) + (G.degree y : ℚ) := by
    intro x y hxy
    let T := ({x, y} : Finset V) ∩ hmyS G q
    have h1 := hT_bd T Finset.inter_subset_right
    have hfx : (hmyDef G q x : ℚ) = (q : ℚ) + 1 - (G.degree x : ℚ) := by
      unfold hmyDef; rw [Nat.cast_sub (hmax x)]; push_cast; ring
    have hfy : (hmyDef G q y : ℚ) = (q : ℚ) + 1 - (G.degree y : ℚ) := by
      unfold hmyDef; rw [Nat.cast_sub (hmax y)]; push_cast; ring
    have hf0 : ∀ z : V, z ∉ hmyS G q → hmyDef G q z = 0 := fun z hz => by
      simp only [hmyS, mem_filter, mem_univ, true_and, not_le] at hz
      unfold hmyDef; omega
    have hsum_T : ∑ z ∈ T, hmyDef G q z = hmyDef G q x + hmyDef G q y := by
      have hpart := Finset.sum_filter_add_sum_filter_not ({x, y} : Finset V)
        (fun z => z ∈ hmyS G q) (fun z => hmyDef G q z)
      have hfilt : ({x, y} : Finset V).filter (fun z => z ∈ hmyS G q) = T := by
        ext z; simp [T]
      have h0 : ∑ z ∈ ({x, y} : Finset V).filter (fun z => z ∉ hmyS G q), hmyDef G q z = 0 :=
        Finset.sum_eq_zero fun z hz => hf0 z (mem_filter.mp hz).2
      rw [hfilt, h0, add_zero, Finset.sum_pair hxy] at hpart
      exact hpart
    have hT_card : (T.card : ℚ) ≤ 2 := by
      have : T.card ≤ ({x, y} : Finset V).card := Finset.card_le_card Finset.inter_subset_left
      have : T.card ≤ 2 := le_trans this (Finset.card_pair hxy).le
      exact_mod_cast this
    have hsum_q : (∑ z ∈ T, (hmyDef G q z : ℚ)) = (hmyDef G q x : ℚ) + (hmyDef G q y : ℚ) := by
      exact_mod_cast hsum_T
    linarith
  exact ⟨hsum_f, hS_ge, hS_le_q, hSq1_lo, hSq1_hi, hT_bd, hdeg_x, hdeg_xy⟩

/-- Bonferroni union lower bound when pairwise intersections have size `≤ 1`. -/
lemma card_biUnion_ge_of_inter_le_one {V : Type*} [DecidableEq V]
    (T : Finset V) (f : V → Finset V)
    (hinter : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x ∩ f y).card ≤ 1) :
    ∑ x ∈ T, (f x).card ≤ (T.biUnion f).card + T.card.choose 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' ha ih =>
    have hinter' : ∀ x ∈ T', ∀ y ∈ T', x ≠ y → (f x ∩ f y).card ≤ 1 := fun x hx y hy hxy =>
      hinter x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    have ih' := ih hinter'
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha,
      Nat.choose_succ_succ]
    have h_ua := Finset.card_union_add_card_inter (f a) (T'.biUnion f)
    have h_inter_le : (f a ∩ T'.biUnion f).card ≤ T'.card := by
      have heq : f a ∩ T'.biUnion f = T'.biUnion fun y => f a ∩ f y := by
        ext z; simp only [mem_inter, mem_biUnion]; tauto
      rw [heq]
      calc (T'.biUnion fun y => f a ∩ f y).card
          ≤ ∑ y ∈ T', (f a ∩ f y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ T', 1 := Finset.sum_le_sum fun y hy =>
            hinter a (mem_insert_self a T') y (mem_insert_of_mem hy) (fun heq => ha (heq ▸ hy))
        _ = T'.card := by simp
    have hch : T'.card.choose 1 = T'.card := Nat.choose_one_right _
    have hch2 : T'.card.choose (Nat.succ 1) = T'.card.choose 2 := rfl
    rw [hch, hch2]
    omega

/-- HMY Claim 5.1: `|B| ≤ 2 / δ` and `|A| ≥ q² - ε q - 2 / δ`. -/
lemma hmy_claim_5_1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    ((hmyB G q δ).card : ℚ) ≤ 2 / δ ∧
    (q : ℚ) ^ 2 - ε * (q : ℚ) - 2 / δ ≤ ((hmyA G q δ).card : ℚ) := by
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hS_le := hbas.2.2.1
  have hSq1_lo := hbas.2.2.2.1
  have hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ := by
    by_contra hgt
    push Not at hgt
    let t := Nat.ceil (2 / δ)
    have ht_ge : 2 / δ ≤ (t : ℚ) := Nat.le_ceil _
    have ht_lt : (t : ℚ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht_le_B : t ≤ (hmyB G q δ).card := by
      exact_mod_cast (Nat.ceil_le.mpr (le_of_lt hgt) : t ≤ (hmyB G q δ).card)
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq ht_le_B
    have hinter : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        ((G.neighborFinset x ∩ hmyS G q) ∩ (G.neighborFinset y ∩ hmyS G q)).card ≤ 1 := by
      intro x _ y _ hxy
      have hsub : (G.neighborFinset x ∩ hmyS G q) ∩ (G.neighborFinset y ∩ hmyS G q) ⊆
          G.neighborFinset x ∩ G.neighborFinset y := by
        intro z hz
        simp only [mem_inter] at hz ⊢
        exact ⟨hz.1.1, hz.2.1⟩
      exact le_trans (Finset.card_le_card hsub) (hfree x y hxy)
    have hbonf := card_biUnion_ge_of_inter_le_one T (fun x => G.neighborFinset x ∩ hmyS G q) hinter
    have hbi_sub : T.biUnion (fun x => G.neighborFinset x ∩ hmyS G q) ⊆ hmyS G q := by
      intro z hz
      rcases mem_biUnion.mp hz with ⟨x, _, hzx⟩
      exact (mem_inter.mp hzx).2
    have hbi_le : (T.biUnion (fun x => G.neighborFinset x ∩ hmyS G q)).card ≤ (hmyS G q).card :=
      Finset.card_le_card hbi_sub
    have hsum_lo : (t : ℚ) * δ * (q : ℚ) ≤
        ((∑ x ∈ T, (G.neighborFinset x ∩ hmyS G q).card : ℕ) : ℚ) := by
      calc (t : ℚ) * δ * (q : ℚ)
          = ∑ _x ∈ T, δ * (q : ℚ) := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ T, ((G.neighborFinset x ∩ hmyS G q).card : ℚ) :=
            Finset.sum_le_sum fun x hx => (mem_filter.mp (hTB hx)).2
        _ = ((∑ x ∈ T, (G.neighborFinset x ∩ hmyS G q).card : ℕ) : ℚ) := by push_cast; rfl
    have h2q_le : 2 * (q : ℚ) ≤ (t : ℚ) * δ * (q : ℚ) := by
      have h1 : 2 ≤ (t : ℚ) * δ := by
        have := mul_le_mul_of_nonneg_right ht_ge (le_of_lt hδ0)
        rwa [div_mul_cancel₀ _ (ne_of_gt hδ0)] at this
      have hq_nonneg : (0 : ℚ) ≤ q := by positivity
      nlinarith
    have hch_le : (T.card.choose 2 : ℚ) ≤ (2 / δ + 1) ^ 2 := by
      have h1 : T.card.choose 2 ≤ t ^ 2 := by
        rw [hTcard, Nat.choose_two_right]
        exact le_trans (Nat.div_le_self _ 2) (Nat.pow_two t ▸ Nat.mul_le_mul_left t (Nat.sub_le t
            1))
      have h2 : (t : ℚ) ^ 2 ≤ (2 / δ + 1) ^ 2 := by
        have ht0 : (0 : ℚ) ≤ t := by positivity
        nlinarith
      exact_mod_cast le_trans (by exact_mod_cast h1 : (T.card.choose 2 : ℚ) ≤ (t : ℚ) ^ 2) h2
    have hbonf_q : ((∑ x ∈ T, (G.neighborFinset x ∩ hmyS G q).card : ℕ) : ℚ) ≤
        ((hmyS G q).card : ℚ) + (T.card.choose 2 : ℚ) := by
      exact_mod_cast le_trans hbonf (Nat.add_le_add_right hbi_le _)
    linarith
  have hA_ge : (q : ℚ) ^ 2 - ε * (q : ℚ) - 2 / δ ≤ ((hmyA G q δ).card : ℚ) := by
    have h1 : (hmySq1 G q).card ≤ (hmyA G q δ).card + (hmyB G q δ).card := by
      have hsub : hmySq1 G q ⊆ hmyA G q δ ∪ hmyB G q δ := by
        intro x hx
        by_cases hxB : x ∈ hmyB G q δ
        · exact mem_union_right _ hxB
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxB⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1_q : ((hmySq1 G q).card : ℚ) ≤ ((hmyA G q δ).card : ℚ) + ((hmyB G q δ).card : ℚ) := by
      exact_mod_cast h1
    linarith
  exact ⟨hB_le, hA_ge⟩

/-- HMY Claim 5.2: `|V₁| ≥ (1 - ε) q² - (1 + 2ε) q`. -/
lemma hmy_claim_5_2 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    (1 - ε) * (q : ℚ) ^ 2 - (1 + 2 * ε) * (q : ℚ) ≤ ((hmyV1 G q).card : ℚ) := by
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hsum_f := hbas.1
  have hSq1_lo := hbas.2.2.2.1
  have h212 := (hmy_lemma_2_12 hq_even hq1 hV G hfree hmax).1
  have hf_ge1 : ∀ v ∈ hmySq1 G q, 1 ≤ ∑ u ∈ G.neighborFinset v, hmyDef G q u := by
    intro v hv
    obtain ⟨u, hu, huS⟩ := h212 v (mem_filter.mp hv).2
    have hfu : 1 ≤ hmyDef G q u := by unfold hmyDef; omega
    exact le_trans hfu (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
  have hf_ge2 : ∀ v ∈ hmySq1 G q \ hmyV1 G q, 2 ≤ ∑ u ∈ G.neighborFinset v, hmyDef G q u := by
    intro v hv
    have hv1 : v ∈ hmySq1 G q := (mem_sdiff.mp hv).1
    have hvn : v ∉ hmyV1 G q := (mem_sdiff.mp hv).2
    have hvdeg : G.degree v = q + 1 := (mem_filter.mp hv1).2
    by_contra hlt
    push Not at hlt
    have h1 := hf_ge1 v hv1
    have heq1 : ∑ u ∈ G.neighborFinset v, hmyDef G q u = 1 := by omega
    have h_only : ∃ u0 ∈ G.neighborFinset v, hmyDef G q u0 = 1 ∧
        ∀ u ∈ G.neighborFinset v, u ≠ u0 → hmyDef G q u = 0 := by
      have hne0 : ∃ u0 ∈ G.neighborFinset v, 0 < hmyDef G q u0 := by
        by_contra hno
        push Not at hno
        have h0 : ∑ u ∈ G.neighborFinset v, hmyDef G q u = 0 :=
          Finset.sum_eq_zero fun u hu => by have := hno u hu; omega
        omega
      obtain ⟨u0, hu0, hpos⟩ := hne0
      refine ⟨u0, hu0, ?_, ?_⟩
      · have hle : hmyDef G q u0 ≤ 1 := by
          rw [← heq1]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu0
        omega
      · intro u hu hne
        have hsum_pair : hmyDef G q u + hmyDef G q u0 ≤ ∑ w ∈ G.neighborFinset v, hmyDef G q w := by
          rw [← Finset.add_sum_erase _ _ hu0, add_comm (hmyDef G q u) (hmyDef G q u0)]
          have hu_er : u ∈ (G.neighborFinset v).erase u0 := mem_erase.mpr ⟨hne, hu⟩
          exact Nat.add_le_add_left
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_er) _
        omega
    obtain ⟨u0, hu0, hfu0, hfu_other⟩ := h_only
    have hSq_eq : G.neighborFinset v ∩ hmySq G q = {u0} := by
      ext u; simp only [mem_inter, hmySq, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hu, hdu⟩
        by_contra hne
        have := hfu_other u hu hne
        unfold hmyDef at this; omega
      · rintro rfl
        unfold hmyDef at hfu0
        have := hmax u
        exact ⟨hu0, by omega⟩
    have hSq1_eq : G.neighborFinset v ∩ hmySq1 G q = (G.neighborFinset v).erase u0 := by
      ext u; simp only [mem_inter, hmySq1, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hu, hdu⟩
        refine ⟨fun heq => by subst heq; unfold hmyDef at hfu0; omega, hu⟩
      · rintro ⟨hne, hu⟩
        have h1 := hfu_other u hu hne
        have h2 := hmax u
        unfold hmyDef at h1
        exact ⟨hu, by omega⟩
    have hc1 : (G.neighborFinset v ∩ hmySq G q).card = 1 := by rw [hSq_eq, Finset.card_singleton]
    have hc2 : (G.neighborFinset v ∩ hmySq1 G q).card = q := by
      rw [hSq1_eq, Finset.card_erase_of_mem hu0, card_neighborFinset_eq_degree, hvdeg]; omega
    exact hvn (mem_filter.mpr ⟨hv1, hc2, hc1⟩)
  have hV1_sub : hmyV1 G q ⊆ hmySq1 G q := Finset.filter_subset _ _
  have hsum_lo : 2 * (hmySq1 G q).card - (hmyV1 G q).card ≤
      ∑ v ∈ hmySq1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u := by
    have hV1_card_le : (hmyV1 G q).card ≤ (hmySq1 G q).card := Finset.card_le_card hV1_sub
    have hpart : (hmyV1 G q).card + (hmySq1 G q \ hmyV1 G q).card = (hmySq1 G q).card := by
      rw [Finset.card_sdiff_of_subset hV1_sub]; omega
    calc 2 * (hmySq1 G q).card - (hmyV1 G q).card
        = (hmyV1 G q).card * 1 + (hmySq1 G q \ hmyV1 G q).card * 2 := by omega
      _ ≤ (∑ v ∈ hmyV1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u) +
          (∑ v ∈ hmySq1 G q \ hmyV1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u) := by
          refine Nat.add_le_add ?_ ?_
          · calc (hmyV1 G q).card * 1 = ∑ _v ∈ hmyV1 G q, 1 := by simp
              _ ≤ ∑ v ∈ hmyV1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u :=
                  Finset.sum_le_sum fun v hv => hf_ge1 v (hV1_sub hv)
          · calc (hmySq1 G q \ hmyV1 G q).card * 2 = ∑ _v ∈ hmySq1 G q \ hmyV1 G q, 2 := by simp
              _ ≤ ∑ v ∈ hmySq1 G q \ hmyV1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u :=
                  Finset.sum_le_sum fun v hv => hf_ge2 v hv
      _ = ∑ v ∈ hmySq1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u := by
          rw [← Finset.sum_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hV1_sub]
  have hsum_hi : (∑ v ∈ hmySq1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u) ≤
      q * ∑ u : V, hmyDef G q u := by
    have hswap : (∑ v ∈ hmySq1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u) =
        ∑ u : V, (hmySq1 G q |>.filter fun v => G.Adj u v).card * hmyDef G q u := by
      have h1 : ∀ v ∈ hmySq1 G q, ∑ u ∈ G.neighborFinset v, hmyDef G q u =
          ∑ u : V, if G.Adj u v then hmyDef G q u else 0 := fun v _ => by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp [adj_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : G.degree u ≤ q
    · refine Nat.mul_le_mul_right _ ?_
      have hsub : (hmySq1 G q).filter (fun v => G.Adj u v) ⊆ G.neighborFinset u := fun v hv =>
        (mem_neighborFinset _ _ _).mpr (mem_filter.mp hv).2
      calc ((hmySq1 G q).filter fun v => G.Adj u v).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
        _ = G.degree u := card_neighborFinset_eq_degree G u
        _ ≤ q := hu
    · have hu0 : hmyDef G q u = 0 := by unfold hmyDef; omega
      rw [hu0, mul_zero, mul_zero]
  have h_nat : 2 * (hmySq1 G q).card - (hmyV1 G q).card ≤ q * ∑ u : V, hmyDef G q u :=
    le_trans hsum_lo hsum_hi
  have h_q : 2 * ((hmySq1 G q).card : ℚ) - ((hmyV1 G q).card : ℚ) ≤
      (q : ℚ) * (∑ u : V, hmyDef G q u : ℚ) := by
    have hV1_le : (hmyV1 G q).card ≤ 2 * (hmySq1 G q).card := by
      have := Finset.card_le_card hV1_sub; omega
    have h1 : ((2 * (hmySq1 G q).card - (hmyV1 G q).card : ℕ) : ℚ) ≤
        ((q * ∑ u : V, hmyDef G q u : ℕ) : ℚ) := by exact_mod_cast h_nat
    rw [Nat.cast_sub hV1_le] at h1
    push_cast at h1
    exact h1
  have hq_nonneg : (0 : ℚ) ≤ q := by positivity
  have hq_mul : (q : ℚ) * (∑ u : V, hmyDef G q u : ℚ) ≤
      (q : ℚ) * ((q : ℚ) + ε * (q : ℚ) + 1) :=
    mul_le_mul_of_nonneg_left hsum_f hq_nonneg
  linarith

/-- HMY Claim 5.3 (structure of `G[N(v)]` and `N_i` partition for `v ∈ V₁`). -/
lemma hmy_claim_5_3 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v : V} (hv : v ∈ hmyV1 G q) :
    (∃ w ∈ G.neighborFinset v,
      (∀ u ∈ G.neighborFinset v, u = w → Disjoint (G.neighborFinset u) (G.neighborFinset v)) ∧
      (∀ u ∈ G.neighborFinset v, u ≠ w → (G.neighborFinset u ∩ G.neighborFinset v).card = 1)) ∧
    ((G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v))) ∧
    ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) =
      Finset.univ \ insert v (G.neighborFinset v)) := by
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
  have hv_Sq1 : (G.neighborFinset v ∩ hmySq1 G q).card = q := (mem_filter.mp hv).2.1
  have hv_Sq : (G.neighborFinset v ∩ hmySq G q).card = 1 := (mem_filter.mp hv).2.2
  have hdeg_le1 : ∀ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
    intro u hu
    have huv : u ≠ v := ((mem_neighborFinset _ _ _).mp hu).ne'
    exact le_trans (Finset.card_le_card (Finset.Subset.refl _)) (hfree u v huv)
  have hdisj : (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [mem_sdiff, mem_neighborFinset] at hz1 hz2
    have hv1 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu2).symm⟩
    have hz12 : z ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz1.1, (mem_neighborFinset _ _ _).mpr hz2.1⟩
    have hvz : v ≠ z := fun heq => hz1.2 (heq ▸ mem_insert_self v _)
    have := Finset.one_lt_card.mpr ⟨v, hv1, z, hz12, hvz⟩
    have := hfree u1 u2 hne
    omega
  have hsum_deg : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) = q ^ 2 + q - 1 := by
    have hdisj_S : Disjoint (G.neighborFinset v ∩ hmySq1 G q) (G.neighborFinset v ∩ hmySq G q) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (mem_filter.mp (mem_inter.mp h1).2).2
      have := (mem_filter.mp (mem_inter.mp h2).2).2
      omega
    have hunion : (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) =
        G.neighborFinset v := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      · rw [Finset.card_union_of_disjoint hdisj_S, hv_Sq1, hv_Sq,
          card_neighborFinset_eq_degree, hv_deg]
    rw [← hunion, Finset.sum_union hdisj_S]
    have hs1 : ∑ u ∈ G.neighborFinset v ∩ hmySq1 G q, (G.degree u - 1) = q * q := by
      have hc : ∀ u ∈ G.neighborFinset v ∩ hmySq1 G q, G.degree u - 1 = q := fun u hu => by
        have := (mem_filter.mp (mem_inter.mp hu).2).2; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hv_Sq1, smul_eq_mul]
    have hs2 : ∑ u ∈ G.neighborFinset v ∩ hmySq G q, (G.degree u - 1) = q - 1 := by
      have hc : ∀ u ∈ G.neighborFinset v ∩ hmySq G q, G.degree u - 1 = q - 1 := fun u hu => by
        have := (mem_filter.mp (mem_inter.mp hu).2).2; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hv_Sq, smul_eq_mul, one_mul]
    rw [hs1, hs2]
    have : q * q = q ^ 2 := by ring
    omega
  have hNu_card : ∀ u ∈ G.neighborFinset v,
      (G.neighborFinset u \ insert v (G.neighborFinset v)).card =
        (G.degree u - 1) - (G.neighborFinset u ∩ G.neighborFinset v).card := fun u hu => by
    have hv_mem : v ∈ G.neighborFinset u :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu).symm
    have hsub : G.neighborFinset u ∩ insert v (G.neighborFinset v) =
        insert v (G.neighborFinset u ∩ G.neighborFinset v) := by
      ext z; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hz1, rfl | hz2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz1, hz2⟩
      · rintro (rfl | ⟨hz1, hz2⟩)
        · exact ⟨hv_mem, Or.inl rfl⟩
        · exact ⟨hz1, Or.inr hz2⟩
    have hv_nmem : v ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h =>
      G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp (mem_inter.mp h).2)
    have h_sdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset u)
      (insert v (G.neighborFinset v))
    rw [hsub, Finset.card_insert_of_notMem hv_nmem, card_neighborFinset_eq_degree] at h_sdiff
    omega
  have hbi_eq_sum : ((G.neighborFinset v).biUnion
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v))).card =
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u \ insert v (G.neighborFinset v)).card :=
    Finset.card_biUnion (fun x hx y hy hne => hdisj hx hy hne)
  -- Induced subgraph H on N(v) has max degree ≤ 1 and odd number of vertices q + 1,
  -- so sum of degs ≤ q
  let H : SimpleGraph (G.neighborFinset v) := G.induce (G.neighborFinset v : Set V)
  have hH_sum : ∑ u : G.neighborFinset v, H.degree u =
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have h1 : ∀ u : G.neighborFinset v, H.degree u =
        (G.neighborFinset u.1 ∩ G.neighborFinset v).card := fun ⟨u, hu⟩ => by
      rw [← card_neighborFinset_eq_degree]
      have himg : (H.neighborFinset ⟨u, hu⟩).image Subtype.val =
          G.neighborFinset u ∩ G.neighborFinset v := by
        ext z; simp only [mem_image, mem_neighborFinset, H, SimpleGraph.induce_adj, Subtype.exists,
          mem_inter]
        constructor
        · rintro ⟨w, hw, huw, rfl⟩; exact ⟨huw, hw⟩
        · rintro ⟨huz, hz⟩; exact ⟨z, hz, huz, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    simp_rw [h1]
    exact Finset.sum_coe_sort (G.neighborFinset v)
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v).card)
  have hH_deg_le : ∀ u : G.neighborFinset v, H.degree u ≤ 1 := fun ⟨u, hu⟩ => by
    have h1 : H.degree ⟨u, hu⟩ = (G.neighborFinset u ∩ G.neighborFinset v).card := by
      rw [← card_neighborFinset_eq_degree]
      have himg : (H.neighborFinset ⟨u, hu⟩).image Subtype.val =
          G.neighborFinset u ∩ G.neighborFinset v := by
        ext z; simp only [mem_image, mem_neighborFinset, H, SimpleGraph.induce_adj, Subtype.exists,
          mem_inter]
        constructor
        · rintro ⟨w, hw, huw, rfl⟩; exact ⟨huw, hw⟩
        · rintro ⟨huz, hz⟩; exact ⟨z, hz, huz, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    rw [h1]; exact hdeg_le1 u hu
  have hH_sum_le :
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card ≤ q := by
    have h2 : Even (∑ u : G.neighborFinset v, H.degree u) := by
      rw [H.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    have hle : ∑ u : G.neighborFinset v, H.degree u ≤ q + 1 := by
      calc ∑ u : G.neighborFinset v, H.degree u
          ≤ ∑ _u : G.neighborFinset v, 1 := Finset.sum_le_sum fun u _ => hH_deg_le u
        _ = (G.neighborFinset v).card := by simp
        _ = q + 1 := by rw [card_neighborFinset_eq_degree, hv_deg]
    rw [← hH_sum]
    obtain ⟨m, rfl⟩ := hq_even
    obtain ⟨k, hk⟩ := h2
    omega
  have hsub_rest : (G.neighborFinset v).biUnion
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) ⊆
      Finset.univ \ insert v (G.neighborFinset v) := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨u, _, hzu⟩
    exact mem_sdiff.mpr ⟨mem_univ z, (mem_sdiff.mp hzu).2⟩
  have hrest_card : (Finset.univ \ insert v (G.neighborFinset v)).card = q ^ 2 - 1 := by
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hvn, card_neighborFinset_eq_degree, hv_deg]
    have : 1 ≤ q ^ 2 := by nlinarith
    omega
  have hbi_le : ∑ u ∈ G.neighborFinset v,
      ((G.degree u - 1) - (G.neighborFinset u ∩ G.neighborFinset v).card) ≤ q ^ 2 - 1 := by
    rw [← Finset.sum_congr rfl hNu_card, ← hbi_eq_sum, ← hrest_card]
    exact Finset.card_le_card hsub_rest
  have hsum_split : ∑ u ∈ G.neighborFinset v,
      ((G.degree u - 1) - (G.neighborFinset u ∩ G.neighborFinset v).card) +
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card =
      ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hle1 : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := hdeg_le1 u hu
    have hq2 : 2 ≤ q := by obtain ⟨m, hm⟩ := hq_even; omega
    have hdu : q ≤ G.degree u := by
      have : u ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
        have hdisj_S : Disjoint (G.neighborFinset v ∩ hmySq1 G q)
            (G.neighborFinset v ∩ hmySq G q) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have := (mem_filter.mp (mem_inter.mp h1).2).2
          have := (mem_filter.mp (mem_inter.mp h2).2).2
          omega
        have hcard_u : ((G.neighborFinset v ∩ hmySq1 G q) ∪
            (G.neighborFinset v ∩ hmySq G q)).card = (G.neighborFinset v).card := by
          rw [Finset.card_union_of_disjoint hdisj_S, hv_Sq1, hv_Sq,
            card_neighborFinset_eq_degree, hv_deg]
        have heq_u := Finset.eq_of_subset_of_card_le
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          (le_of_eq hcard_u.symm)
        rw [heq_u]; exact hu
      rcases mem_union.mp this with h1 | h2
      · have := (mem_filter.mp (mem_inter.mp h1).2).2; omega
      · have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
    omega
  have hH_sum_eq :
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card = q := by
    have : 1 ≤ q ^ 2 := by nlinarith
    omega
  have hbi_eq : (G.neighborFinset v).biUnion
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) =
      Finset.univ \ insert v (G.neighborFinset v) := by
    refine Finset.eq_of_subset_of_card_le hsub_rest ?_
    rw [hbi_eq_sum, Finset.sum_congr rfl hNu_card, hrest_card]
    omega
  -- Now find the unique w ∈ N(v) with (N(w) ∩ N(v)).card = 0
  have hex_w : ∃ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card = 0 := by
    by_contra hno
    push Not at hno
    have hge1 : ∀ u ∈ G.neighborFinset v, 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card :=
      fun u hu => Nat.pos_of_ne_zero (hno u hu)
    have hsum_ge : q + 1 ≤ ∑ u ∈ G.neighborFinset v,
        (G.neighborFinset u ∩ G.neighborFinset v).card := by
      calc q + 1 = (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree, hv_deg]
        _ = ∑ _u ∈ G.neighborFinset v, 1 := by simp
        _ ≤ ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card :=
            Finset.sum_le_sum hge1
    omega
  rcases hex_w with ⟨w, hw_mem, hw0⟩
  refine ⟨⟨w, hw_mem, ?_, ?_⟩, hdisj, hbi_eq⟩
  · intro u _ rfl
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hw0)
  · intro u hu hne
    by_contra hne1
    have hle1 : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := hdeg_le1 u hu
    have hu0 : (G.neighborFinset u ∩ G.neighborFinset v).card = 0 := by omega
    have hsub_u : (G.neighborFinset v).erase w ⊆ G.neighborFinset v := Finset.erase_subset w _
    have hsum_erase : ∑ z ∈ (G.neighborFinset v).erase w,
        (G.neighborFinset z ∩ G.neighborFinset v).card = q := by
      have := Finset.add_sum_erase (G.neighborFinset v)
        (fun z => (G.neighborFinset z ∩ G.neighborFinset v).card) hw_mem
      omega
    have hsum_erase2 : ∑ z ∈ ((G.neighborFinset v).erase w).erase u,
        (G.neighborFinset z ∩ G.neighborFinset v).card = q := by
      have hu_er : u ∈ (G.neighborFinset v).erase w := mem_erase.mpr ⟨hne, hu⟩
      have := Finset.add_sum_erase ((G.neighborFinset v).erase w)
        (fun z => (G.neighborFinset z ∩ G.neighborFinset v).card) hu_er
      omega
    have hsum_le_q1 : ∑ z ∈ ((G.neighborFinset v).erase w).erase u,
        (G.neighborFinset z ∩ G.neighborFinset v).card ≤ q - 1 := by
      calc ∑ z ∈ ((G.neighborFinset v).erase w).erase u,
            (G.neighborFinset z ∩ G.neighborFinset v).card
          ≤ ∑ _z ∈ ((G.neighborFinset v).erase w).erase u, 1 :=
            Finset.sum_le_sum fun z hz =>
              hdeg_le1 z (mem_of_mem_erase (mem_of_mem_erase hz))
        _ = (((G.neighborFinset v).erase w).erase u).card := by simp
        _ = q - 1 := by
            have hu_er : u ∈ (G.neighborFinset v).erase w := mem_erase.mpr ⟨hne, hu⟩
            rw [card_erase_of_mem hu_er, card_erase_of_mem hw_mem,
              card_neighborFinset_eq_degree, hv_deg]
            omega
    omega

/-- HMY Claim 5.4 (corrected for `v_i ≠ w` where `w` is the isolated vertex of `G[N(v)]`):
if `u ∈ S_{q+1} \ N[v]` is adjacent to `v_i ∈ N(v) \ {w}`, then `|N(u) ∩ N(v_j)| = 1`
for all `v_j ∈ N(v)`. -/
lemma hmy_claim_5_4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v w : V} (hv : v ∈ hmyV1 G q) (hw_mem : w ∈ G.neighborFinset v)
    (hw_iso : Disjoint (G.neighborFinset w) (G.neighborFinset v))
    (hw_match : ∀ z ∈ G.neighborFinset v, z ≠ w →
      (G.neighborFinset z ∩ G.neighborFinset v).card = 1)
    {u vi : V} (hu : u ∈ hmySq1 G q) (hu_nmem : u ∉ insert v (G.neighborFinset v))
    (hvi_mem : vi ∈ G.neighborFinset v) (hvi_ne : vi ≠ w) (huvi : G.Adj u vi) :
    ∀ vj ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset vj).card = 1 := by
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
  have hu_deg : G.degree u = q + 1 := (mem_filter.mp hu).2
  have huv_ne : u ≠ v := fun h => hu_nmem (h.symm ▸ mem_insert_self v _)
  have hvi_pair : (G.neighborFinset vi ∩ G.neighborFinset v).card = 1 := hw_match vi hvi_mem hvi_ne
  obtain ⟨vi', hvi'_eq⟩ := Finset.card_eq_one.mp hvi_pair
  have hvi'_inter : vi' ∈ G.neighborFinset vi ∩ G.neighborFinset v := by rw [hvi'_eq]; simp
  have hvi'_mem : vi' ∈ G.neighborFinset v := (mem_inter.mp hvi'_inter).2
  have hvi_vi' : G.Adj vi vi' := (mem_neighborFinset _ _ _).mp (mem_inter.mp hvi'_inter).1
  have hvi_ne_vi' : vi ≠ vi' := hvi_vi'.ne
  have hu_vi' : u ≠ vi' := fun h => hu_nmem (h ▸ mem_insert_of_mem hvi'_mem)
  have hvi_in_uvi' : vi ∈ G.neighborFinset u ∩ G.neighborFinset vi' :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huvi, (mem_neighborFinset _ _ _).mpr hvi_vi'.symm⟩
  have hu_vi'_card : (G.neighborFinset u ∩ G.neighborFinset vi').card = 1 := by
    have h1 := Finset.card_pos.mpr ⟨vi, hvi_in_uvi'⟩
    have h2 := hfree u vi' hu_vi'
    omega
  -- `N(u) ∩ N[v] = {vi}`
  have hu_Nv : G.neighborFinset u ∩ insert v (G.neighborFinset v) = {vi} := by
    ext z
    simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
    constructor
    · rintro ⟨huz, rfl | hzv⟩
      · exact absurd huz (fun h => hu_nmem (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
        h.symm)))
      · by_contra hzne
        have hm1 : vi ∈ G.neighborFinset u ∩ G.neighborFinset v :=
          mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huvi, hvi_mem⟩
        have hm2 : z ∈ G.neighborFinset u ∩ G.neighborFinset v :=
          mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huz, (mem_neighborFinset _ _ _).mpr hzv⟩
        have := Finset.one_lt_card.mpr ⟨vi, hm1, z, hm2, Ne.symm hzne⟩
        have := hfree u v huv_ne
        omega
    · rintro rfl
      exact ⟨huvi, Or.inr ((mem_neighborFinset _ _ _).mp hvi_mem)⟩
  have hNu_sub : (G.neighborFinset u).erase vi ⊆
      ((G.neighborFinset v).erase vi').biUnion
        (fun vj => G.neighborFinset vj \ insert v (G.neighborFinset v)) := by
    intro z hz
    have hz_u : z ∈ G.neighborFinset u := mem_of_mem_erase hz
    have hz_ne : z ≠ vi := (mem_erase.mp hz).1
    have hz_nNv : z ∉ insert v (G.neighborFinset v) := by
      intro hmem
      have : z ∈ ({vi} : Finset V) := hu_Nv ▸ mem_inter.mpr ⟨hz_u, hmem⟩
      exact hz_ne (mem_singleton.mp this)
    have hz_rest : z ∈ Finset.univ \ insert v (G.neighborFinset v) :=
      mem_sdiff.mpr ⟨mem_univ z, hz_nNv⟩
    have hpart := (hmy_claim_5_3 hq_even hq1 hV G hfree hv).2.2
    rw [← hpart] at hz_rest
    rcases mem_biUnion.mp hz_rest with ⟨vj, hvj_mem, hzvj⟩
    refine mem_biUnion.mpr ⟨vj, mem_erase.mpr ⟨?_, hvj_mem⟩, hzvj⟩
    intro h
    rw [h] at hzvj
    have hz_in : z ∈ G.neighborFinset u ∩ G.neighborFinset vi' :=
      mem_inter.mpr ⟨hz_u, (mem_sdiff.mp hzvj).1⟩
    have : z = vi := by
      have hsub_s : G.neighborFinset u ∩ G.neighborFinset vi' = {vi} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hvi_in_uvi', fun w hw => ?_⟩
        by_contra hwne
        have := Finset.one_lt_card.mpr ⟨vi, hvi_in_uvi', w, hw, Ne.symm hwne⟩
        omega
      rw [hsub_s] at hz_in
      exact mem_singleton.mp hz_in
    exact hz_ne this
  have hdisj : ((G.neighborFinset v).erase vi' : Set V).PairwiseDisjoint
      (fun vj => G.neighborFinset vj \ insert v (G.neighborFinset v)) := by
    intro a ha b hb hab
    exact (hmy_claim_5_3 hq_even hq1 hV G hfree hv).2.1
      (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hNu_card : ((G.neighborFinset u).erase vi).card = q := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr huvi), card_neighborFinset_eq_degree,
      hu_deg]
    omega
  have hterm_le : ∀ vj ∈ (G.neighborFinset v).erase vi',
      (((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v))).card ≤ 1 := by
    intro vj hvj
    have hvj_ne : u ≠ vj := fun h => hu_nmem (h ▸ mem_insert_of_mem (mem_of_mem_erase hvj))
    have hsub : ((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v)) ⊆
        G.neighborFinset u ∩ G.neighborFinset vj := by
      intro z hz
      exact mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1,
        (mem_sdiff.mp (mem_inter.mp hz).2).1⟩
    exact le_trans (Finset.card_le_card hsub) (hfree u vj hvj_ne)
  have hsum_eq : ∑ vj ∈ (G.neighborFinset v).erase vi',
      (((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v))).card = q := by
    have heq_bi : ((G.neighborFinset u).erase vi) =
        ((G.neighborFinset v).erase vi').biUnion (fun vj =>
          ((G.neighborFinset u).erase vi) ∩
            (G.neighborFinset vj \ insert v (G.neighborFinset v))) := by
      ext z
      simp only [mem_biUnion, mem_inter]
      constructor
      · intro hz
        rcases mem_biUnion.mp (hNu_sub hz) with ⟨vj, hvj, hzvj⟩
        exact ⟨vj, hvj, hz, hzvj⟩
      · rintro ⟨_, _, hz, _⟩; exact hz
    have hdisj2 : ((G.neighborFinset v).erase vi' : Set V).PairwiseDisjoint (fun vj =>
        ((G.neighborFinset u).erase vi) ∩
          (G.neighborFinset vj \ insert v (G.neighborFinset v))) := by
      intro a ha b hb hab
      exact Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisj ha hb hab))
    rw [← Finset.card_biUnion hdisj2, ← heq_bi, hNu_card]
  have hall_one : ∀ vj ∈ (G.neighborFinset v).erase vi',
      (((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v))).card = 1 := by
    intro vj hvj
    by_contra hne1
    have h0 : (((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v))).card = 0 := by
      have := hterm_le vj hvj; omega
    have hsum_er : ∑ z ∈ ((G.neighborFinset v).erase vi').erase vj,
        (((G.neighborFinset u).erase vi) ∩
          (G.neighborFinset z \ insert v (G.neighborFinset v))).card = q := by
      have := Finset.add_sum_erase ((G.neighborFinset v).erase vi') (fun z =>
        (((G.neighborFinset u).erase vi) ∩
          (G.neighborFinset z \ insert v (G.neighborFinset v))).card) hvj
      omega
    have hle_q1 : ∑ z ∈ ((G.neighborFinset v).erase vi').erase vj,
        (((G.neighborFinset u).erase vi) ∩
          (G.neighborFinset z \ insert v (G.neighborFinset v))).card ≤ q - 1 := by
      calc ∑ z ∈ ((G.neighborFinset v).erase vi').erase vj,
            (((G.neighborFinset u).erase vi) ∩
              (G.neighborFinset z \ insert v (G.neighborFinset v))).card
          ≤ ∑ _z ∈ ((G.neighborFinset v).erase vi').erase vj, 1 :=
            Finset.sum_le_sum fun z hz => hterm_le z (mem_of_mem_erase hz)
        _ = (((G.neighborFinset v).erase vi').erase vj).card := by simp
        _ = q - 1 := by
            rw [card_erase_of_mem hvj, card_erase_of_mem hvi'_mem,
              card_neighborFinset_eq_degree, hv_deg]
            omega
    omega
  intro vj hvj
  by_cases hvj_eq : vj = vi'
  · rw [hvj_eq]; exact hu_vi'_card
  · have hvj_er : vj ∈ (G.neighborFinset v).erase vi' := mem_erase.mpr ⟨hvj_eq, hvj⟩
    have h1 := hall_one vj hvj_er
    have hsub : ((G.neighborFinset u).erase vi) ∩
        (G.neighborFinset vj \ insert v (G.neighborFinset v)) ⊆
        G.neighborFinset u ∩ G.neighborFinset vj := fun z hz =>
      mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).1⟩
    have huvj : u ≠ vj := fun h => hu_nmem (h ▸ mem_insert_of_mem hvj)
    have hle := hfree u vj huvj
    have hge := Finset.card_le_card hsub
    omega

/-- HMY Claim 5.5: for `x ∈ A`, there are at least `(1 - ε - 3δ)q + 1` vertices of property 1
in `N(x) \ S_x^*`. -/
lemma hmy_claim_5_5 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1) {ε δ : ℚ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {x : V} (hx : x ∈ hmyA G q δ) :
    let Sx := G.neighborFinset x ∩ hmyS G q
    let SxStar := Sx ∪ (G.neighborFinset x).filter (fun u => ∃ s ∈ Sx, G.Adj u s)
    (1 - ε - 3 * δ) * (q : ℚ) + 1 <
      (((G.neighborFinset x \ SxStar) ∩ hmyV1 G q).card : ℚ) := by
  intro Sx SxStar
  have hx_deg : G.degree x = q + 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hx_nB : x ∉ hmyB G q δ := (mem_sdiff.mp hx).2
  have hSx_lt : (Sx.card : ℚ) < δ * (q : ℚ) := by
    by_contra hge
    push Not at hge
    exact hx_nB (mem_filter.mpr ⟨mem_univ x, hge⟩)
  -- Each s ∈ Sx has at most 1 neighbor in N(x)
  have hSxStar_card : SxStar.card ≤ 2 * Sx.card := by
    have hfilt_sub : (G.neighborFinset x).filter (fun u => ∃ s ∈ Sx, G.Adj u s) ⊆
        Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s) := by
      intro u hu
      rcases (mem_filter.mp hu).2 with ⟨s, hs, hus⟩
      exact mem_biUnion.mpr ⟨s, hs,
        mem_inter.mpr ⟨(mem_filter.mp hu).1, (mem_neighborFinset _ _ _).mpr hus.symm⟩⟩
    have hbi_le :
        (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card ≤ Sx.card := by
      calc (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card
          ≤ ∑ s ∈ Sx, (G.neighborFinset x ∩ G.neighborFinset s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ Sx, 1 := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hxs : x ≠ s := by
              intro h; rw [← h] at hs
              have := (mem_filter.mp (mem_inter.mp hs).2).2; omega
            exact hfree x s hxs
        _ = Sx.card := by simp
    calc SxStar.card
        ≤ Sx.card + ((G.neighborFinset x).filter (fun u => ∃ s ∈ Sx, G.Adj u s)).card :=
          Finset.card_union_le _ _
      _ ≤ Sx.card + (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card :=
          Nat.add_le_add_left (Finset.card_le_card hfilt_sub) _
      _ ≤ Sx.card + Sx.card := Nat.add_le_add_left hbi_le _
      _ = 2 * Sx.card := by omega
  let U := G.neighborFinset x \ SxStar
  let U1 := U ∩ hmyV1 G q
  have hU_card : q + 1 - 2 * Sx.card ≤ U.card := by
    have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset x) SxStar
    have hinter : (G.neighborFinset x ∩ SxStar).card ≤ SxStar.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [card_neighborFinset_eq_degree, hx_deg] at hsd
    change U.card + (G.neighborFinset x ∩ SxStar).card = q + 1 at hsd
    omega
  -- Disjointness of {Sx} and {N(u) \ N[x] : u ∈ U}
  have hdisj_U : (U : Set V).PairwiseDisjoint
      (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)) := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [mem_sdiff, mem_neighborFinset] at hz1 hz2
    have hx12 : x ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp
        hu1).1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp hu2).1).symm⟩
    have hz12 : z ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz1.1, (mem_neighborFinset _ _ _).mpr hz2.1⟩
    have hxz : x ≠ z := fun h => hz1.2 (h ▸ mem_insert_self x _)
    have := Finset.one_lt_card.mpr ⟨x, hx12, z, hz12, hxz⟩
    have := hfree u1 u2 hne
    omega
  have hdisj_Sx : Disjoint Sx
      (U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x))) := by
    rw [Finset.disjoint_left]
    intro s hs hbi
    rcases mem_biUnion.mp hbi with ⟨u, hu, hsu⟩
    have hsN : s ∈ G.neighborFinset x := (mem_inter.mp hs).1
    exact (mem_sdiff.mp hsu).2 (mem_insert_of_mem hsN)
  -- For u ∈ U: f(N(u) \ N[x]) = f(N(u)) ≥ 1, and if u ∉ V₁ then f(N(u) \ N[x]) ≥ 2
  have hfu_eq : ∀ u ∈ U,
      ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z =
      ∑ z ∈ G.neighborFinset u, hmyDef G q z := fun u hu => by
    have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp hu).1
    have hu_nSxStar : u ∉ SxStar := (mem_sdiff.mp hu).2
    have hsub : G.neighborFinset u \ insert x (G.neighborFinset x) ⊆ G.neighborFinset u :=
      Finset.sdiff_subset
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ z ∈ G.neighborFinset u ∩ insert x (G.neighborFinset x), hmyDef G q z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hzN
      · unfold hmyDef; omega
      · have hz_nS : z ∉ hmyS G q := fun hzS =>
          hu_nSxStar (mem_union_right _ (mem_filter.mpr
            ⟨huN, z, mem_inter.mpr ⟨hzN, hzS⟩, (mem_neighborFinset _ _ _).mp (mem_inter.mp hz).1⟩))
        have hdz : G.degree z = q + 1 := by
          have := hmax z
          by_contra hne
          exact hz_nS (mem_filter.mpr ⟨mem_univ z, by omega⟩)
        unfold hmyDef; omega
    have heq_inter : G.neighborFinset u \ (G.neighborFinset u \ insert x (G.neighborFinset x)) =
        G.neighborFinset u ∩ insert x (G.neighborFinset x) := by
      ext z; simp only [mem_sdiff, mem_inter]; tauto
    rw [heq_inter, hzero, zero_add]
  have hfu_ge1 : ∀ u ∈ U,
      1 ≤ ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := fun u hu => by
    rw [hfu_eq u hu]
    have hu_nSx : u ∉ Sx := fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h)
    have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp hu).1
    have hdu : G.degree u = q + 1 := by
      have := hmax u
      by_contra hne
      exact hu_nSx (mem_inter.mpr ⟨huN, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩)
    obtain ⟨w, hwN, hw_deg⟩ := (hmy_lemma_2_12 hq_even hq1 hV G hfree hmax).1 u hdu
    have hfw : 1 ≤ hmyDef G q w := by unfold hmyDef; omega
    exact le_trans hfw (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hwN)
  have hfu_ge2 : ∀ u ∈ U \ U1,
      2 ≤ ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := fun u hu => by
    have huU : u ∈ U := (mem_sdiff.mp hu).1
    have hu_nV1 : u ∉ hmyV1 G q := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨huU, h⟩)
    rw [hfu_eq u huU]
    have hge1 : 1 ≤ ∑ z ∈ G.neighborFinset u, hmyDef G q z := by
      rw [← hfu_eq u huU]; exact hfu_ge1 u huU
    by_contra hlt2
    have heq1 : ∑ z ∈ G.neighborFinset u, hmyDef G q z = 1 := by omega
    -- Show u ∈ hmyV1 G q, contradiction
    have hu_nSx : u ∉ Sx := fun h => (mem_sdiff.mp huU).2 (mem_union_left _ h)
    have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp huU).1
    have hdu : G.degree u = q + 1 := by
      have := hmax u
      by_contra hne
      exact hu_nSx (mem_inter.mpr ⟨huN, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩)
    have hex_z : ∃ z0 ∈ G.neighborFinset u, hmyDef G q z0 = 1 ∧
        ∀ z ∈ G.neighborFinset u, z ≠ z0 → hmyDef G q z = 0 := by
      by_contra hno
      have hne0 : ∃ z0 ∈ G.neighborFinset u, 0 < hmyDef G q z0 := by
        by_contra h0; push Not at h0
        have : ∑ z ∈ G.neighborFinset u, hmyDef G q z = 0 :=
          Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)
        omega
      rcases hne0 with ⟨z0, hz0, hz0_pos⟩
      have hz0_le1 : hmyDef G q z0 ≤ 1 := by
        have := Finset.single_le_sum (fun z _ => Nat.zero_le (hmyDef G q z)) hz0
        omega
      have hz0_eq1 : hmyDef G q z0 = 1 := by omega
      have hrest0 : ∀ z ∈ G.neighborFinset u, z ≠ z0 → hmyDef G q z = 0 := by
        intro z hz hne
        have hsum_er : ∑ w ∈ (G.neighborFinset u).erase z0, hmyDef G q w = 0 := by
          have := Finset.add_sum_erase (G.neighborFinset u) (hmyDef G q) hz0
          omega
        exact Finset.sum_eq_zero_iff.mp hsum_er z (mem_erase.mpr ⟨hne, hz⟩)
      exact hno ⟨z0, hz0, hz0_eq1, hrest0⟩
    rcases hex_z with ⟨z0, hz0, hz0_1, hrest0⟩
    have hdz0 : G.degree z0 = q := by
      have := hmax z0; unfold hmyDef at hz0_1; omega
    have hSq1_eq : G.neighborFinset u ∩ hmySq1 G q = (G.neighborFinset u).erase z0 := by
      ext z
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hz, hdz⟩
        have hdz' := (mem_filter.mp hdz).2
        refine ⟨?_, hz⟩
        rintro rfl; omega
      · rintro ⟨hne, hz⟩
        refine ⟨hz, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩
        have hz00 := hrest0 z hz hne
        have := hmax z
        unfold hmyDef at hz00
        omega
    have hSq_eq : G.neighborFinset u ∩ hmySq G q = {z0} := by
      ext z
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hz, hdz⟩
        have hdz' := (mem_filter.mp hdz).2
        by_contra hne
        have := hrest0 z hz hne
        unfold hmyDef at this; omega
      · rintro rfl; exact ⟨hz0, mem_filter.mpr ⟨mem_univ _, hdz0⟩⟩
    have hu_Sq1 : u ∈ hmySq1 G q := mem_filter.mpr ⟨mem_univ u, hdu⟩
    have hc1 : (G.neighborFinset u ∩ hmySq1 G q).card = q := by
      rw [hSq1_eq, card_erase_of_mem hz0, card_neighborFinset_eq_degree, hdu]; omega
    have hc2 : (G.neighborFinset u ∩ hmySq G q).card = 1 := by
      rw [hSq_eq, card_singleton]
    exact hu_nV1 (mem_filter.mpr ⟨hu_Sq1, hc1, hc2⟩)
  have hSx_sum : Sx.card ≤ ∑ s ∈ Sx, hmyDef G q s := by
    calc Sx.card = ∑ _s ∈ Sx, 1 := by simp
      _ ≤ ∑ s ∈ Sx, hmyDef G q s := by
          refine Finset.sum_le_sum fun s hs => ?_
          have := (mem_filter.mp (mem_inter.mp hs).2).2
          unfold hmyDef; omega
  have hU_sum : 2 * U.card - U1.card ≤
      ∑ u ∈ U, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
    have hU1_sub : U1 ⊆ U := Finset.inter_subset_left
    have hsplit := Finset.sum_sdiff hU1_sub (f := fun u =>
      ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z)
    have h1 : U1.card ≤ ∑ u ∈ U1,
        ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
      calc U1.card = ∑ _u ∈ U1, 1 := by simp
        _ ≤ ∑ u ∈ U1, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z :=
            Finset.sum_le_sum fun u hu => hfu_ge1 u (hU1_sub hu)
    have h2 : 2 * (U \ U1).card ≤ ∑ u ∈ U \ U1,
        ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
      calc 2 * (U \ U1).card = ∑ _u ∈ U \ U1, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ U \ U1, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z :=
            Finset.sum_le_sum hfu_ge2
    have hU1_le : U1.card ≤ U.card := Finset.card_le_card hU1_sub
    have hdiff_c : (U \ U1).card = U.card - U1.card := Finset.card_sdiff_of_subset hU1_sub
    omega
  have hbi_sum : ∑ u ∈ U, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z =
      ∑ z ∈ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
        hmyDef G q z := (Finset.sum_biUnion hdisj_U).symm
  have htotal : Sx.card + (2 * U.card - U1.card) ≤ ∑ v : V, hmyDef G q v := by
    calc Sx.card + (2 * U.card - U1.card)
        ≤ ∑ s ∈ Sx, hmyDef G q s +
          ∑ z ∈ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
            hmyDef G q z := by omega
      _ = ∑ z ∈ Sx ∪ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
            hmyDef G q z := (Finset.sum_union hdisj_Sx).symm
      _ ≤ ∑ v : V, hmyDef G q v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hU1_le : U1.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
  have hnat_bound : 2 * (q + 1) ≤ 3 * Sx.card + U1.card + ∑ v : V, hmyDef G q v := by
    omega
  have hq_bound : 2 * ((q : ℚ) + 1) ≤
      3 * (Sx.card : ℚ) + (U1.card : ℚ) + (∑ v : V, hmyDef G q v : ℚ) := by
    exact_mod_cast hnat_bound
  linarith

/-- HMY Claim 5.6: `R` is a 1-intersecting `(q + 1)`-hypergraph with `|R| ≥ q² - ε q - 2/δ`. -/
lemma hmy_claim_5_6 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδq : 1 < δ * (q : ℚ))
    (hq_big_51 : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (hq_big_56 : 2 / δ < (1 - ε - 4 * δ) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    OneIntersecting q (hmyR G q δ) := by
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := hbas.1
  have hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ :=
    (hmy_claim_5_1 hq_even hq1 hV hε0 hε1 hδ0 hq_big_51 G hfree hmax he).1
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
  have h1e4d : 0 < 1 - ε - 4 * δ := by
    have h2d_pos : 0 < 2 / δ := by positivity
    have hmul : 0 < (1 - ε - 4 * δ) * (q : ℚ) := lt_trans h2d_pos hq_big_56
    exact (mul_pos_iff_of_pos_right hq_pos).mp hmul
  have hstep1 : ∀ x ∈ hmyA G q δ, ∀ y ∈ hmyA G q δ, G.Adj x y →
      ¬ Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    intro x hx y hy hxy_adj hdisj_xy
    have hx_deg : G.degree x = q + 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hx_nB : x ∉ hmyB G q δ := (mem_sdiff.mp hx).2
    have hy_Sq1 : y ∈ hmySq1 G q := (mem_sdiff.mp hy).1
    let Sx := G.neighborFinset x ∩ hmyS G q
    let SxStar := Sx ∪ (G.neighborFinset x).filter (fun z => ∃ s ∈ Sx, G.Adj z s)
    let U := G.neighborFinset x \ SxStar
    let U1 := U ∩ hmyV1 G q
    have hSx_lt : (Sx.card : ℚ) < δ * (q : ℚ) := by
      by_contra hge; push Not at hge
      exact hx_nB (mem_filter.mpr ⟨mem_univ x, hge⟩)
    have hSxStar_card : SxStar.card ≤ 2 * Sx.card := by
      have hfilt_sub : (G.neighborFinset x).filter (fun z => ∃ s ∈ Sx, G.Adj z s) ⊆
          Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s) := by
        intro z hz; rcases (mem_filter.mp hz).2 with ⟨s, hs, hzs⟩
        exact mem_biUnion.mpr ⟨s, hs,
          mem_inter.mpr ⟨(mem_filter.mp hz).1, (mem_neighborFinset _ _ _).mpr hzs.symm⟩⟩
      have hbi_le :
          (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card ≤ Sx.card := by
        calc (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card
            ≤ ∑ s ∈ Sx, (G.neighborFinset x ∩ G.neighborFinset s).card := Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ Sx, 1 := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hxs : x ≠ s := by
                intro h; rw [← h] at hs
                have := (mem_filter.mp (mem_inter.mp hs).2).2; omega
              exact hfree x s hxs
          _ = Sx.card := by simp
      calc SxStar.card
          ≤ Sx.card + ((G.neighborFinset x).filter (fun z => ∃ s ∈ Sx, G.Adj z s)).card :=
            Finset.card_union_le _ _
        _ ≤ Sx.card + (Sx.biUnion (fun s => G.neighborFinset x ∩ G.neighborFinset s)).card :=
            Nat.add_le_add_left (Finset.card_le_card hfilt_sub) _
        _ ≤ Sx.card + Sx.card := Nat.add_le_add_left hbi_le _
        _ = 2 * Sx.card := by omega
    have hU_nat : q + 1 ≤ U.card + 2 * Sx.card := by
      have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset x) SxStar
      have hinter : (G.neighborFinset x ∩ SxStar).card ≤ SxStar.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [card_neighborFinset_eq_degree, hx_deg] at hsd
      change U.card + (G.neighborFinset x ∩ SxStar).card = q + 1 at hsd
      omega
    have hdisj_U : (U : Set V).PairwiseDisjoint
        (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)) := by
      intro u1 hu1 u2 hu2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_sdiff, mem_neighborFinset] at hz1 hz2
      have hx12 : x ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp
          hu1).1).symm,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp hu2).1).symm⟩
      have hz12 : z ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz1.1, (mem_neighborFinset _ _ _).mpr hz2.1⟩
      have hxz : x ≠ z := fun h => hz1.2 (h ▸ mem_insert_self x _)
      have := Finset.one_lt_card.mpr ⟨x, hx12, z, hz12, hxz⟩
      have := hfree u1 u2 hne; omega
    have hdisj_Sx : Disjoint Sx
        (U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x))) := by
      rw [Finset.disjoint_left]; intro s hs hbi
      rcases mem_biUnion.mp hbi with ⟨u, _, hsu⟩
      exact (mem_sdiff.mp hsu).2 (mem_insert_of_mem (mem_inter.mp hs).1)
    have hfu_eq : ∀ u ∈ U,
        ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z =
        ∑ z ∈ G.neighborFinset u, hmyDef G q z := fun u hu => by
      have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp hu).1
      have hu_nSxStar : u ∉ SxStar := (mem_sdiff.mp hu).2
      have hsub : G.neighborFinset u \ insert x (G.neighborFinset x) ⊆ G.neighborFinset u :=
        Finset.sdiff_subset
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ z ∈ G.neighborFinset u ∩ insert x (G.neighborFinset x), hmyDef G q z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hzN
        · unfold hmyDef; omega
        · have hz_nS : z ∉ hmyS G q := fun hzS =>
            hu_nSxStar (mem_union_right _ (mem_filter.mpr
              ⟨huN, z, mem_inter.mpr ⟨hzN, hzS⟩, (mem_neighborFinset _ _ _).mp (mem_inter.mp
                hz).1⟩))
          have hdz : G.degree z = q + 1 := by
            have := hmax z; by_contra hne
            exact hz_nS (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          unfold hmyDef; omega
      have heq_inter : G.neighborFinset u \ (G.neighborFinset u \ insert x (G.neighborFinset x)) =
          G.neighborFinset u ∩ insert x (G.neighborFinset x) := by
        ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [heq_inter, hzero, zero_add]
    have hfu_ge1 : ∀ u ∈ U,
        1 ≤ ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := fun u hu => by
      rw [hfu_eq u hu]
      have hu_nSx : u ∉ Sx := fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h)
      have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp hu).1
      have hdu : G.degree u = q + 1 := by
        have := hmax u; by_contra hne
        exact hu_nSx (mem_inter.mpr ⟨huN, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩)
      obtain ⟨w, hwN, hw_deg⟩ := (hmy_lemma_2_12 hq_even hq1 hV G hfree hmax).1 u hdu
      have hfw : 1 ≤ hmyDef G q w := by unfold hmyDef; omega
      exact le_trans hfw (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hwN)
    have hfu_ge2 : ∀ u ∈ U \ U1,
        2 ≤ ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := fun u hu => by
      have huU : u ∈ U := (mem_sdiff.mp hu).1
      have hu_nV1 : u ∉ hmyV1 G q := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨huU, h⟩)
      rw [hfu_eq u huU]
      have hge1 : 1 ≤ ∑ z ∈ G.neighborFinset u, hmyDef G q z := by
        rw [← hfu_eq u huU]; exact hfu_ge1 u huU
      by_contra hlt2
      have heq1 : ∑ z ∈ G.neighborFinset u, hmyDef G q z = 1 := by omega
      have hu_nSx : u ∉ Sx := fun h => (mem_sdiff.mp huU).2 (mem_union_left _ h)
      have huN : u ∈ G.neighborFinset x := (mem_sdiff.mp huU).1
      have hdu : G.degree u = q + 1 := by
        have := hmax u; by_contra hne
        exact hu_nSx (mem_inter.mpr ⟨huN, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩)
      have hex_z : ∃ z0 ∈ G.neighborFinset u, hmyDef G q z0 = 1 ∧
          ∀ z ∈ G.neighborFinset u, z ≠ z0 → hmyDef G q z = 0 := by
        by_contra hno
        have hne0 : ∃ z0 ∈ G.neighborFinset u, 0 < hmyDef G q z0 := by
          by_contra h0; push Not at h0
          have : ∑ z ∈ G.neighborFinset u, hmyDef G q z = 0 :=
            Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)
          omega
        rcases hne0 with ⟨z0, hz0, hz0_pos⟩
        have hz0_le1 : hmyDef G q z0 ≤ 1 := by
          have := Finset.single_le_sum (fun z _ => Nat.zero_le (hmyDef G q z)) hz0; omega
        have hz0_eq1 : hmyDef G q z0 = 1 := by omega
        have hrest0 : ∀ z ∈ G.neighborFinset u, z ≠ z0 → hmyDef G q z = 0 := by
          intro z hz hne
          have hsum_er : ∑ w ∈ (G.neighborFinset u).erase z0, hmyDef G q w = 0 := by
            have := Finset.add_sum_erase (G.neighborFinset u) (hmyDef G q) hz0; omega
          exact Finset.sum_eq_zero_iff.mp hsum_er z (mem_erase.mpr ⟨hne, hz⟩)
        exact hno ⟨z0, hz0, hz0_eq1, hrest0⟩
      rcases hex_z with ⟨z0, hz0, hz0_1, hrest0⟩
      have hdz0 : G.degree z0 = q := by
        have := hmax z0; unfold hmyDef at hz0_1; omega
      have hSq1_eq : G.neighborFinset u ∩ hmySq1 G q = (G.neighborFinset u).erase z0 := by
        ext z; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨hz, hdz⟩
          have hdz' := (mem_filter.mp hdz).2
          refine ⟨?_, hz⟩; rintro rfl; omega
        · rintro ⟨hne, hz⟩
          refine ⟨hz, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩
          have hz00 := hrest0 z hz hne; have := hmax z; unfold hmyDef at hz00; omega
      have hSq_eq : G.neighborFinset u ∩ hmySq G q = {z0} := by
        ext z; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hz, hdz⟩
          have hdz' := (mem_filter.mp hdz).2
          by_contra hne
          have := hrest0 z hz hne; unfold hmyDef at this; omega
        · rintro rfl; exact ⟨hz0, mem_filter.mpr ⟨mem_univ _, hdz0⟩⟩
      have hu_Sq1 : u ∈ hmySq1 G q := mem_filter.mpr ⟨mem_univ u, hdu⟩
      have hc1 : (G.neighborFinset u ∩ hmySq1 G q).card = q := by
        rw [hSq1_eq, card_erase_of_mem hz0, card_neighborFinset_eq_degree, hdu]; omega
      have hc2 : (G.neighborFinset u ∩ hmySq G q).card = 1 := by rw [hSq_eq, card_singleton]
      exact hu_nV1 (mem_filter.mpr ⟨hu_Sq1, hc1, hc2⟩)
    have hU_sum : 2 * U.card - U1.card ≤
        ∑ u ∈ U, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
      have hU1_sub : U1 ⊆ U := Finset.inter_subset_left
      have hsplit := Finset.sum_sdiff hU1_sub (f := fun u =>
        ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z)
      have h1 : U1.card ≤ ∑ u ∈ U1,
          ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
        calc U1.card = ∑ _u ∈ U1, 1 := by simp
          _ ≤ ∑ u ∈ U1, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z :=
              Finset.sum_le_sum fun u hu => hfu_ge1 u (hU1_sub hu)
      have h2 : 2 * (U \ U1).card ≤ ∑ u ∈ U \ U1,
          ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z := by
        calc 2 * (U \ U1).card = ∑ _u ∈ U \ U1, 2 := by simp [mul_comm]
          _ ≤ ∑ u ∈ U \ U1,
                ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z :=
              Finset.sum_le_sum hfu_ge2
      have hU1_le : U1.card ≤ U.card := Finset.card_le_card hU1_sub
      have hdiff_c : (U \ U1).card = U.card - U1.card := Finset.card_sdiff_of_subset hU1_sub
      omega
    have hU1_disj : ∀ v ∈ U1, Disjoint (G.neighborFinset v) (G.neighborFinset x) := by
      intro v hv
      have hvU : v ∈ U := (mem_inter.mp hv).1
      have hvN : v ∈ G.neighborFinset x := (mem_sdiff.mp hvU).1
      have hvV1 : v ∈ hmyV1 G q := (mem_inter.mp hv).2
      by_cases hvy : v = y
      · subst hvy; exact hdisj_xy.symm
      · have hy_nNv : y ∉ insert v (G.neighborFinset v) := by
          intro hmem; rcases mem_insert.mp hmem with rfl | hyNv
          · exact hvy rfl
          · exact Finset.disjoint_left.mp hdisj_xy hvN ((mem_neighborFinset _ _ _).mpr
              ((mem_neighborFinset _ _ _).mp hyNv).symm)
        obtain ⟨⟨w, hw_mem, hw_iso, hw_match⟩, _, _⟩ := hmy_claim_5_3 hq_even hq1 hV G hfree hvV1
        by_cases hxw : x = w
        · subst hxw; exact (hw_iso x ((mem_neighborFinset _ _ _).mpr
            ((mem_neighborFinset _ _ _).mp hvN).symm) rfl).symm
        · exfalso
          have h54 := hmy_claim_5_4 hq_even hq1 hV G hfree hvV1 hw_mem
            (hw_iso w hw_mem rfl) hw_match hy_Sq1 hy_nNv
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN).symm) hxw
              hxy_adj.symm
            x ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN).symm)
          have hzero : (G.neighborFinset y ∩ G.neighborFinset x).card = 0 := by
            rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
            exact hdisj_xy.symm
          omega
    have hU1_sub_Nx : U1 ⊆ G.neighborFinset x :=
      Finset.Subset.trans Finset.inter_subset_left Finset.sdiff_subset
    have hNx_deg_sum : ∑ z ∈ G.neighborFinset x, G.degree z ≤ (q + 1) ^ 2 - U1.card := by
      have hdeg_split : ∀ z ∈ G.neighborFinset x,
          G.degree z = 1 + (G.neighborFinset z ∩ G.neighborFinset x).card +
            (G.neighborFinset z \ insert x (G.neighborFinset x)).card := by
        intro z hz
        have hxz : x ∈ G.neighborFinset z := (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _
          _ _).mp hz).symm
        have h1 : G.neighborFinset z ∩ insert x (G.neighborFinset x) =
            insert x (G.neighborFinset z ∩ G.neighborFinset x) := by
          ext a; simp only [mem_inter, mem_insert]; constructor
          · rintro ⟨haz, rfl | hax⟩; exact Or.inl rfl; exact Or.inr ⟨haz, hax⟩
          · rintro (rfl | ⟨haz, hax⟩); exact ⟨hxz, Or.inl rfl⟩; exact ⟨haz, Or.inr hax⟩
        have hx_nin : x ∉ G.neighborFinset z ∩ G.neighborFinset x :=
          fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).2
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset z)
          (insert x (G.neighborFinset x))
        rw [h1, Finset.card_insert_of_notMem hx_nin, card_neighborFinset_eq_degree] at hpart
        omega
      have hsum_deg : ∑ z ∈ G.neighborFinset x, G.degree z =
          (G.neighborFinset x).card +
          ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ G.neighborFinset x).card +
          ∑ z ∈ G.neighborFinset x,
            (G.neighborFinset z \ insert x (G.neighborFinset x)).card := by
        calc ∑ z ∈ G.neighborFinset x, G.degree z
            = ∑ z ∈ G.neighborFinset x, (1 + (G.neighborFinset z ∩ G.neighborFinset x).card +
                (G.neighborFinset z \ insert x (G.neighborFinset x)).card) :=
              Finset.sum_congr rfl hdeg_split
          _ = _ := by simp [Finset.sum_add_distrib]
      have hsum_in : ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ G.neighborFinset x).card ≤
          q + 1 - U1.card := by
        rw [← Finset.sum_sdiff hU1_sub_Nx]
        have h0 : ∑ z ∈ U1, (G.neighborFinset z ∩ G.neighborFinset x).card = 0 :=
          Finset.sum_eq_zero fun z hz => by
            rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]; exact hU1_disj z hz
        have h1 : ∑ z ∈ G.neighborFinset x \ U1,
            (G.neighborFinset z ∩ G.neighborFinset x).card ≤ (G.neighborFinset x \ U1).card := by
          calc ∑ z ∈ G.neighborFinset x \ U1, (G.neighborFinset z ∩ G.neighborFinset x).card
              ≤ ∑ _z ∈ G.neighborFinset x \ U1, 1 := Finset.sum_le_sum fun z hz => by
                have hzx : z ≠ x := ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp hz).1).ne'
                exact hfree z x hzx
            _ = (G.neighborFinset x \ U1).card := by simp
        have hU1_le := Finset.card_le_card hU1_sub_Nx
        have hsd := Finset.card_sdiff_of_subset hU1_sub_Nx
        rw [card_neighborFinset_eq_degree, hx_deg] at hsd hU1_le
        omega
      have hdisj_Nx : (G.neighborFinset x : Set V).PairwiseDisjoint
          (fun z => G.neighborFinset z \ insert x (G.neighborFinset x)) := by
        intro z1 hz1 z2 hz2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [mem_sdiff, mem_neighborFinset] at ha1 ha2
        have hx12 : x ∈ G.neighborFinset z1 ∩ G.neighborFinset z2 :=
          mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hz1).symm,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hz2).symm⟩
        have ha12 : a ∈ G.neighborFinset z1 ∩ G.neighborFinset z2 :=
          mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha1.1, (mem_neighborFinset _ _ _).mpr ha2.1⟩
        have hxa : x ≠ a := fun h => ha1.2 (h ▸ mem_insert_self x _)
        have := Finset.one_lt_card.mpr ⟨x, hx12, a, ha12, hxa⟩
        have := hfree z1 z2 hne; omega
      have hsum_out : ∑ z ∈ G.neighborFinset x,
          (G.neighborFinset z \ insert x (G.neighborFinset x)).card ≤ q ^ 2 - 1 := by
        rw [← Finset.card_biUnion hdisj_Nx]
        have hsub : (G.neighborFinset x).biUnion
            (fun z => G.neighborFinset z \ insert x (G.neighborFinset x)) ⊆
            Finset.univ \ insert x (G.neighborFinset x) := by
          intro a ha; rcases mem_biUnion.mp ha with ⟨_, _, ha'⟩
          exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ha').2⟩
        have hle := Finset.card_le_card hsub
        have hins : (insert x (G.neighborFinset x)).card = q + 2 := by
          rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
            card_neighborFinset_eq_degree, hx_deg]
        have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (insert x (G.neighborFinset x)))
        rw [Finset.card_univ, hV, hins] at hsd
        have hq2 : 1 ≤ q ^ 2 := by nlinarith
        omega
      rw [card_neighborFinset_eq_degree, hx_deg] at hsum_deg
      have hU1_le : U1.card ≤ q + 1 := by
        calc U1.card ≤ (G.neighborFinset x).card := Finset.card_le_card hU1_sub_Nx
          _ = q + 1 := by rw [card_neighborFinset_eq_degree, hx_deg]
      have hsq : (q + 1) ^ 2 = (q + 1) + (q + 1) + (q ^ 2 - 1) := by
        have hq2 : 1 ≤ q ^ 2 := by nlinarith
        zify [hq2]; ring
      omega
    have hU1_le_Sx : U1.card ≤ ∑ s ∈ Sx, hmyDef G q s := by
      have hsum_def_deg : ∑ z ∈ G.neighborFinset x, hmyDef G q z +
          ∑ z ∈ G.neighborFinset x, G.degree z = (q + 1) ^ 2 := by
        calc ∑ z ∈ G.neighborFinset x, hmyDef G q z + ∑ z ∈ G.neighborFinset x, G.degree z
            = ∑ z ∈ G.neighborFinset x, (hmyDef G q z + G.degree z) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ _z ∈ G.neighborFinset x, (q + 1) := Finset.sum_congr rfl fun z _ => by
              have := hmax z; unfold hmyDef; omega
          _ = (G.neighborFinset x).card * (q + 1) := by simp
          _ = (q + 1) ^ 2 := by rw [card_neighborFinset_eq_degree, hx_deg]; ring
      have hSx_eq : ∑ z ∈ G.neighborFinset x, hmyDef G q z = ∑ s ∈ Sx, hmyDef G q s := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left : Sx ⊆ G.neighborFinset x)]
        have h0 : ∑ z ∈ G.neighborFinset x \ Sx, hmyDef G q z = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have hzN : z ∈ G.neighborFinset x := (mem_sdiff.mp hz).1
            have hz_nS : z ∉ hmyS G q := fun hS => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨hzN, hS⟩)
            have hdz : G.degree z = q + 1 := by
              have := hmax z; by_contra hne
              exact hz_nS (mem_filter.mpr ⟨mem_univ z, by omega⟩)
            unfold hmyDef; omega
        rw [h0, zero_add]
      have hU1_le : U1.card ≤ (q + 1) ^ 2 := by
        have h1 : U1.card ≤ q + 1 := by
          calc U1.card ≤ (G.neighborFinset x).card := Finset.card_le_card hU1_sub_Nx
            _ = q + 1 := by rw [card_neighborFinset_eq_degree, hx_deg]
        exact le_trans h1 (by nlinarith)
      omega
    have hbi_sum : ∑ u ∈ U, ∑ z ∈ G.neighborFinset u \ insert x (G.neighborFinset x), hmyDef G q z =
        ∑ z ∈ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
          hmyDef G q z := (Finset.sum_biUnion hdisj_U).symm
    have htotal : 2 * U.card ≤ ∑ v : V, hmyDef G q v := by
      have hU1_le : U1.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      calc 2 * U.card
          = U1.card + (2 * U.card - U1.card) := by omega
        _ ≤ ∑ s ∈ Sx, hmyDef G q s +
            ∑ z ∈ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
              hmyDef G q z := by omega
        _ = ∑ z ∈ Sx ∪ U.biUnion (fun u => G.neighborFinset u \ insert x (G.neighborFinset x)),
              hmyDef G q z := (Finset.sum_union hdisj_Sx).symm
        _ ≤ ∑ v : V, hmyDef G q v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2U_q : 2 * (U.card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
      have h1 : (2 * U.card : ℚ) ≤ (∑ v : V, hmyDef G q v : ℚ) := by exact_mod_cast htotal
      linarith
    have hU_q : (q : ℚ) + 1 - 2 * (Sx.card : ℚ) ≤ (U.card : ℚ) := by
      have h1 : ((q + 1 : ℕ) : ℚ) ≤ ((U.card + 2 * Sx.card : ℕ) : ℚ) := by exact_mod_cast hU_nat
      push_cast at h1; linarith
    linarith
  -- Step 2: V₁ ⊆ A, and every isolated vertex w of G[N(v)] (v ∈ V₁) lies in S ∪ B.
  have hV1_sub_A : ∀ v ∈ hmyV1 G q, v ∈ hmyA G q δ := by
    intro v hv
    have hv_Sq1 : v ∈ hmySq1 G q := (mem_filter.mp hv).1
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp hv_Sq1).2
    have hv_q : (G.neighborFinset v ∩ hmySq1 G q).card = q := (mem_filter.mp hv).2.1
    have hS_sub : G.neighborFinset v ∩ hmyS G q ⊆
        G.neighborFinset v \ (G.neighborFinset v ∩ hmySq1 G q) := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).1, fun h => ?_⟩
      have h1 := (mem_filter.mp (mem_inter.mp hz).2).2
      have h2 := (mem_filter.mp (mem_inter.mp h).2).2
      omega
    have hcard_le : (G.neighborFinset v ∩ hmyS G q).card ≤ 1 := by
      have h1 := Finset.card_le_card hS_sub
      have h2 := Finset.card_sdiff_of_subset
        (Finset.inter_subset_left : G.neighborFinset v ∩ hmySq1 G q ⊆ G.neighborFinset v)
      rw [card_neighborFinset_eq_degree, hv_deg, hv_q] at h2
      omega
    have hv_nB : v ∉ hmyB G q δ := by
      intro hvB
      have hge := (mem_filter.mp hvB).2
      have hle_q : ((G.neighborFinset v ∩ hmyS G q).card : ℚ) ≤ 1 := by exact_mod_cast hcard_le
      linarith
    exact mem_sdiff.mpr ⟨hv_Sq1, hv_nB⟩
  have hw_in_SB : ∀ {v w : V}, v ∈ hmyV1 G q → w ∈ G.neighborFinset v →
      Disjoint (G.neighborFinset w) (G.neighborFinset v) → w ∈ hmyS G q ∪ hmyB G q δ := by
    intro v w hv hw_mem hw_iso
    have hw_nA : w ∉ hmyA G q δ := fun hwA =>
      hstep1 v (hV1_sub_A v hv) w hwA ((mem_neighborFinset _ _ _).mp hw_mem) hw_iso.symm
    by_cases hwB : w ∈ hmyB G q δ
    · exact mem_union_right _ hwB
    · have hw_nSq1 : w ∉ hmySq1 G q := fun hwSq1 => hw_nA (mem_sdiff.mpr ⟨hwSq1, hwB⟩)
      have hdw : G.degree w ≤ q := by
        have := hmax w; by_contra hgt
        exact hw_nSq1 (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hdw⟩)
  -- Main proof: any two distinct x, y ∈ A share a neighbor
  refine ⟨fun h hh => ?_, fun h1 hh1 h2 hh2 hne => ?_⟩
  · rcases mem_image.mp hh with ⟨x, hx, rfl⟩
    rw [card_neighborFinset_eq_degree]
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2
  · rcases mem_image.mp hh1 with ⟨x, hx, rfl⟩
    rcases mem_image.mp hh2 with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := by rintro rfl; exact hne rfl
    have hle1 : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := hfree x y hxy
    suffices hne_disj : ¬ Disjoint (G.neighborFinset x) (G.neighborFinset y) by
      obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hne_disj
      have hpos : 0 < (G.neighborFinset x ∩ G.neighborFinset y).card :=
        Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨hzx, hzy⟩⟩
      omega
    by_cases hxy_adj : G.Adj x y
    · exact hstep1 x hx y hy hxy_adj
    · -- Case 2: ¬ G.Adj x y
      intro hdisj_xy
      have hy_deg : G.degree y = q + 1 := (mem_filter.mp (mem_sdiff.mp hy).1).2
      have hy_nB : y ∉ hmyB G q δ := (mem_sdiff.mp hy).2
      have hy_Sx_lt : ((G.neighborFinset y ∩ hmyS G q).card : ℚ) < δ * (q : ℚ) := by
        by_contra hge; push Not at hge
        exact hy_nB (mem_filter.mpr ⟨mem_univ y, hge⟩)
      let Sx := G.neighborFinset x ∩ hmyS G q
      let SxStar := Sx ∪ (G.neighborFinset x).filter (fun z => ∃ s ∈ Sx, G.Adj z s)
      let Ux := (G.neighborFinset x \ SxStar) ∩ hmyV1 G q
      have h55 := hmy_claim_5_5 hq_even hq1 hV G hfree hmax hfV hx
      dsimp only at h55
      have hex_w : ∀ v ∈ Ux, ∃ w ∈ G.neighborFinset v,
          Disjoint (G.neighborFinset w) (G.neighborFinset v) ∧
          (∀ z ∈ G.neighborFinset v, z ≠ w → (G.neighborFinset z ∩ G.neighborFinset v).card = 1) :=
        fun v hv => by
          obtain ⟨⟨w, hw1, hw2, hw3⟩, _, _⟩ :=
            hmy_claim_5_3 hq_even hq1 hV G hfree (mem_inter.mp hv).2
          exact ⟨w, hw1, hw2 w hw1 rfl, hw3⟩
      let w_fn : ∀ v ∈ Ux, V := fun v hv => Classical.choose (hex_w v hv)
      have hw_spec : ∀ v (hv : v ∈ Ux), w_fn v hv ∈ G.neighborFinset v ∧
          Disjoint (G.neighborFinset (w_fn v hv)) (G.neighborFinset v) ∧
          (∀ z ∈ G.neighborFinset v, z ≠ w_fn v hv →
            (G.neighborFinset z ∩ G.neighborFinset v).card = 1) :=
        fun v hv => Classical.choose_spec (hex_w v hv)
      have hw_Ny : ∀ v (hv : v ∈ Ux), w_fn v hv ∈ G.neighborFinset y := by
        intro v hv
        have hvV1 : v ∈ hmyV1 G q := (mem_inter.mp hv).2
        have hvN : v ∈ G.neighborFinset x := (mem_sdiff.mp (mem_inter.mp hv).1).1
        have hxNv : x ∈ G.neighborFinset v :=
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hvN).symm
        have hy_nNv : y ∉ insert v (G.neighborFinset v) := by
          intro hmem; rcases mem_insert.mp hmem with rfl | hyNv
          · exact hxy_adj ((mem_neighborFinset _ _ _).mp hvN)
          · exact Finset.disjoint_left.mp hdisj_xy hvN
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hyNv).symm)
        obtain ⟨hw_mem, hw_iso, hw_match⟩ := hw_spec v hv
        obtain ⟨_, _, hpart⟩ := hmy_claim_5_3 hq_even hq1 hV G hfree hvV1
        have hsub : G.neighborFinset y \ {w_fn v hv} ⊆
            ((G.neighborFinset v).erase x).biUnion
              (fun z => G.neighborFinset z \ insert v (G.neighborFinset v)) := by
          intro a ha
          have ha_y : a ∈ G.neighborFinset y := (mem_sdiff.mp ha).1
          have ha_nw : a ≠ w_fn v hv := fun h => (mem_sdiff.mp ha).2 (mem_singleton.mpr h)
          have ha_nNv : a ∉ insert v (G.neighborFinset v) := by
            intro hmem; rcases mem_insert.mp hmem with rfl | haNv
            · exact Finset.disjoint_left.mp hdisj_xy hvN ha_y
            · have ha_ne_w : a ≠ w_fn v hv := ha_nw
              have h54 := hmy_claim_5_4 hq_even hq1 hV G hfree hvV1 hw_mem hw_iso hw_match
                (mem_sdiff.mp hy).1 hy_nNv haNv ha_ne_w ((mem_neighborFinset _ _ _).mp ha_y)
                x hxNv
              have hzero : (G.neighborFinset y ∩ G.neighborFinset x).card = 0 := by
                rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]; exact hdisj_xy.symm
              omega
          have ha_bi : a ∈ (G.neighborFinset v).biUnion
              (fun z => G.neighborFinset z \ insert v (G.neighborFinset v)) := by
            rw [hpart]; exact mem_sdiff.mpr ⟨mem_univ a, ha_nNv⟩
          rcases mem_biUnion.mp ha_bi with ⟨z, hz, haz⟩
          have hzx : z ≠ x := by
            rintro rfl
            exact Finset.disjoint_left.mp hdisj_xy (mem_sdiff.mp haz).1 ha_y
          exact mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hzx, hz⟩, haz⟩
        have hsub2 : G.neighborFinset y \ {w_fn v hv} ⊆
            ((G.neighborFinset v).erase x).biUnion (fun z =>
              (G.neighborFinset y \ {w_fn v hv}) ∩
                (G.neighborFinset z \ insert v (G.neighborFinset v))) := by
          intro a ha
          rcases mem_biUnion.mp (hsub ha) with ⟨z, hz, haz⟩
          exact mem_biUnion.mpr ⟨z, hz, mem_inter.mpr ⟨ha, haz⟩⟩
        have hcard_le : (G.neighborFinset y \ {w_fn v hv}).card ≤ q := by
          calc (G.neighborFinset y \ {w_fn v hv}).card
              ≤ (((G.neighborFinset v).erase x).biUnion (fun z =>
                  (G.neighborFinset y \ {w_fn v hv}) ∩
                    (G.neighborFinset z \ insert v (G.neighborFinset v)))).card :=
                Finset.card_le_card hsub2
            _ ≤ ∑ z ∈ (G.neighborFinset v).erase x,
                  ((G.neighborFinset y \ {w_fn v hv}) ∩
                    (G.neighborFinset z \ insert v (G.neighborFinset v))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ (G.neighborFinset v).erase x, 1 := by
                refine Finset.sum_le_sum fun z hz => ?_
                have hyz : y ≠ z := fun h => hy_nNv (h ▸ mem_insert_of_mem (mem_of_mem_erase hz))
                have hinter_sub : (G.neighborFinset y \ {w_fn v hv}) ∩
                    (G.neighborFinset z \ insert v (G.neighborFinset v)) ⊆
                    G.neighborFinset y ∩ G.neighborFinset z := fun a ha =>
                  mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp ha).1).1,
                    (mem_sdiff.mp (mem_inter.mp ha).2).1⟩
                exact le_trans (Finset.card_le_card hinter_sub) (hfree y z hyz)
            _ = ((G.neighborFinset v).erase x).card := by simp
            _ = q := by
                have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hvV1).1).2
                rw [card_erase_of_mem hxNv, card_neighborFinset_eq_degree, hv_deg]; omega
        by_contra hw_nmem
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hw_nmem,
          card_neighborFinset_eq_degree, hy_deg] at hcard_le
        omega
      let g : V → V := fun v => if hv : v ∈ Ux then w_fn v hv else v
      have hg_mem : ∀ v ∈ Ux, g v ∈ (G.neighborFinset y ∩ hmyS G q) ∪ hmyB G q δ := by
        intro v hv
        simp only [g, dite_eq_left hv]
        obtain ⟨hw_mem, hw_iso, _⟩ := hw_spec v hv
        have hw_SB := hw_in_SB (mem_inter.mp hv).2 hw_mem hw_iso
        rcases mem_union.mp hw_SB with hwS | hwB
        · exact mem_union_left _ (mem_inter.mpr ⟨hw_Ny v hv, hwS⟩)
        · exact mem_union_right _ hwB
      have hg_inj : Set.InjOn g (Ux : Set V) := by
        intro v1 hv1 v2 hv2 heq
        simp only [mem_coe] at hv1 hv2
        simp only [g, dite_eq_left hv1, dite_eq_left hv2] at heq
        by_contra hne12
        set w := w_fn v1 hv1
        have hw_y : w ∈ G.neighborFinset y := hw_Ny v1 hv1
        have hwx : w ≠ x := fun h => hxy_adj (h ▸ ((mem_neighborFinset _ _ _).mp hw_y).symm)
        have hv1_in : v1 ∈ G.neighborFinset x ∩ G.neighborFinset w :=
          mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hv1).1).1,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (hw_spec v1 hv1).1).symm⟩
        have hv2_in : v2 ∈ G.neighborFinset x ∩ G.neighborFinset w :=
          mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hv2).1).1,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (heq ▸ (hw_spec v2
              hv2).1)).symm⟩
        have := Finset.one_lt_card.mpr ⟨v1, hv1_in, v2, hv2_in, hne12⟩
        have := hfree x w hwx.symm
        omega
      have hUx_le : Ux.card ≤ ((G.neighborFinset y ∩ hmyS G q) ∪ hmyB G q δ).card :=
        Finset.card_le_card_of_injOn g (fun v hv => hg_mem v hv) hg_inj
      have hUx_le2 : Ux.card ≤ (G.neighborFinset y ∩ hmyS G q).card + (hmyB G q δ).card :=
        le_trans hUx_le (Finset.card_union_le _ _)
      have hUx_q : (Ux.card : ℚ) ≤
          ((G.neighborFinset y ∩ hmyS G q).card : ℚ) + ((hmyB G q δ).card : ℚ) := by
        exact_mod_cast hUx_le2
      change (1 - ε - 3 * δ) * (q : ℚ) + 1 < (Ux.card : ℚ) at h55
      linarith only [h55, hUx_q, hy_Sx_lt, hB_le, hq_big_56]

/-- For `v ∈ V₁^* = V₁ \ N(B)`, the unique isolated vertex of `G[N(v)]` has degree `q`
(and is therefore the unique neighbor of `v` in `S_q`). -/
lemma hmy_V1star_isolated {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 1 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV1star G q δ) :
    ∃ s ∈ G.neighborFinset v ∩ hmySq G q,
      Disjoint (G.neighborFinset s) (G.neighborFinset v) ∧
      (∀ u ∈ G.neighborFinset v, u ≠ s → u ∈ hmyA G q δ ∧
        (G.neighborFinset u ∩ G.neighborFinset v).card = 1) := by
  have hv_V1 : v ∈ hmyV1 G q := (mem_filter.mp hv).1
  have hv_disj : Disjoint (G.neighborFinset v) (hmyB G q δ) := (mem_filter.mp hv).2
  have hN_nB : ∀ u ∈ G.neighborFinset v, u ∉ hmyB G q δ := fun u hu huB =>
    Finset.disjoint_left.mp hv_disj hu huB
  have hv_A : v ∈ hmyA G q δ := by
    have hv_Sq1 : v ∈ hmySq1 G q := (mem_filter.mp hv_V1).1
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp hv_Sq1).2
    have hSq1 : (G.neighborFinset v ∩ hmySq1 G q).card = q := (mem_filter.mp hv_V1).2.1
    have hdisj_SS : Disjoint (G.neighborFinset v ∩ hmyS G q) (G.neighborFinset v ∩ hmySq1 G q) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (mem_filter.mp (mem_inter.mp h1).2).2
      have := (mem_filter.mp (mem_inter.mp h2).2).2
      omega
    have hS_le1 : (G.neighborFinset v ∩ hmyS G q).card ≤ 1 := by
      have hcard := Finset.card_le_card (Finset.union_subset
        (Finset.inter_subset_left : G.neighborFinset v ∩ hmyS G q ⊆ G.neighborFinset v)
        (Finset.inter_subset_left : G.neighborFinset v ∩ hmySq1 G q ⊆ G.neighborFinset v))
      rw [Finset.card_union_of_disjoint hdisj_SS, hSq1,
        card_neighborFinset_eq_degree, hv_deg] at hcard
      omega
    have hv_nB : v ∉ hmyB G q δ := by
      intro hvB
      have hge := (mem_filter.mp hvB).2
      have hle_q : ((G.neighborFinset v ∩ hmyS G q).card : ℚ) ≤ 1 := by exact_mod_cast hS_le1
      linarith
    exact mem_sdiff.mpr ⟨hv_Sq1, hv_nB⟩
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv_V1).1).2
  have hv_Sq1 : (G.neighborFinset v ∩ hmySq1 G q).card = q := (mem_filter.mp hv_V1).2.1
  have hv_Sq : (G.neighborFinset v ∩ hmySq G q).card = 1 := (mem_filter.mp hv_V1).2.2
  have hunion : (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) =
      G.neighborFinset v := by
    have hdisj : Disjoint (G.neighborFinset v ∩ hmySq1 G q) (G.neighborFinset v ∩ hmySq G q) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (mem_filter.mp (mem_inter.mp h1).2).2
      have := (mem_filter.mp (mem_inter.mp h2).2).2
      omega
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) ?_
    rw [Finset.card_union_of_disjoint hdisj, hv_Sq1, hv_Sq,
      card_neighborFinset_eq_degree, hv_deg]
  obtain ⟨⟨w, hw_mem, hw_iso, hw_match⟩, _, _⟩ := hmy_claim_5_3 hq_even hq1 hV G hfree hv_V1
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hv_Sq
  have hs_mem : s ∈ G.neighborFinset v ∩ hmySq G q := by rw [hs_eq]; simp
  have hws : w = s := by
    by_contra hne
    have hw_union : w ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
      rw [hunion]; exact hw_mem
    have hw_Sq1 : w ∈ hmySq1 G q := by
      rcases mem_union.mp hw_union with h1 | h2
      · exact (mem_inter.mp h1).2
      · exfalso; rw [hs_eq, mem_singleton] at h2; exact hne h2
    have hw_A : w ∈ hmyA G q δ := mem_sdiff.mpr ⟨hw_Sq1, hN_nB w hw_mem⟩
    have hvN_R : G.neighborFinset v ∈ hmyR G q δ := mem_image.mpr ⟨v, hv_A, rfl⟩
    have hwN_R : G.neighborFinset w ∈ hmyR G q δ := mem_image.mpr ⟨w, hw_A, rfl⟩
    have hneN : G.neighborFinset v ≠ G.neighborFinset w := by
      intro heq
      have : w ∈ G.neighborFinset w := heq ▸ hw_mem
      exact G.notMem_neighborFinset_self w this
    have h1 := hR.2 _ hvN_R _ hwN_R hneN
    have hdisj := hw_iso w hw_mem rfl
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [Finset.inter_comm, hdisj, Finset.card_empty] at h1
    omega
  subst hws
  refine ⟨w, hs_mem, hw_iso w hw_mem rfl, fun u hu hne => ⟨?_, hw_match u hu hne⟩⟩
  have hu_union : u ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
    rw [hunion]; exact hu
  have hu_Sq1 : u ∈ hmySq1 G q := by
    rcases mem_union.mp hu_union with h1 | h2
    · exact (mem_inter.mp h1).2
    · exfalso; rw [hs_eq, mem_singleton] at h2; exact hne h2
  exact mem_sdiff.mpr ⟨hu_Sq1, hN_nB u hu⟩

/-- HMY Claim 5.7: properties and size lower bound for `L`. -/
lemma hmy_claim_5_7 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 1 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ)) :
    Disjoint (hmyR G q δ) (hmyL G q δ) ∧
    (∀ f ∈ hmyL G q δ, f.card = q + 1 ∧
      ∃ (hs : Fin q → Finset V) (u : V),
        (∀ i, hs i ∈ hmyR G q δ) ∧ f ∪ Finset.univ.biUnion hs = Finset.univ ∧
        u ∈ f ∧ (∀ i, u ∈ hs i) ∧ (∀ x, x ∈ f → (∀ i, x ∈ hs i) → x = u)) ∧
    (((hmyV1star G q δ).card : ℚ) ≤ (q : ℚ) * ((hmyL G q δ).card : ℚ)) := by
  have hq1 : 1 ≤ q := by omega
  have hdisj_RL : Disjoint (hmyR G q δ) (hmyL G q δ) := by
    rw [Finset.disjoint_left]
    intro f hfR hfL
    rcases mem_image.mp hfR with ⟨x, hxA, rfl⟩
    rcases mem_image.mp hfL with ⟨s, hs, hEq⟩
    have hs_deg : G.degree s = q := (mem_filter.mp (mem_filter.mp hs).1).2
    have hx_deg : G.degree x = q + 1 := (mem_filter.mp (mem_sdiff.mp hxA).1).2
    have hxs : x ≠ s := fun h => by rw [h] at hx_deg; omega
    have hs_in_Nx : s ∈ G.neighborFinset x := by
      rw [← hEq]; exact mem_insert_self s _
    have hx_in_Ns : x ∈ G.neighborFinset s :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hs_in_Nx).symm
    have hsub : (G.neighborFinset s).erase x ⊆ G.neighborFinset x ∩ G.neighborFinset s := by
      intro z hz
      have hzs : z ∈ G.neighborFinset s := mem_of_mem_erase hz
      have hzx : z ∈ G.neighborFinset x := by
        rw [← hEq]; exact mem_insert_of_mem hzs
      exact mem_inter.mpr ⟨hzx, hzs⟩
    have hcard : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset s).card := by
      calc 2 ≤ q - 1 := by omega
        _ = ((G.neighborFinset s).erase x).card := by
            rw [card_erase_of_mem hx_in_Ns, card_neighborFinset_eq_degree, hs_deg]
        _ ≤ (G.neighborFinset x ∩ G.neighborFinset s).card := Finset.card_le_card hsub
    have := hfree x s hxs
    omega
  have hcover_L : ∀ f ∈ hmyL G q δ, f.card = q + 1 ∧
      ∃ (hs : Fin q → Finset V) (u : V),
        (∀ i, hs i ∈ hmyR G q δ) ∧ f ∪ Finset.univ.biUnion hs = Finset.univ ∧
        u ∈ f ∧ (∀ i, u ∈ hs i) ∧ (∀ x, x ∈ f → (∀ i, x ∈ hs i) → x = u) := by
    intro f hfL
    rcases mem_image.mp hfL with ⟨s, hs, rfl⟩
    have hs_deg : G.degree s = q := (mem_filter.mp (mem_filter.mp hs).1).2
    rcases (mem_filter.mp hs).2 with ⟨v, hv_star, hv_adj⟩
    have hsn : s ∉ G.neighborFinset s := G.notMem_neighborFinset_self s
    have hf_card : (insert s (G.neighborFinset s)).card = q + 1 := by
      rw [Finset.card_insert_of_notMem hsn, card_neighborFinset_eq_degree, hs_deg]
    obtain ⟨s', hs'_inter, hs'_disj, hs'_rest⟩ :=
      hmy_V1star_isolated hq_even hq1 hV hδq G hfree hR hv_star
    have hs_eq_s' : s = s' := by
      have hv_V1 : v ∈ hmyV1 G q := (mem_filter.mp hv_star).1
      have hv_Sq : (G.neighborFinset v ∩ hmySq G q).card = 1 := (mem_filter.mp hv_V1).2.2
      have hs_in : s ∈ G.neighborFinset v ∩ hmySq G q :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv_adj, (mem_filter.mp hs).1⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hv_Sq
      have h1 : s = z := by
        have : s ∈ ({z} : Finset V) := hz ▸ hs_in; exact mem_singleton.mp this
      have h2 : s' = z := by
        have : s' ∈ ({z} : Finset V) := hz ▸ hs'_inter; exact mem_singleton.mp this
      rw [h1, h2]
    subst hs_eq_s'
    -- Enumerate N(v) \ {s} (which has cardinality q)
    have hv_deg : G.degree v = q + 1 :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hv_star).1).1).2
    have hs_mem_v : s ∈ G.neighborFinset v := (mem_inter.mp hs'_inter).1
    have hNvs_card : ((G.neighborFinset v).erase s).card = q := by
      rw [card_erase_of_mem hs_mem_v, card_neighborFinset_eq_degree, hv_deg]
      omega
    let e := ((G.neighborFinset v).erase s).equivFin
    let g : Fin q → V := fun i => (e.symm (Fin.cast hNvs_card.symm i)).1
    have hg_mem : ∀ i, g i ∈ (G.neighborFinset v).erase s := fun i =>
      (e.symm (Fin.cast hNvs_card.symm i)).2
    have hg_inj : Function.Injective g := by
      intro i j hij
      have h1 : (e.symm (Fin.cast hNvs_card.symm i)) = (e.symm (Fin.cast hNvs_card.symm j)) :=
        Subtype.ext hij
      have h2 := e.symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    let hs_fam : Fin q → Finset V := fun i => G.neighborFinset (g i)
    refine ⟨hf_card, hs_fam, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hgi_mem := mem_of_mem_erase (hg_mem i)
      have hgi_ne := (mem_erase.mp (hg_mem i)).1
      exact mem_image.mpr ⟨g i, (hs'_rest (g i) hgi_mem hgi_ne).1, rfl⟩
    · have hpart := (hmy_claim_5_3 hq_even hq1 hV G hfree (mem_filter.mp hv_star).1).2.2
      ext x
      simp only [mem_union, mem_insert, mem_biUnion, mem_univ, iff_true, true_and]
      by_cases hx_Nv : x ∈ insert v (G.neighborFinset v)
      · rcases mem_insert.mp hx_Nv with rfl | hx_v
        · right; exact ⟨⟨0, hq1⟩, (mem_neighborFinset _ _ _).mpr
            ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (hg_mem ⟨0, hq1⟩))).symm⟩
        · by_cases hxs : x = s
          · subst hxs; left; left; rfl
          · have hpair := (hs'_rest x hx_v hxs).2
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hpair
            have hym : y ∈ G.neighborFinset x ∩ G.neighborFinset v := by rw [hy]; simp
            have hy_mem : y ∈ G.neighborFinset v := (mem_inter.mp hym).2
            have hy_ne_s : y ≠ s := by
              rintro rfl
              exact Finset.disjoint_left.mp hs'_disj
                ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                  hym).1).symm) hx_v
            have hy_er : y ∈ (G.neighborFinset v).erase s := mem_erase.mpr ⟨hy_ne_s, hy_mem⟩
            let j : Fin q := Fin.cast hNvs_card (e ⟨y, hy_er⟩)
            have hgj : g j = y := by dsimp [g, j]; simp
            right
            refine ⟨j, ?_⟩
            dsimp only [hs_fam]
            rw [hgj]
            exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
              hym).1).symm
      · have hx_rest : x ∈ Finset.univ \ insert v (G.neighborFinset v) :=
          mem_sdiff.mpr ⟨mem_univ x, hx_Nv⟩
        rw [← hpart] at hx_rest
        rcases mem_biUnion.mp hx_rest with ⟨u, hu_mem, hxu⟩
        by_cases hus : u = s
        · subst hus; left; right; exact (mem_sdiff.mp hxu).1
        · have hu_er : u ∈ (G.neighborFinset v).erase s := mem_erase.mpr ⟨hus, hu_mem⟩
          let j : Fin q := Fin.cast hNvs_card (e ⟨u, hu_er⟩)
          have hgj : g j = u := by dsimp [g, j]; simp
          right; refine ⟨j, ?_⟩; dsimp only [hs_fam]; rw [hgj]; exact (mem_sdiff.mp hxu).1
    · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
      hs_mem_v).symm)
    · intro i
      exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (hg_mem
        i))).symm
    · intro x hxf hx_all
      by_contra hxv
      have hq2 : 2 ≤ q := by omega
      have hx0 := hx_all ⟨0, hq1⟩
      have hx1 := hx_all ⟨1, hq2⟩
      have hg01 : g ⟨0, hq1⟩ ≠ g ⟨1, hq2⟩ := fun h => by
        have := hg_inj h; simp at this
      have hv12 : v ∈ G.neighborFinset (g ⟨0, hq1⟩) ∩ G.neighborFinset (g ⟨1, hq2⟩) :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (hg_mem ⟨0, hq1⟩))).symm,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (hg_mem
            ⟨1, hq2⟩))).symm⟩
      have hx12 : x ∈ G.neighborFinset (g ⟨0, hq1⟩) ∩ G.neighborFinset (g ⟨1, hq2⟩) :=
        mem_inter.mpr ⟨hx0, hx1⟩
      have := Finset.one_lt_card.mpr ⟨v, hv12, x, hx12, Ne.symm hxv⟩
      have := hfree (g ⟨0, hq1⟩) (g ⟨1, hq2⟩) hg01
      omega
  -- Size lower bound: every v ∈ V₁^* has a neighbor s ∈ S_q with N[s] ∈ L
  let S_L := (hmySq G q).filter fun u => ∃ v ∈ hmyV1star G q δ, G.Adj v u
  have hL_inj : Set.InjOn (fun u => insert u (G.neighborFinset u)) (S_L : Set V) := by
    intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    by_contra hne
    have hu1_in : u1 ∈ insert u2 (G.neighborFinset u2) := by rw [← heq]; exact mem_insert_self u1 _
    have hu1_N2 : u1 ∈ G.neighborFinset u2 := by
      rcases mem_insert.mp hu1_in with rfl | h
      · exact absurd rfl hne
      · exact h
    have hsub : (G.neighborFinset u1).erase u2 ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
      intro z hz
      have hzin : z ∈ insert u2 (G.neighborFinset u2) := by
        rw [← heq]; exact mem_insert_of_mem (mem_of_mem_erase hz)
      have hzn2 : z ≠ u2 := (mem_erase.mp hz).1
      rcases mem_insert.mp hzin with rfl | hzN2
      · exact absurd rfl hzn2
      · exact mem_inter.mpr ⟨mem_of_mem_erase hz, hzN2⟩
    have hu1_deg : G.degree u1 = q := (mem_filter.mp (mem_filter.mp hu1).1).2
    have hu2_in_N1 : u2 ∈ G.neighborFinset u1 :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu1_N2).symm
    have hcard : 2 ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := by
      calc 2 ≤ q - 1 := by omega
        _ = ((G.neighborFinset u1).erase u2).card := by
            rw [card_erase_of_mem hu2_in_N1, card_neighborFinset_eq_degree, hu1_deg]
        _ ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := Finset.card_le_card hsub
    have := hfree u1 u2 hne
    omega
  have hL_card : (hmyL G q δ).card = S_L.card := Finset.card_image_of_injOn hL_inj
  have hV1_sub : hmyV1star G q δ ⊆ S_L.biUnion (fun s => G.neighborFinset s) := by
    intro v hv
    obtain ⟨s, hs_inter, _⟩ := hmy_V1star_isolated hq_even hq1 hV hδq G hfree hR hv
    have hs_mem : s ∈ S_L := mem_filter.mpr ⟨(mem_inter.mp hs_inter).2, v, hv,
      (mem_neighborFinset _ _ _).mp (mem_inter.mp hs_inter).1⟩
    exact mem_biUnion.mpr ⟨s, hs_mem,
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hs_inter).1).symm⟩
  have hV1_le : (hmyV1star G q δ).card ≤ q * S_L.card := by
    calc (hmyV1star G q δ).card
        ≤ (S_L.biUnion (fun s => G.neighborFinset s)).card := Finset.card_le_card hV1_sub
      _ ≤ ∑ s ∈ S_L, (G.neighborFinset s).card := Finset.card_biUnion_le
      _ = ∑ _s ∈ S_L, q := Finset.sum_congr rfl fun s hs => by
            rw [card_neighborFinset_eq_degree, (mem_filter.mp (mem_filter.mp hs).1).2]
      _ = q * S_L.card := by simp [mul_comm]
  rw [← hL_card] at hV1_le
  refine ⟨hdisj_RL, hcover_L, ?_⟩
  exact_mod_cast hV1_le

/-- HMY Claim 5.8: `R ∪ L` is a 1-intersecting `(q + 1)`-hypergraph. -/
lemma hmy_claim_5_8 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 1 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ)) :
    OneIntersecting q (hmyR G q δ ∪ hmyL G q δ) := by
  have h57 := hmy_claim_5_7 hq_even hq4 hV hδq G hfree hR
  exact hmy_lemma_2_5 (by omega) hV hR
    (fun f hf => (h57.2.1 f hf).1) (fun f hf => (h57.2.1 f hf).2)

end HmySection5_1

end Erdos60Ws45
