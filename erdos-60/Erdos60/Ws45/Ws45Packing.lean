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
public import Erdos60.Ws45.Ws45Packing1

/-!
# Open Packing and Matrix Completion for Erdős Problem 60 Disproof (WS45)

Formalizes Sections 7–8 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`):
- Common `M`-neighbor bound for positive-codegree low vertices,
- Lemma 7.1 (`exists_nonlight_low`): existence of a nonlight low vertex for large `q`,
- Lemma 7.2 (`exists_maximal_packing`): maximal zero-codegree packing `T ⊆ S` of size
  `p = q - O(1) ≤ q` consisting of nonlight lows,
- Proposition 8.1 (`exists_matrix_completion`): full packing `p = q`, `T` and `X` independent,
  all lows unit, no highs, no triangles on `X`, and the matrix completion `MatrixCompletionData`.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset
open scoped Matrix

section Lemma7_2

private lemma sum_filter_card_sq {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℚ) ^ 2 =
      ∑ t1 ∈ s, ∑ t2 ∈ s, (if P t1 then (1 : ℚ) else 0) * (if P t2 then (1 : ℚ) else 0) := by
  rw [sq ((s.filter P).card : ℚ), ← Finset.sum_boole (s := s) (p := P)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t1 _ => by rw [Finset.mul_sum]

private lemma sum_sum_sum_comm {α β : Type*} (T : Finset α) (U : Finset β)
    (f : α → α → β → ℚ) :
    ∑ t1 ∈ T, ∑ t2 ∈ T, ∑ w ∈ U, f t1 t2 w =
      ∑ w ∈ U, ∑ t1 ∈ T, ∑ t2 ∈ T, f t1 t2 w := by
  rw [Finset.sum_congr rfl fun t1 _ => Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma hterm2_bound (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hq10_nat : 10 < S.q i) (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_zc : IsZeroCodegSet (S.G i) T) :
    ∑ t1 ∈ T, ∑ t2 ∈ T, (adjMatrix ℚ (S.G i) * Z0Mat (S.G i) * adjMatrix ℚ (S.G i)) t1 t2 ≤
      (9 + (B.C : ℚ)) * (S.q i : ℚ) ^ 2 := by
  let G := S.G i
  let q := S.q i
  let A : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℚ := adjMatrix ℚ G
  have heq : ∑ t1 ∈ T, ∑ t2 ∈ T, (A * Z0Mat G * A) t1 t2 =
      ∑ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2),
        ((G.neighborFinset u ∩ T).card : ℚ) *
          ((G.neighborFinset v ∩ T).card : ℚ) * Z0Mat G u v := by
    have h1 : ∀ t1 t2 : Fin (q ^ 2 + q + 2), (A * Z0Mat G * A) t1 t2 =
        ∑ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2),
          A t1 u * A t2 v * Z0Mat G u v := fun t1 t2 => by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, A, SimpleGraph.adjMatrix_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [G.adj_comm]
    simp_rw [h1]
    rw [sum_sum_sum_comm T Finset.univ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_sum_sum_comm T Finset.univ]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hAu : (∑ t1 ∈ T, A t1 u) = ((G.neighborFinset u ∩ T).card : ℚ) := by
      simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
      congr 2; ext t1
      simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        G.adj_comm, and_comm]
    have hAv : (∑ t2 ∈ T, A t2 v) = ((G.neighborFinset v ∩ T).card : ℚ) := by
      simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
      congr 2; ext t2
      simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        G.adj_comm, and_comm]
    calc ∑ t1 ∈ T, ∑ t2 ∈ T, A t1 u * A t2 v * Z0Mat G u v
        = ∑ t1 ∈ T, (A t1 u * (∑ t2 ∈ T, A t2 v)) * Z0Mat G u v := by
          refine Finset.sum_congr rfl fun t1 _ => by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (∑ t1 ∈ T, A t1 u) * (∑ t2 ∈ T, A t2 v) * Z0Mat G u v := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ((G.neighborFinset u ∩ T).card : ℚ) *
            ((G.neighborFinset v ∩ T).card : ℚ) * Z0Mat G u v := by rw [hAu, hAv]
  rw [heq]
  have hle_Z0 : ∑ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2),
      ((G.neighborFinset u ∩ T).card : ℚ) *
        ((G.neighborFinset v ∩ T).card : ℚ) * Z0Mat G u v ≤
      ∑ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2), Z0Mat G u v := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hu1 : ((G.neighborFinset u ∩ T).card : ℚ) ≤ 1 :=
      by exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc u
    have hv1 : ((G.neighborFinset v ∩ T).card : ℚ) ≤ 1 :=
      by exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc v
    have hprod : ((G.neighborFinset u ∩ T).card : ℚ) *
        ((G.neighborFinset v ∩ T).card : ℚ) ≤ 1 := by
      have hu0 : (0 : ℚ) ≤ ((G.neighborFinset u ∩ T).card : ℚ) := Nat.cast_nonneg _
      have hv0 : (0 : ℚ) ≤ ((G.neighborFinset v ∩ T).card : ℚ) := Nat.cast_nonneg _
      nlinarith
    exact mul_le_of_le_one_left (Z0Mat_nonneg G u v) hprod
  have hsum_Z0 : ∑ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2), Z0Mat G u v =
      (q ^ 2 + q + 2 : ℚ) + (q : ℚ) * (∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ)) +
        ∑ u : Fin (q ^ 2 + q + 2), (cf G q u : ℚ) := by
    have hrow : ∀ u : Fin (q ^ 2 + q + 2), ∑ v : Fin (q ^ 2 + q + 2), Z0Mat G u v =
        1 + (q : ℚ) * (deficiency G q u : ℚ) + (cf G q u : ℚ) :=
      fun u => Z0Mat_row_sum G (S.ext i).c4free q (Fintype.card_fin _) u
    simp_rw [hrow, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    push_cast; ring
  have hdef_sum : ∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ) ≤ 2 * (q : ℚ) + 2 := by
    have h1 := sum_deficiency_eq (S.ext i)
    have h1q : ∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ) =
        2 * (q : ℚ) + 2 - 2 * (S.a i : ℚ) := by exact_mod_cast h1
    linarith [(Nat.cast_nonneg (S.a i) : (0 : ℚ) ≤ (S.a i : ℚ))]
  have hcf_sum : ∑ u : Fin (q ^ 2 + q + 2), (cf G q u : ℚ) ≤
      (q : ℚ) * (2 * (q : ℚ) + (B.C : ℚ)) := by
    have h1 : ∑ u : Fin (q ^ 2 + q + 2), (cf G q u : ℚ) ≤
        ∑ u : Fin (q ^ 2 + q + 2), (cfPos G q u : ℚ) :=
      Finset.sum_le_sum fun u _ => by exact_mod_cast pk_cf_le_cfPos G q u
    have h2 : ∑ u : Fin (q ^ 2 + q + 2), cfPos G q u =
        ∑ w : Fin (q ^ 2 + q + 2), G.degree w * (deficiency G q w).toNat := by
      unfold cfPos
      have hswap : ∑ u : Fin (q ^ 2 + q + 2), ∑ w ∈ G.neighborFinset u, (deficiency G q w).toNat =
          ∑ u : Fin (q ^ 2 + q + 2), ∑ w : Fin (q ^ 2 + q + 2),
            if G.Adj u w then (deficiency G q w).toNat else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.univ_inter (G.neighborFinset u), ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.mem_neighborFinset]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h3 : ∑ u : Fin (q ^ 2 + q + 2), (if G.Adj u w then (deficiency G q w).toNat else 0) =
          (G.neighborFinset w).card * (deficiency G q w).toNat := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rw [show (Finset.univ.filter fun u => G.Adj u w) = G.neighborFinset w by
          ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]]
      rw [h3, SimpleGraph.card_neighborFinset_eq_degree]
    have h3 : ∑ w : Fin (q ^ 2 + q + 2), G.degree w * (deficiency G q w).toNat ≤ q * Fpos G q := by
      unfold Fpos
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hpos : 0 < deficiency G q w
      · have hdw : G.degree w ≤ q := by unfold deficiency at hpos; omega
        exact Nat.mul_le_mul_right _ hdw
      · have h0 : (deficiency G q w).toNat = 0 := by omega
        simp [h0]
    have h4 : ∑ u : Fin (q ^ 2 + q + 2), (cfPos G q u : ℚ) ≤
        (q : ℚ) * (2 * (q : ℚ) + (B.C : ℚ)) := by
      have h5 : ∑ u : Fin (q ^ 2 + q + 2), cfPos G q u ≤ q * (2 * q + B.C) :=
        le_trans (h2 ▸ h3) (Nat.mul_le_mul_left q (B.hFpos_le i))
      rw [← Nat.cast_sum]
      exact_mod_cast h5
    exact le_trans h1 h4
  have hq10 : (10 : ℚ) < (q : ℚ) := by exact_mod_cast hq10_nat
  have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
  have hmul_def : (q : ℚ) * (∑ u : Fin (q ^ 2 + q + 2), (deficiency G q u : ℚ)) ≤
      (q : ℚ) * (2 * (q : ℚ) + 2) :=
    mul_le_mul_of_nonneg_left hdef_sum hq_nonneg
  have hq_le_q2 : (q : ℚ) ≤ (q : ℚ) ^ 2 := by
    have : (q : ℚ) * 1 ≤ (q : ℚ) * (q : ℚ) := mul_le_mul_of_nonneg_left (by linarith) hq_nonneg
    linarith [show (q : ℚ) ^ 2 = (q : ℚ) * (q : ℚ) by ring]
  have h1_le_q2 : (1 : ℚ) ≤ (q : ℚ) ^ 2 := by linarith
  have hBC_nonneg : (0 : ℚ) ≤ (B.C : ℚ) := Nat.cast_nonneg _
  have hBC_q : (B.C : ℚ) * (q : ℚ) ≤ (B.C : ℚ) * (q : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_left hq_le_q2 hBC_nonneg
  have h3q2 : 3 * (S.q i : ℚ) + 2 ≤ (S.q i : ℚ) ^ 2 := by nlinarith
  dsimp only [q] at *
  linarith only [hle_Z0, hsum_Z0, hmul_def, hdef_sum, hcf_sum, h3q2, hBC_q,
    show (S.q i : ℚ) * (2 * (S.q i : ℚ) + 2) = 2 * (S.q i : ℚ) ^ 2 + 2 * (S.q i : ℚ) by ring,
    show (S.q i : ℚ) * (2 * (S.q i : ℚ) + (B.C : ℚ)) =
      2 * (S.q i : ℚ) ^ 2 + (B.C : ℚ) * (S.q i : ℚ) by ring,
    show (9 + (B.C : ℚ)) * (S.q i : ℚ) ^ 2 =
      9 * (S.q i : ℚ) ^ 2 + (B.C : ℚ) * (S.q i : ℚ) ^ 2 by ring]

private lemma hterm3_bound (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hq10_nat : 10 < S.q i) (hCq_nat : B.C ≤ S.q i)
    (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i)) (hT_zc : IsZeroCodegSet (S.G i) T) :
    ∑ t ∈ T, ((cf (S.G i) (S.q i) t : ℚ) + ((S.G i).degree t : ℚ) ^ 2 -
        (S.q i : ℚ) * ((S.G i).degree t : ℚ)) ≤
      3 * (S.q i : ℚ) ^ 2 := by
  let G := S.G i
  let q := S.q i
  have hdisj : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 →
      Disjoint (G.neighborFinset t1) (G.neighborFinset t2) := fun t1 ht1 t2 ht2 hne => by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hcod := hT_zc t1 ht1 t2 ht2 hne
    have hw_mem : w ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 :=
      Finset.mem_inter.mpr ⟨hw1, hw2⟩
    have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨w, hw_mem⟩
    dsimp only [G] at hpos
    omega
  have h1 : ∀ t ∈ T, (cf G q t : ℚ) + (G.degree t : ℚ) ^ 2 - (q : ℚ) * (G.degree t : ℚ) ≤
      ∑ w ∈ G.neighborFinset t, ((deficiency G q w).toNat : ℚ) := by
    intro t ht
    have ht_low := hT_sub ht
    rw [lowSet, Finset.mem_filter] at ht_low
    have hdt : (G.degree t : ℚ) ≤ (q : ℚ) := by
      have hdt_nat : G.degree t ≤ q := by
        unfold deficiency at ht_low
        dsimp only [G, q] at ht_low ⊢
        omega
      exact_mod_cast hdt_nat
    have hdt0 : (0 : ℚ) ≤ (G.degree t : ℚ) := Nat.cast_nonneg _
    have hsq : (G.degree t : ℚ) ^ 2 - (q : ℚ) * (G.degree t : ℚ) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hdt) hdt0
      linarith [show (G.degree t : ℚ) ^ 2 - (q : ℚ) * (G.degree t : ℚ) =
        (G.degree t : ℚ) * ((G.degree t : ℚ) - (q : ℚ)) by ring]
    have hcf_le : (cf G q t : ℚ) ≤
        ∑ w ∈ G.neighborFinset t, ((deficiency G q w).toNat : ℚ) := by
      exact_mod_cast pk_cf_le_cfPos G q t
    linarith
  have h2 : ∑ t ∈ T, ∑ w ∈ G.neighborFinset t, ((deficiency G q w).toNat : ℚ) ≤
      (Fpos G q : ℚ) := by
    have hnat : ∑ t ∈ T, ∑ w ∈ G.neighborFinset t, (deficiency G q w).toNat ≤ Fpos G q := by
      rw [← Finset.sum_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 ht1 t2 ht2 hne)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simp only [← Nat.cast_sum]
    exact_mod_cast hnat
  have hF : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + (B.C : ℚ) := by exact_mod_cast B.hFpos_le i
  have hqC : (B.C : ℚ) ≤ (q : ℚ) := by exact_mod_cast hCq_nat
  have hq10 : (10 : ℚ) < (q : ℚ) := by exact_mod_cast hq10_nat
  have hsum1 := Finset.sum_le_sum h1
  have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
  have hq_le_q2 : (q : ℚ) ≤ (q : ℚ) ^ 2 := by
    have : (q : ℚ) * 1 ≤ (q : ℚ) * (q : ℚ) := mul_le_mul_of_nonneg_left (by linarith) hq_nonneg
    linarith [show (q : ℚ) ^ 2 = (q : ℚ) * (q : ℚ) by ring]
  linarith only [hsum1, h2, hF, hqC, hq_le_q2, hq10]

lemma exists_bounded_packing (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ (K_d K_out I0 : ℕ), ∀ i, I0 ≤ i →
      ∃ T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T ⊆ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ ∧
        IsZeroCodegSet (S.G i) T ∧
        T.card ≤ S.q i ∧
        S.q i + 2 - T.card ≤ K_d ∧
        (∀ w ∈ lowSet (S.G i) (S.q i) \ T,
          (T.filter fun t => codeg (S.G i) w t = 0).card ≤ K_out) := by
  obtain ⟨c, K_out, I_mp, hc_pos, hmp⟩ := exists_maximal_packing_set S B
  -- From (7.1): d * p^2 - 2 * p * B.C ≤ ...
  -- RHS ≤ (2q + B.C) * K_out^2 + B.C * q^2 + (q^2 + q + 2) * (B.C + 1)^2 +
  --       (q^2 + q + 2) + q*(2q + 2) + q*(2q + B.C) + (2q + B.C)
  -- For q ≥ max B.C 10, RHS ≤ K_rhs * q^2
  let K_rhs : ℕ := 3 * K_out ^ 2 + B.C + 3 * (B.C + 1) ^ 2 + 12 + B.C
  let K_d : ℕ := Nat.ceil (((K_rhs : ℚ) + 2 * (B.C : ℚ)) / (c ^ 2)) + 2
  let M : ℕ := max B.C 10
  refine ⟨K_d, K_out, max I_mp (M + 1), fun i hi => ?_⟩
  let G := S.G i
  let q := S.q i
  let V := Fin (q ^ 2 + q + 2)
  let Low := lowSet G q
  have hq_gt : M < q := by
    have hki : M + 1 < S.k i := by have := S.k_ge i; omega
    have hpow : S.k i < 4 ^ S.k i := Nat.lt_pow_self (by norm_num)
    change M < 4 ^ S.k i
    omega
  obtain ⟨T, hT_nl, hT_zc, hT_card_ge, hT_out⟩ := hmp i (le_trans (le_max_left _ _) hi)
  have hT_sub : T ⊆ Low := Finset.Subset.trans hT_nl Finset.sdiff_subset
  have hT_le_q : T.card ≤ q := packing_card_le_q S B i (by omega) hT_sub hT_zc
  refine ⟨T, hT_nl, hT_zc, hT_le_q, ?_, hT_out⟩
  let p : ℕ := T.card
  let d : ℕ := q + 2 - p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have : (0 : ℚ) < c * (q : ℚ) := by positivity
    linarith
  have hd_eq : (d : ℚ) = (q : ℚ) + 2 - (p : ℚ) := by
    have hpq : p ≤ q + 2 := by omega
    rw [Nat.cast_sub hpq]; push_cast; ring
  -- Sum (7.1) over t1 ∈ T, t2 ∈ T:
  -- Using A^2 * A^2 = A * A^2 * A on T × T
  let A := G.adjMatrix ℚ
  let D : Matrix V V ℚ := Matrix.diagonal fun u => (deficiency G q u : ℚ)
  let Y : Matrix V V ℚ := Z0Mat G + D
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  have hA2 : A * A = (q : ℚ) • 1 + J - Y := adjMatrix_sq_eq G (S.ext i).c4free q
  have hA2_TT : ∀ t1 ∈ T, ∀ t2 ∈ T, (A * A) t1 t2 =
      if t1 = t2 then (G.degree t1 : ℚ) else 0 := by
    intro t1 ht1 t2 ht2
    rw [hA2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Y, D, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h12 : t1 = t2
    · subst h12
      simp [Z0Mat, deficiency, J]
    · have hcod0 : codeg G t1 t2 = 0 := hT_zc t1 ht1 t2 ht2 h12
      simp [Matrix.one_apply_ne h12, Z0Mat, J, h12, hcod0]
  have hA2_T_out : ∀ t ∈ T, ∀ w ∉ T, (A * A) t w =
      1 - (if codeg G t w = 0 then (1 : ℚ) else 0) := by
    intro t ht w hw
    have htw : t ≠ w := fun h => hw (h ▸ ht)
    rw [hA2]
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne htw,
      J, Y, D, smul_eq_mul, Z0Mat, htw]
  have hFT_row : ∀ t ∈ T, (∑ w ∈ Finset.univ \ T,
      (if codeg G t w = 0 then (1 : ℚ) else 0)) =
      (d : ℚ) + (q : ℚ) * ((deficiency G q t : ℚ) - 1) + (cf G q t : ℚ) := by
    intro t ht
    have hZ0 := Z0Mat_row_sum G (S.ext i).c4free q (Fintype.card_fin _) t
    have hpart := sum_sdiff_add_sum_inter (Finset.univ : Finset V) T (fun w => Z0Mat G t w)
    rw [Finset.univ_inter] at hpart
    have hT_sum : ∑ w ∈ T, Z0Mat G t w = (p : ℚ) - 1 := by
      have hterm : ∀ w ∈ T, Z0Mat G t w = if w = t then (0 : ℚ) else 1 := fun w hw => by
        by_cases hwt : w = t
        · subst hwt; simp [Z0Mat]
        · have hcod : codeg G t w = 0 := hT_zc t ht w hw (Ne.symm hwt)
          simp [Z0Mat, hwt, Ne.symm hwt, hcod]
      rw [Finset.sum_congr rfl hterm]
      have hsub_t : {t} ⊆ T := Finset.singleton_subset_iff.mpr ht
      rw [← Finset.sum_sdiff hsub_t]
      have hsdiff : T \ {t} = T.erase t := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hsdiff]
      have h1 : ∑ x ∈ ({t} : Finset V), (if x = t then (0 : ℚ) else 1) = 0 := by simp
      have h2 : ∑ x ∈ T.erase t, (if x = t then (0 : ℚ) else 1) = (T.erase t).card := by
        rw [Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)]
        simp
      rw [h1, h2, add_zero, Finset.card_erase_of_mem ht, Nat.cast_sub (Finset.card_pos.mpr ⟨t, ht⟩)]
      change (p : ℚ) - 1 = (p : ℚ) - 1
      ring
    have hout_eq : ∑ w ∈ Finset.univ \ T, Z0Mat G t w =
        ∑ w ∈ Finset.univ \ T, (if codeg G t w = 0 then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have htw : t ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ ht)
      simp [Z0Mat, htw]
    rw [← hout_eq]
    linarith [hd_eq]
  have hLHS_eq : ∀ t1 ∈ T, ∀ t2 ∈ T, ((A * A) * (A * A)) t1 t2 =
      (if t1 = t2 then (G.degree t1 : ℚ) ^ 2 else 0) +
      ((q : ℚ) ^ 2 + (d : ℚ)) -
      ((d : ℚ) + (q : ℚ) * ((deficiency G q t1 : ℚ) - 1) + (cf G q t1 : ℚ)) -
      ((d : ℚ) + (q : ℚ) * ((deficiency G q t2 : ℚ) - 1) + (cf G q t2 : ℚ)) +
      ∑ w ∈ Finset.univ \ T,
        (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
          (if codeg G t2 w = 0 then (1 : ℚ) else 0) := by
    intro t1 ht1 t2 ht2
    rw [Matrix.mul_apply, ← sum_sdiff_add_sum_inter Finset.univ T
      (fun w => (A * A) t1 w * (A * A) w t2)]
    rw [Finset.univ_inter]
    have hT_part : ∑ w ∈ T, (A * A) t1 w * (A * A) w t2 =
        if t1 = t2 then (G.degree t1 : ℚ) ^ 2 else 0 := by
      have hterm : ∀ w ∈ T, (A * A) t1 w * (A * A) w t2 =
          if w = t1 ∧ t1 = t2 then (G.degree t1 : ℚ) ^ 2 else 0 := fun w hw => by
        rw [hA2_TT t1 ht1 w hw, hA2_TT w hw t2 ht2]
        by_cases h1 : t1 = w <;> by_cases h2 : w = t2
        · subst h1; subst h2; simp [sq]
        · subst h1; simp [h2]
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, Ne.symm h1]
      rw [Finset.sum_congr rfl hterm]
      by_cases h12 : t1 = t2
      · subst h12; simp [ht1]
      · simp [h12]
    have hout_part : ∑ w ∈ Finset.univ \ T, (A * A) t1 w * (A * A) w t2 =
        ((q : ℚ) ^ 2 + (d : ℚ)) -
        ((d : ℚ) + (q : ℚ) * ((deficiency G q t1 : ℚ) - 1) + (cf G q t1 : ℚ)) -
        ((d : ℚ) + (q : ℚ) * ((deficiency G q t2 : ℚ) - 1) + (cf G q t2 : ℚ)) +
        ∑ w ∈ Finset.univ \ T,
          (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
            (if codeg G t2 w = 0 then (1 : ℚ) else 0) := by
      have hsym_A2 : ∀ w, (A * A) w t2 = (A * A) t2 w := fun w => by
        simp only [Matrix.mul_apply, A, SimpleGraph.adjMatrix_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [G.adj_comm, mul_comm]
      have hterm : ∀ w ∈ Finset.univ \ T, (A * A) t1 w * (A * A) w t2 =
          1 - (if codeg G t1 w = 0 then (1 : ℚ) else 0) -
            (if codeg G t2 w = 0 then (1 : ℚ) else 0) +
            (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
              (if codeg G t2 w = 0 then (1 : ℚ) else 0) := fun w hw => by
        have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
        rw [hsym_A2 w, hA2_T_out t1 ht1 w hwT, hA2_T_out t2 ht2 w hwT]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hFT_row t1 ht1, hFT_row t2 ht2]
      have hcard_out : ((Finset.univ \ T).card : ℚ) = (q : ℚ) ^ 2 + (d : ℚ) := by
        have h1 : (Finset.univ \ T).card = q ^ 2 + q + 2 - p := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
            Fintype.card_fin]
        have hp_le : p ≤ q ^ 2 + q + 2 := by omega
        rw [h1, Nat.cast_sub hp_le]
        push_cast
        linarith [hd_eq]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_out]
    rw [hT_part, hout_part]
    ring
  have hRHS_eq : ∀ t1 ∈ T, ∀ t2 ∈ T, (A * (A * A) * A) t1 t2 =
      (q : ℚ) * (if t1 = t2 then (G.degree t1 : ℚ) else 0) +
      ((q : ℚ) - ((deficiency G q t1 : ℚ) - 1)) *
        ((q : ℚ) - ((deficiency G q t2 : ℚ) - 1)) -
      (A * Z0Mat G * A) t1 t2 -
      (if t1 = t2 then (cf G q t1 : ℚ) else 0) := by
    intro t1 ht1 t2 ht2
    conv_lhs => rw [hA2]
    have hmul : A * ((q : ℚ) • 1 + J - Y) * A =
        (q : ℚ) • (A * A) + A * J * A - A * Z0Mat G * A - A * D * A := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
      abel
    rw [hmul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hA2_TT t1 ht1 t2 ht2]
    have hAJA : (A * J * A) t1 t2 =
        ((q : ℚ) - ((deficiency G q t1 : ℚ) - 1)) *
          ((q : ℚ) - ((deficiency G q t2 : ℚ) - 1)) := by
      have hdeg : ∀ t : V, (G.degree t : ℚ) = (q : ℚ) - ((deficiency G q t : ℚ) - 1) := fun t => by
        simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
      have hJA : ∀ w : V, (J * A) w t2 = (G.degree t2 : ℚ) := fun w => by
        simp only [J, A, Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, one_mul,
          Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext u; simp [G.adj_comm]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hJA, ← Finset.sum_mul]
      have hAv : ∑ w : V, A t1 w = (G.degree t1 : ℚ) := by
        simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext w; simp
      rw [hAv, hdeg t1, hdeg t2]
    have hADA : (A * D * A) t1 t2 = if t1 = t2 then (cf G q t1 : ℚ) else 0 := by
      rw [Matrix.mul_assoc]
      simp only [A, D, Matrix.mul_apply, SimpleGraph.adjMatrix_apply,
        Matrix.diagonal_apply]
      have hterm : ∀ w : V, (if G.Adj t1 w then (1 : ℚ) else 0) *
          ∑ x : V, (if w = x then (deficiency G q w : ℚ) else 0) *
            (if G.Adj x t2 then 1 else 0) =
          if G.Adj t1 w ∧ G.Adj w t2 then (deficiency G q w : ℚ) else 0 := fun w => by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases h1 : G.Adj t1 w <;> by_cases h2 : G.Adj w t2 <;> simp [h1, h2]
      simp_rw [hterm]
      by_cases h12 : t1 = t2
      · subst h12
        rw [ite_eq_left rfl]
        unfold cf
        rw [Int.cast_sum]
        have h1 : ∀ w : V, (if G.Adj t1 w ∧ G.Adj w t1 then (deficiency G q w : ℚ) else 0) =
            if w ∈ G.neighborFinset t1 then (deficiency G q w : ℚ) else 0 := fun w => by
          simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      · rw [ite_eq_right h12]
        have hcod0 := hT_zc t1 ht1 t2 ht2 h12
        have h0 : ∀ w : Fin (q ^ 2 + q + 2), ¬ (G.Adj t1 w ∧ G.Adj w t2) := fun w ⟨h1, h2⟩ => by
          have hw_mem : w ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨h1, h2.symm⟩
          have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨w, hw_mem⟩
          dsimp only [G] at hpos
          omega
        simp [h0]
    rw [hAJA, hADA]
  have h71_entry : ∀ t1 ∈ T, ∀ t2 ∈ T,
      (d : ℚ) + ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) +
        (cf G q t1 : ℚ) + (cf G q t2 : ℚ) =
      (∑ w ∈ Finset.univ \ T,
        (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
          (if codeg G t2 w = 0 then (1 : ℚ) else 0)) +
      (A * Z0Mat G * A) t1 t2 +
      (if t1 = t2 then (cf G q t1 : ℚ) + (G.degree t1 : ℚ) ^ 2 - (q : ℚ) * (G.degree t1 : ℚ)
        else 0) := by
    intro t1 ht1 t2 ht2
    have hsq : ((A * A) * (A * A)) t1 t2 = (A * (A * A) * A) t1 t2 := by
      simp only [Matrix.mul_assoc]
    rw [hLHS_eq t1 ht1 t2 ht2, hRHS_eq t1 ht1 t2 ht2] at hsq
    by_cases h12 : t1 = t2
    · subst h12; simp only [↓reduceIte] at hsq ⊢; linarith
    · simp only [ite_eq_right h12] at hsq ⊢; linarith
  -- Sum over t1 ∈ T, t2 ∈ T
  have hsum_71 : ∑ t1 ∈ T, ∑ t2 ∈ T,
      ((d : ℚ) + ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) +
        (cf G q t1 : ℚ) + (cf G q t2 : ℚ)) =
      ∑ t1 ∈ T, ∑ t2 ∈ T,
        ((∑ w ∈ Finset.univ \ T,
          (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
            (if codeg G t2 w = 0 then (1 : ℚ) else 0)) +
        (A * Z0Mat G * A) t1 t2 +
        (if t1 = t2 then (cf G q t1 : ℚ) + (G.degree t1 : ℚ) ^ 2 - (q : ℚ) * (G.degree t1 : ℚ)
          else 0)) :=
    Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => h71_entry t1 ht1 t2 ht2
  -- Lower bound LHS
  have hLHS_ge : (d : ℚ) * (p : ℚ) ^ 2 - 2 * (p : ℚ) * (B.C : ℚ) ≤
      ∑ t1 ∈ T, ∑ t2 ∈ T,
        ((d : ℚ) + ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) +
          (cf G q t1 : ℚ) + (cf G q t2 : ℚ)) := by
    have hg_sq : 0 ≤ ∑ t1 ∈ T, ∑ t2 ∈ T,
        ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) := by
      have heq : ∑ t1 ∈ T, ∑ t2 ∈ T,
          ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) =
          (∑ t ∈ T, ((deficiency G q t : ℚ) - 1)) ^ 2 := by
        rw [sq (∑ t ∈ T, ((deficiency G q t : ℚ) - 1)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun t1 _ => by rw [Finset.mul_sum]
      rw [heq]; exact sq_nonneg _
    have hcf_ge : -((B.C : ℚ)) ≤ ∑ t ∈ T, (cf G q t : ℚ) := by
      have hdisj : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 →
          Disjoint (G.neighborFinset t1) (G.neighborFinset t2) := fun t1 ht1 t2 ht2 hne => by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hcod := hT_zc t1 ht1 t2 ht2 hne
        have hw_mem : w ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 :=
          Finset.mem_inter.mpr ⟨hw1, hw2⟩
        have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨w, hw_mem⟩
        dsimp only [G] at hpos
        omega
      have hsum_high : ∑ t ∈ T, (G.neighborFinset t ∩ highSet G q).card ≤ (highSet G q).card := by
        rw [← Finset.card_biUnion (fun t1 ht1 t2 ht2 hne =>
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
            (hdisj t1 ht1 t2 ht2 hne))]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      have h1 : ∀ t ∈ T, -((G.neighborFinset t ∩ highSet G q).card : ℚ) ≤ (cf G q t : ℚ) := by
        intro t _
        unfold cf
        rw [Int.cast_sum]
        calc -((G.neighborFinset t ∩ highSet G q).card : ℚ)
            = ∑ w ∈ G.neighborFinset t, if w ∈ highSet G q then (-1 : ℚ) else 0 := by
              have : (G.neighborFinset t).filter (fun w => w ∈ highSet G q) =
                  G.neighborFinset t ∩ highSet G q := by
                ext w; simp [Finset.mem_filter, Finset.mem_inter]
              rw [← this, ← Finset.sum_boole, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              split_ifs <;> simp
          _ ≤ ∑ w ∈ G.neighborFinset t, (deficiency G q w : ℚ) := by
              refine Finset.sum_le_sum fun w _ => ?_
              by_cases hw : w ∈ highSet G q
              · rw [ite_eq_left hw, highSet_deficiency_eq G q (B.hmax_deg i) hw]; norm_num
              · rw [ite_eq_right hw]
                rw [highSet, Finset.mem_filter] at hw
                exact_mod_cast (by by_contra hlt; exact hw ⟨Finset.mem_univ w, by omega⟩ :
                  (0 : ℤ) ≤ deficiency G q w)
      have h2 : -((B.C : ℚ)) ≤ -((highSet G q).card : ℚ) := by
        exact_mod_cast (by linarith [B.hhigh_card i] : -(B.C : ℤ) ≤ -((highSet G q).card : ℤ))
      have h3 : -((highSet G q).card : ℚ) ≤
        ∑ t ∈ T, -((G.neighborFinset t ∩ highSet G q).card : ℚ) := by
        rw [Finset.sum_neg_distrib]
        have hq : ∑ t ∈ T, (G.neighborFinset t ∩ highSet G q).card ≤ (highSet G q).card := hsum_high
        have hq' : (∑ t ∈ T, ((G.neighborFinset t ∩ highSet G q).card : ℚ)) ≤
            ((highSet G q).card : ℚ) := by exact_mod_cast hq
        linarith
      linarith [Finset.sum_le_sum h1]
    have hsplit : ∑ t1 ∈ T, ∑ t2 ∈ T,
        ((d : ℚ) + ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1) +
          (cf G q t1 : ℚ) + (cf G q t2 : ℚ)) =
        (d : ℚ) * (p : ℚ) ^ 2 +
        (∑ t1 ∈ T, ∑ t2 ∈ T, ((deficiency G q t1 : ℚ) - 1) * ((deficiency G q t2 : ℚ) - 1)) +
        2 * (p : ℚ) * (∑ t ∈ T, (cf G q t : ℚ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcf1 : (∑ t1 ∈ T, (p : ℚ) * (cf G q t1 : ℚ)) = (p : ℚ) * ∑ t ∈ T, (cf G q t : ℚ) := by
        rw [← Finset.mul_sum]
      rw [hcf1]
      dsimp only [p]
      ring
    rw [hsplit]
    nlinarith
  have hRHS_le : ∑ t1 ∈ T, ∑ t2 ∈ T,
      ((∑ w ∈ Finset.univ \ T,
        (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
          (if codeg G t2 w = 0 then (1 : ℚ) else 0)) +
      (A * Z0Mat G * A) t1 t2 +
      (if t1 = t2 then (cf G q t1 : ℚ) + (G.degree t1 : ℚ) ^ 2 - (q : ℚ) * (G.degree t1 : ℚ)
        else 0)) ≤ (K_rhs : ℚ) * (q : ℚ) ^ 2 := by
    have hsplit_R : ∑ t1 ∈ T, ∑ t2 ∈ T,
        ((∑ w ∈ Finset.univ \ T,
          (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
            (if codeg G t2 w = 0 then (1 : ℚ) else 0)) +
        (A * Z0Mat G * A) t1 t2 +
        (if t1 = t2 then (cf G q t1 : ℚ) + (G.degree t1 : ℚ) ^ 2 - (q : ℚ) * (G.degree t1 : ℚ)
          else 0)) =
        (∑ w ∈ Finset.univ \ T,
          ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2) +
        (∑ t1 ∈ T, ∑ t2 ∈ T, (A * Z0Mat G * A) t1 t2) +
        (∑ t ∈ T, ((cf G q t : ℚ) + (G.degree t : ℚ) ^ 2 - (q : ℚ) * (G.degree t : ℚ))) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · congr 1
        have h1 : ∀ t1 ∈ T, ∀ t2 ∈ T,
            (∑ w ∈ Finset.univ \ T,
              (if codeg G t1 w = 0 then (1 : ℚ) else 0) *
                (if codeg G t2 w = 0 then (1 : ℚ) else 0)) =
            ∑ w ∈ Finset.univ \ T,
              (if codeg G w t1 = 0 then (1 : ℚ) else 0) *
                (if codeg G w t2 = 0 then (1 : ℚ) else 0) := fun t1 _ t2 _ => by
          refine Finset.sum_congr rfl fun w _ => by simp [codeg_comm]
        rw [Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => h1 t1 ht1 t2 ht2]
        rw [sum_sum_sum_comm T (Finset.univ \ T)]
        refine Finset.sum_congr rfl fun w _ => ?_
        exact (sum_filter_card_sq T (fun t => codeg G w t = 0)).symm
      · refine Finset.sum_congr rfl fun t1 ht1 => ?_
        simp [ht1]
    rw [hsplit_R]
    -- Bound term 1: ∑ w ∉ T, |(T.filter (codeg G w · = 0))|^2
    have hterm1 : ∑ w ∈ Finset.univ \ T,
        ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
        (3 * (K_out : ℚ) ^ 2 + (B.C : ℚ) + 3 * ((B.C : ℚ) + 1) ^ 2) * (q : ℚ) ^ 2 := by
      have hsub_part : Finset.univ \ T ⊆ (Low \ T) ∪ highSet G q ∪ regSet G q := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hw_low : w ∈ Low
        · exact Or.inl (Or.inl ⟨hw_low, hw.2⟩)
        · by_cases hw_high : w ∈ highSet G q
          · exact Or.inl (Or.inr hw_high)
          · refine Or.inr ?_
            dsimp only [Low] at hw_low
            rw [lowSet, Finset.mem_filter] at hw_low
            rw [highSet, Finset.mem_filter] at hw_high
            rw [regSet, Finset.mem_filter]
            unfold deficiency at hw_low hw_high ⊢
            dsimp only [G, q] at hw_low hw_high ⊢
            simp only [Finset.mem_univ, true_and] at hw_low hw_high
            exact ⟨Finset.mem_univ w, by omega⟩
      have hle_sum : ∑ w ∈ Finset.univ \ T,
          ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
          ∑ w ∈ Low \ T, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 +
          ∑ w ∈ highSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 +
          ∑ w ∈ regSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_part
          (fun w _ _ => sq_nonneg (((T.filter fun t => codeg G w t = 0).card : ℚ)))
        have h_union_le : ∀ (s t : Finset V),
            ∑ w ∈ s ∪ t, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
              ∑ w ∈ s, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 +
              ∑ w ∈ t, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 := fun s t => by
          have hui := @Finset.sum_union_inter _ _ s t _
            (fun w => ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2) _
          have hnn : 0 ≤ ∑ w ∈ s ∩ t,
              ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have h2 := h_union_le ((Low \ T) ∪ highSet G q) (regSet G q)
        have h3 := h_union_le (Low \ T) (highSet G q)
        linarith
      have hLow_out : ∑ w ∈ Low \ T, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
          3 * (K_out : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
        have hle1 : ∑ w ∈ Low \ T, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
            ∑ _w ∈ Low \ T, (K_out : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          have h := hT_out w hw
          have hq1 : ((T.filter fun t => codeg G w t = 0).card : ℚ) ≤ (K_out : ℚ) := by
            exact_mod_cast h
          nlinarith
        have hLow_le : ((Low \ T).card : ℚ) ≤ 3 * (q : ℚ) := by
          have h1 : (Low \ T).card ≤ Low.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : Low.card ≤ Fpos G q := pk_lowSet_card_le_Fpos G q
          have h3 : Fpos G q ≤ 2 * q + B.C := B.hFpos_le i
          have h4 : B.C ≤ q := by omega
          exact_mod_cast (by omega : (Low \ T).card ≤ 3 * q)
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hq_sq : (q : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith
        have hmul1 : ((Low \ T).card : ℚ) * (K_out : ℚ) ^ 2 ≤ 3 * (q : ℚ) * (K_out : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hLow_le (sq_nonneg (K_out : ℚ))
        nlinarith [sq_nonneg (K_out : ℚ), hq_sq]
      have hHigh_out : ∑ w ∈ highSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
          (B.C : ℚ) * (q : ℚ) ^ 2 := by
        have hle1 : ∑ w ∈ highSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
            ∑ _w ∈ highSet G q, (q : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 : (T.filter fun t => codeg G w t = 0).card ≤ p :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hq1 : ((T.filter fun t => codeg G w t = 0).card : ℚ) ≤ (q : ℚ) := by
            exact_mod_cast le_trans h1 hT_le_q
          nlinarith
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hC : ((highSet G q).card : ℚ) ≤ (B.C : ℚ) := by exact_mod_cast B.hhigh_card i
        nlinarith [sq_nonneg (q : ℚ)]
      have hReg_out : ∑ w ∈ regSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
          3 * ((B.C : ℚ) + 1) ^ 2 * (q : ℚ) ^ 2 := by
        have hle1 : ∑ w ∈ regSet G q, ((T.filter fun t => codeg G w t = 0).card : ℚ) ^ 2 ≤
            ∑ _w ∈ regSet G q, ((B.C : ℚ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hsub_w : T.filter (fun t => codeg G w t = 0) ⊆
              (G.neighborFinset w ∩ T) ∪ posPartners G q w := by
            intro t ht
            rw [Finset.mem_filter] at ht
            by_cases hadj : G.Adj w t
            · exact Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨mem_nbr_of_adj hadj, ht.1⟩)
            · refine Finset.mem_union_right _ ?_
              rw [posPartners, Finset.mem_filter]
              have hwt : w ≠ t := by
                rintro rfl
                rw [regSet, Finset.mem_filter] at hw
                have ht_low := hT_sub ht.1
                dsimp only [Low] at ht_low
                rw [lowSet, Finset.mem_filter] at ht_low
                omega
              rw [ZMat_offDiag G q hwt, ite_eq_right hadj, ht.2]
              exact ⟨Finset.mem_univ t, by norm_num⟩
          have hc1 : (G.neighborFinset w ∩ T).card ≤ 1 := zero_codeg_set_inter_nbr_le_one G hT_zc w
          have hc2 : (posPartners G q w).card ≤ B.C := B.hreg_pos i w hw
          have hcard_le : (T.filter fun t => codeg G w t = 0).card ≤ B.C + 1 :=
            le_trans (Finset.card_le_card hsub_w) (le_trans (Finset.card_union_le _ _) (by omega))
          have hq1 : ((T.filter fun t => codeg G w t = 0).card : ℚ) ≤ (B.C : ℚ) + 1 := by
            exact_mod_cast hcard_le
          nlinarith
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hReg_le : ((regSet G q).card : ℚ) ≤ 3 * (q : ℚ) ^ 2 := by
          have h1 : (regSet G q).card ≤ q ^ 2 + q + 2 := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (regSet G q)
          have hq10 : 10 < q := by omega
          exact_mod_cast (by nlinarith : (regSet G q).card ≤ 3 * q ^ 2)
        nlinarith [sq_nonneg ((B.C : ℚ) + 1)]
      linarith
    -- Bound term 2: ∑ t1, t2 ∈ T, (A * Z0Mat G * A) t1 t2 ≤ (9 + B.C) * q^2
    have hterm2 : ∑ t1 ∈ T, ∑ t2 ∈ T, (A * Z0Mat G * A) t1 t2 ≤
        (9 + (B.C : ℚ)) * (q : ℚ) ^ 2 :=
      hterm2_bound S B i (by omega) T hT_zc
    -- Bound term 3: ∑ t ∈ T, (cf t + d(t)^2 - q*d(t)) ≤ 3 * q^2
    have hterm3 : ∑ t ∈ T, ((cf G q t : ℚ) + (G.degree t : ℚ) ^ 2 - (q : ℚ) * (G.degree t : ℚ)) ≤
        3 * (q : ℚ) ^ 2 :=
      hterm3_bound S B i (by omega) (by omega) T hT_sub hT_zc
    have hK_eq : (K_rhs : ℚ) =
        (3 * (K_out : ℚ) ^ 2 + (B.C : ℚ) + 3 * ((B.C : ℚ) + 1) ^ 2) + (9 + (B.C : ℚ)) + 3 := by
      dsimp only [K_rhs]; push_cast; ring
    have hK_mul : (K_rhs : ℚ) * (q : ℚ) ^ 2 =
        (3 * (K_out : ℚ) ^ 2 + (B.C : ℚ) + 3 * ((B.C : ℚ) + 1) ^ 2) * (q : ℚ) ^ 2 +
          (9 + (B.C : ℚ)) * (q : ℚ) ^ 2 + 3 * (q : ℚ) ^ 2 := by
      rw [hK_eq]; ring
    linarith only [hsplit_R, hterm1, hterm2, hterm3, hK_mul]
  have hdp2 : (d : ℚ) * (p : ℚ) ^ 2 ≤ ((K_rhs : ℚ) + 2 * (B.C : ℚ)) * (q : ℚ) ^ 2 := by
    have hpq : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hT_le_q
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hq_le_q2 : (q : ℚ) ≤ (q : ℚ) ^ 2 := by
      have : (q : ℚ) * 1 ≤ (q : ℚ) * (q : ℚ) := mul_le_mul_of_nonneg_left hq1 (by linarith)
      linarith [show (q : ℚ) ^ 2 = (q : ℚ) * (q : ℚ) by ring]
    have hp_le_q2 : (p : ℚ) ≤ (q : ℚ) ^ 2 := le_trans hpq hq_le_q2
    have hmul : 2 * (B.C : ℚ) * (p : ℚ) ≤ 2 * (B.C : ℚ) * (q : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_left hp_le_q2 (by positivity)
    linarith only [hLHS_ge, hsum_71, hRHS_le, hmul,
      show 2 * (p : ℚ) * (B.C : ℚ) = 2 * (B.C : ℚ) * (p : ℚ) by ring]
  have hcp : c ^ 2 * (q : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 := by
    have hq0 : (0 : ℚ) ≤ c * (q : ℚ) := by positivity
    have hmul := mul_self_le_mul_self hq0 hT_card_ge
    linarith [show c ^ 2 * (q : ℚ) ^ 2 = (c * (q : ℚ)) * (c * (q : ℚ)) by ring,
      show (p : ℚ) ^ 2 = (p : ℚ) * (p : ℚ) by ring]
  have hd_le : (d : ℚ) ≤ ((K_rhs : ℚ) + 2 * (B.C : ℚ)) / c ^ 2 := by
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h1 : (d : ℚ) * (c ^ 2 * (q : ℚ) ^ 2) ≤ ((K_rhs : ℚ) + 2 * (B.C : ℚ)) * (q : ℚ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg d)) hdp2
    have h2 : (d : ℚ) * c ^ 2 ≤ (K_rhs : ℚ) + 2 * (B.C : ℚ) := by
      have h3 : (d : ℚ) * c ^ 2 * (q : ℚ) ^ 2 ≤ ((K_rhs : ℚ) + 2 * (B.C : ℚ)) * (q : ℚ) ^ 2 := by
        linarith only [h1,
          show (d : ℚ) * c ^ 2 * (q : ℚ) ^ 2 = (d : ℚ) * (c ^ 2 * (q : ℚ) ^ 2) by ring]
      exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hq_pos)).mp h3
    exact (le_div_iff₀ (sq_pos_of_pos hc_pos)).mpr h2
  have hceil : ((K_rhs : ℚ) + 2 * (B.C : ℚ)) / c ^ 2 ≤ (K_d : ℚ) := by
    calc ((K_rhs : ℚ) + 2 * (B.C : ℚ)) / c ^ 2
        ≤ (Nat.ceil (((K_rhs : ℚ) + 2 * (B.C : ℚ)) / c ^ 2) : ℚ) := Nat.le_ceil _
      _ ≤ (K_d : ℚ) := by
        exact_mod_cast (by omega : Nat.ceil (((K_rhs : ℚ) + 2 * (B.C : ℚ)) / c ^ 2) ≤ K_d)
  exact_mod_cast le_trans hd_le hceil

end Lemma7_2

section Proposition8_1

private lemma hS_rep_card_le4 (S : AssumedSeq) (i K_U : ℕ)
    (Holes : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (S_rep : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (U H_good : Fin ((S.q i) ^ 2 + S.q i + 2) → Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hS_rep_disj : ∀ t1 ∈ S_rep, ∀ t2 ∈ S_rep, t1 ≠ t2 → Disjoint (U t1) (U t2))
    (hout_le : ∀ t ∈ S_rep, (U t).card ≤ K_U)
    (hH_good_ge : ∀ t ∈ S_rep, Holes.card ≤ 2 * (H_good t).card)
    (hH_good_sub : ∀ t ∈ S_rep, H_good t ⊆ Holes)
    (hH_good_adj : ∀ t ∈ S_rep, ∀ w ∈ H_good t, ∃ u ∈ U t, (S.G i).Adj w u)
    (hH_ge : (4 * K_U + 1) ^ 2 + 1 ≤ Holes.card) :
    S_rep.card ≤ 4 := by
  let G := S.G i
  by_contra hgt4
  obtain ⟨S5, hS5_sub, hS5_card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ S_rep.card)
  let Conn5 := S5.biUnion U
  have hConn5_le : Conn5.card ≤ 5 * K_U := by
    calc Conn5.card ≤ ∑ t ∈ S5, (U t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ S5, K_U := Finset.sum_le_sum fun t ht => hout_le t (hS5_sub ht)
      _ = 5 * K_U := by rw [Finset.sum_const, smul_eq_mul, hS5_card]
  let d_h : Fin ((S.q i) ^ 2 + S.q i + 2) → ℕ :=
    fun w => (S5.filter fun t => w ∈ H_good t).card
  have hsum_d : 5 * Holes.card ≤ 2 * ∑ w ∈ Holes, d_h w := by
    have h1 : 5 * Holes.card ≤ 2 * ∑ t ∈ S5, (H_good t).card := by
      calc 5 * Holes.card = ∑ _t ∈ S5, Holes.card := by
            rw [Finset.sum_const, smul_eq_mul, hS5_card]
        _ ≤ ∑ t ∈ S5, 2 * (H_good t).card :=
            Finset.sum_le_sum fun t ht => hH_good_ge t (hS5_sub ht)
        _ = 2 * ∑ t ∈ S5, (H_good t).card := by rw [← Finset.mul_sum]
    have hswap_d : ∑ t ∈ S5, (H_good t).card = ∑ w ∈ Holes, d_h w := by
      have h1' : ∀ t ∈ S5, (H_good t).card =
          ∑ w ∈ Holes, if w ∈ H_good t then 1 else 0 := fun t ht => by
        rw [Finset.sum_boole]
        have hinter : Holes.filter (fun w => w ∈ H_good t) = H_good t := by
          ext w
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hw => hH_good_sub t (hS5_sub ht) hw
        rw [hinter, Nat.cast_id]
      rw [Finset.sum_congr rfl h1', Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_boole]; rfl
    omega
  have hpair_d : ∑ w ∈ Holes, d_h w * (d_h w - 1) ≤ (5 * K_U) ^ 2 := by
    have hd_le_nbr : ∀ w ∈ Holes, d_h w ≤ (G.neighborFinset w ∩ Conn5).card := by
      intro w _
      have hex : ∀ t ∈ S5.filter (fun t => w ∈ H_good t),
          ∃ u ∈ G.neighborFinset w ∩ Conn5, u ∈ U t := by
        intro t ht
        have ht_good := (Finset.mem_filter.mp ht).2
        obtain ⟨u, huU, hwu⟩ := hH_good_adj t (hS5_sub (Finset.mem_filter.mp ht).1) w ht_good
        exact ⟨u, Finset.mem_inter.mpr ⟨mem_nbr_of_adj hwu,
          Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, huU⟩⟩, huU⟩
      choose uf huf_mem huf_U using
        fun t (ht : t ∈ S5.filter fun t => w ∈ H_good t) => hex t ht
      refine Finset.card_le_card_of_injOn
        (fun t => if ht : t ∈ S5.filter fun t => w ∈ H_good t then uf t ht else w) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe] at ht ⊢
        simp only [dite_eq_left ht]
        exact huf_mem t ht
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        simp only [dite_eq_left ht1, dite_eq_left ht2] at heq
        by_contra hne
        have hdisj := hS_rep_disj t1 (hS5_sub (Finset.mem_filter.mp ht1).1)
          t2 (hS5_sub (Finset.mem_filter.mp ht2).1) hne
        rw [Finset.disjoint_left] at hdisj
        exact hdisj (huf_U t1 ht1) (heq ▸ huf_U t2 ht2)
    have h1 : ∑ w ∈ Holes, d_h w * (d_h w - 1) ≤
        ∑ w ∈ Holes, (G.neighborFinset w ∩ Conn5).card *
          ((G.neighborFinset w ∩ Conn5).card - 1) := by
      refine Finset.sum_le_sum fun w hw => ?_
      exact Nat.mul_le_mul (hd_le_nbr w hw) (Nat.sub_le_sub_right (hd_le_nbr w hw) 1)
    have h2 : ∑ w ∈ Holes, (G.neighborFinset w ∩ Conn5).card *
          ((G.neighborFinset w ∩ Conn5).card - 1) ≤ Conn5.card * (Conn5.card - 1) := by
      have h3 : ∀ w ∈ Holes, (G.neighborFinset w ∩ Conn5).card *
          ((G.neighborFinset w ∩ Conn5).card - 1) =
          ∑ u1 ∈ Conn5, ∑ u2 ∈ Conn5.erase u1, if G.Adj u1 w ∧ G.Adj u2 w then 1 else 0 :=
        fun w _ => by
        let A := G.neighborFinset w ∩ Conn5
        have hA : A.card * (A.card - 1) = ∑ u1 ∈ A, (A.erase u1).card := by
          symm
          rw [Finset.sum_congr rfl fun u1 hu1 => Finset.card_erase_of_mem hu1]
          rw [Finset.sum_const, smul_eq_mul]
        rw [hA]
        have hL : ∑ u1 ∈ A, (A.erase u1).card =
            ∑ u1 ∈ Conn5, if u1 ∈ G.neighborFinset w then (A.erase u1).card else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext u1; simp [A, Finset.mem_inter, Finset.mem_filter, and_comm]
        rw [hL]
        refine Finset.sum_congr rfl fun u1 _ => ?_
        by_cases hu1 : u1 ∈ G.neighborFinset w
        · rw [ite_eq_left hu1, Finset.sum_boole]
          congr 2; ext u2
          simp only [A, Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
            adj_of_mem_nbr hu1, G.adj_comm, Finset.mem_filter, true_and]
          tauto
        · rw [ite_eq_right hu1]; symm
          refine Finset.sum_eq_zero fun u2 _ => ?_
          have hnad : ¬ G.Adj u1 w := fun h => hu1 (mem_nbr_of_adj h.symm)
          simp [hnad]
      rw [Finset.sum_congr rfl h3, Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Holes)]
      calc ∑ u1 ∈ Conn5, ∑ u2 ∈ Conn5.erase u1,
            ∑ w ∈ Holes, (if G.Adj u1 w ∧ G.Adj u2 w then 1 else 0)
          ≤ ∑ u1 ∈ Conn5, ∑ _u2 ∈ Conn5.erase u1, 1 := by
            refine Finset.sum_le_sum fun u1 _ => Finset.sum_le_sum fun u2 hu2 => ?_
            rw [Finset.sum_boole]
            have hne : u1 ≠ u2 := (Finset.mem_erase.mp hu2).1.symm
            have hsub_cod : Holes.filter (fun w => G.Adj u1 w ∧ G.Adj u2 w) ⊆
                G.neighborFinset u1 ∩ G.neighborFinset u2 := by
              intro w hw
              rw [Finset.mem_filter] at hw
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                SimpleGraph.mem_neighborFinset]
              exact hw.2
            exact le_trans (Finset.card_le_card hsub_cod) ((S.ext i).c4free u1 u2 hne)
        _ = Conn5.card * (Conn5.card - 1) := by
            have hterm : ∀ u1 ∈ Conn5, ∑ _u2 ∈ Conn5.erase u1, 1 = Conn5.card - 1 :=
              fun u1 hu1 => by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu1]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    calc ∑ w ∈ Holes, d_h w * (d_h w - 1) ≤ Conn5.card * (Conn5.card - 1) := le_trans h1 h2
      _ ≤ Conn5.card * Conn5.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ (5 * K_U) * (5 * K_U) := Nat.mul_le_mul hConn5_le hConn5_le
      _ = (5 * K_U) ^ 2 := by ring
  have hcs : (∑ w ∈ Holes, (d_h w : ℚ)) ^ 2 ≤
      (Holes.card : ℚ) * ∑ w ∈ Holes, (d_h w : ℚ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Holes) (f := fun w => (d_h w : ℚ))
    simpa using h
  have hsq_split : ∑ w ∈ Holes, (d_h w : ℚ) ^ 2 =
      (∑ w ∈ Holes, (d_h w : ℚ)) + ∑ w ∈ Holes, (d_h w : ℚ) * ((d_h w : ℚ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hpair_q : ∑ w ∈ Holes, (d_h w : ℚ) * ((d_h w : ℚ) - 1) ≤ (5 * (K_U : ℚ)) ^ 2 := by
    have hnat : ∑ w ∈ Holes, d_h w * (d_h w - 1) ≤ (5 * K_U) ^ 2 := hpair_d
    have hq1 : (∑ w ∈ Holes, (d_h w * (d_h w - 1) : ℕ) : ℚ) ≤ (5 * (K_U : ℚ)) ^ 2 := by
      have h_eq : ((5 * (K_U : ℚ)) ^ 2) = (((5 * K_U) ^ 2 : ℕ) : ℚ) := by push_cast; ring
      rw [h_eq]
      exact_mod_cast hnat
    have heq : ∑ w ∈ Holes, (d_h w : ℚ) * ((d_h w : ℚ) - 1) =
        ∑ w ∈ Holes, ((d_h w * (d_h w - 1) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases d_h w with _ | k
      · simp
      · push_cast; ring
    linarith
  set S_d : ℚ := ∑ w ∈ Holes, (d_h w : ℚ)
  set H : ℚ := (Holes.card : ℚ)
  set P : ℚ := ∑ w ∈ Holes, (d_h w : ℚ) * ((d_h w : ℚ) - 1)
  have hcs' : S_d ^ 2 ≤ H * ∑ w ∈ Holes, (d_h w : ℚ) ^ 2 := hcs
  have hsq_split' : ∑ w ∈ Holes, (d_h w : ℚ) ^ 2 = S_d + P := hsq_split
  have hpair_q' : P ≤ (5 * (K_U : ℚ)) ^ 2 := hpair_q
  have hSd_ge : 5 * H ≤ 2 * S_d := by dsimp only [H, S_d]; exact_mod_cast hsum_d
  have hH_ge_KU : (4 * (K_U : ℚ) + 1) ^ 2 + 1 ≤ H := by
    have h1 : (((4 * K_U + 1) ^ 2 + 1 : ℕ) : ℚ) ≤ H := by dsimp only [H]; exact_mod_cast hH_ge
    push_cast at h1
    exact h1
  have h0 : 0 ≤ H := by dsimp only [H]; exact Nat.cast_nonneg _
  have h0_Sd : 0 ≤ S_d := by linarith
  have hmul_sd : (5 * H) * (6 * H) ≤ (2 * S_d) * (4 * S_d - 4 * H) :=
    mul_le_mul hSd_ge (by linarith) (by linarith) (by linarith)
  have h1 : 4 * S_d ^ 2 ≤ 4 * (H * (S_d + P)) := by rw [← hsq_split']; linarith only [hcs']
  have h2 : 4 * (H * P) ≤ 4 * (H * (5 * (K_U : ℚ)) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair_q' h0) (by norm_num)
  have h3 : 15 * H ^ 2 ≤ 4 * S_d ^ 2 - 4 * (H * S_d) := by
    linarith only [hmul_sd,
      show (5 * H) * (6 * H) = 30 * H ^ 2 by ring,
      show (2 * S_d) * (4 * S_d - 4 * H) = 8 * S_d ^ 2 - 8 * (H * S_d) by ring]
  have h4 : 0 < H * (15 * H - 100 * (K_U : ℚ) ^ 2) := by
    have hK0 : 0 ≤ (K_U : ℚ) := Nat.cast_nonneg _
    have hK_sq : 0 ≤ (K_U : ℚ) ^ 2 := sq_nonneg _
    have hpos_H : 0 < H := by linarith [hH_ge_KU, sq_nonneg (4 * (K_U : ℚ) + 1)]
    have hpos_diff : 0 < 15 * H - 100 * (K_U : ℚ) ^ 2 := by
      linarith [hH_ge_KU, hK0, hK_sq,
        show (4 * (K_U : ℚ) + 1) ^ 2 + 1 = 16 * (K_U : ℚ) ^ 2 + 8 * (K_U : ℚ) + 2 by ring]
    exact mul_pos hpos_H hpos_diff
  linarith only [h1, h2, h3, h4,
    show 4 * (H * (S_d + P)) = 4 * (H * S_d) + 4 * (H * P) by ring,
    show 4 * (H * (5 * (K_U : ℚ)) ^ 2) = 100 * (H * (K_U : ℚ) ^ 2) by ring,
    show H * (15 * H - 100 * (K_U : ℚ) ^ 2) = 15 * H ^ 2 - 100 * (H * (K_U : ℚ) ^ 2) by ring]

private lemma hnonlow_conn_bound (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (T Conn : Finset (Fin ((S.q i) ^ 2 + S.q i + 2))) (K_conn : ℕ)
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i)) (hT_zc : IsZeroCodegSet (S.G i) T)
    (hConn_card : Conn.card ≤ K_conn) :
    let G := S.G i
    let q := S.q i
    let Low := lowSet G q
    let X := Low \ T
    let T_unit := T.filter fun t => deficiency G q t = 1
    let outZero := fun t => (Finset.univ \ T).filter fun w => codeg G t w = 0
    (((Conn \ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) ≤
      (K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by
  intro G q Low X T_unit outZero
  have hu_bound : ∀ u ∈ Conn \ Low,
      ((T_unit.filter fun t => u ∈ outZero t).card : ℤ) ≤ 4 + (cfPos G q u : ℤ) := by
    intro u hu
    have hu_not_low : u ∉ Low := (Finset.mem_sdiff.mp hu).2
    have hfu_le0 : deficiency G q u ≤ 0 := by
      dsimp only [Low] at hu_not_low
      rw [lowSet, Finset.mem_filter] at hu_not_low
      dsimp only [G, q] at hu_not_low ⊢
      by_contra hgt; exact hu_not_low ⟨Finset.mem_univ u, by omega⟩
    let Z1 := Finset.univ.filter fun w : Fin (q ^ 2 + q + 2) => 1 ≤ ZMat G q u w
    have hsub : T_unit.filter (fun t => u ∈ outZero t) ⊆ (G.neighborFinset u ∩ T) ∪ Z1 := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have htT : t ∈ T := (Finset.mem_filter.mp ht.1).1
      by_cases hadj : G.Adj u t
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_nbr_of_adj hadj, htT⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩)
        have hut : u ≠ t := by
          rintro rfl
          have hft := (Finset.mem_filter.mp ht.1).2
          omega
        have hcod0 : codeg G u t = 0 := by
          rw [codeg_comm]; exact (Finset.mem_filter.mp ht.2).2
        rw [ZMat_offDiag G q hut, ite_eq_right hadj, hcod0]
        norm_num
    have hnbr_le : ((G.neighborFinset u ∩ T).card : ℤ) ≤ 1 := by
      exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc u
    have hpos_le : (Z1.card : ℤ) ≤ 3 + (cfPos G q u : ℤ) := by
      have hZ_row : ∑ w : Fin (q ^ 2 + q + 2), ZMat G q u w = 1 :=
        ZMat_row_sum G q (Fintype.card_fin _) u
      have hZ1_le_pos : (Z1.card : ℚ) ≤ ∑ w ∈ posPartners G q u, ZMat G q u w := by
        have h1 : (Z1.card : ℚ) = ∑ _w ∈ Z1, (1 : ℚ) := by simp
        rw [h1]
        have hsub_pos : Z1 ⊆ posPartners G q u := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [posPartners, Finset.mem_filter]
          exact ⟨Finset.mem_univ w, by linarith⟩
        calc ∑ _w ∈ Z1, (1 : ℚ)
            ≤ ∑ w ∈ Z1, ZMat G q u w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
          _ ≤ ∑ w ∈ posPartners G q u, ZMat G q u w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_pos fun w hw _ =>
                le_of_lt (Finset.mem_filter.mp hw).2
      have hneg_sum : -(∑ w ∈ Finset.univ.filter (fun w => ZMat G q u w < 0), ZMat G q u w) ≤
          2 + (cfPos G q u : ℚ) := by
        have hsub_neg : Finset.univ.filter (fun w => ZMat G q u w < 0) ⊆
            insert u (G.neighborFinset u) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          by_cases huw : u = w
          · exact Or.inl huw.symm
          · right
            by_contra hnad
            rw [ZMat_offDiag G q huw, ite_eq_right hnad] at hw
            have hcod : (codeg G u w : ℚ) ≤ 1 := by exact_mod_cast (S.ext i).c4free u w huw
            linarith
        have hle_ins : -(∑ w ∈ Finset.univ.filter (fun w => ZMat G q u w < 0), ZMat G q u w) ≤
            ∑ w ∈ insert u (G.neighborFinset u), max (-ZMat G q u w) 0 := by
          rw [← Finset.sum_neg_distrib]
          calc ∑ w ∈ Finset.univ.filter (fun w => ZMat G q u w < 0), (-ZMat G q u w)
              ≤ ∑ w ∈ Finset.univ.filter (fun w => ZMat G q u w < 0), max (-ZMat G q u w) 0 :=
                Finset.sum_le_sum fun w _ => le_max_left _ _
            _ ≤ ∑ w ∈ insert u (G.neighborFinset u), max (-ZMat G q u w) 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_neg fun _ _ _ => le_max_right _ _
        have hu_not_mem : u ∉ G.neighborFinset u := fun h => G.loopless.irrefl u (adj_of_mem_nbr h)
        have hu_term : max (-ZMat G q u u) 0 ≤ 2 := by
          rw [ZMat_diag]
          have h1 : (-1 : ℚ) ≤ (deficiency G q u : ℚ) :=
            by exact_mod_cast pk_deficiency_ge_neg_one G q (B.hmax_deg i u)
          have h0 : (deficiency G q u : ℚ) ≤ 0 := by exact_mod_cast hfu_le0
          apply max_le _ (by norm_num)
          nlinarith
        have hnbr_term : ∑ w ∈ G.neighborFinset u, max (-ZMat G q u w) 0 ≤ (cfPos G q u : ℚ) := by
          unfold cfPos
          rw [Nat.cast_sum]
          refine Finset.sum_le_sum fun w hw => ?_
          have huw : u ≠ w := G.ne_of_adj (adj_of_mem_nbr hw)
          rw [ZMat_offDiag G q huw, ite_eq_left (adj_of_mem_nbr hw)]
          apply max_le _ (Nat.cast_nonneg _)
          have hcod : (codeg G u w : ℚ) ≤ 1 := by exact_mod_cast (S.ext i).c4free u w huw
          have hfu0 : (deficiency G q u : ℚ) ≤ 0 := by exact_mod_cast hfu_le0
          have hfw_le : (deficiency G q w : ℚ) ≤ ((deficiency G q w).toNat : ℚ) := by
            exact_mod_cast Int.self_le_toNat (deficiency G q w)
          linarith
        rw [Finset.sum_insert hu_not_mem] at hle_ins
        linarith
      have hZ_split : ∑ w : Fin (q ^ 2 + q + 2), ZMat G q u w =
          (∑ w ∈ posPartners G q u, ZMat G q u w) +
          (∑ w ∈ Finset.univ.filter (fun w => ZMat G q u w < 0), ZMat G q u w) := by
        have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w => 0 < ZMat G q u w) (fun w => ZMat G q u w)
        have h2 := Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun w => ¬ (0 < ZMat G q u w))
          (fun w => ZMat G q u w < 0) (fun w => ZMat G q u w)
        have h0 : ∑ w ∈ (Finset.univ.filter fun w => ¬ (0 < ZMat G q u w)).filter
            (fun w => ¬ (ZMat G q u w < 0)), ZMat G q u w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [Finset.mem_filter, Finset.mem_filter] at hw
          linarith
        have heq_neg : (Finset.univ.filter fun w => ¬ (0 < ZMat G q u w)).filter
            (fun w => ZMat G q u w < 0) = Finset.univ.filter (fun w => ZMat G q u w < 0) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
        rw [h0, add_zero, heq_neg] at h2
        rw [← h1, ← h2]
        rfl
      rw [hZ_row] at hZ_split
      have hq_le : (Z1.card : ℚ) ≤ 3 + (cfPos G q u : ℚ) := by linarith
      exact_mod_cast hq_le
    have hcard_le : ((T_unit.filter fun t => u ∈ outZero t).card : ℤ) ≤
        ((G.neighborFinset u ∩ T).card : ℤ) + (Z1.card : ℤ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    linarith
  let S_c := Conn \ Low
  have hS_c_card : S_c.card ≤ K_conn :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) hConn_card
  have hcfPos_sum : ∑ u ∈ S_c, (cfPos G q u : ℤ) ≤
      (S_c.card * B.K0 + K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by
    have hu_split : ∀ u ∈ S_c, (cfPos G q u : ℤ) ≤
        (B.K0 : ℤ) + ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x := by
      intro u _
      unfold cfPos
      rw [Nat.cast_sum]
      have hsub_part : G.neighborFinset u ∩ Low ⊆
          (G.neighborFinset u ∩ T) ∪ (G.neighborFinset u ∩ X) := by
        intro w hw
        rw [Finset.mem_inter] at hw
        by_cases hwT : w ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw.1, hwT⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hw.1, Finset.mem_sdiff.mpr ⟨hw.2, hwT⟩⟩)
      have hle_low : ∑ w ∈ G.neighborFinset u, ((deficiency G q w).toNat : ℤ) ≤
          ∑ w ∈ G.neighborFinset u ∩ Low, deficiency G q w := by
        rw [← sum_sdiff_add_sum_inter (G.neighborFinset u) Low
          (fun w => ((deficiency G q w).toNat : ℤ))]
        have h0 : ∑ w ∈ G.neighborFinset u \ Low, ((deficiency G q w).toNat : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [Finset.mem_sdiff] at hw
          have hw_nlow := hw.2
          dsimp only [Low] at hw_nlow
          rw [lowSet, Finset.mem_filter] at hw_nlow
          dsimp only [G, q] at hw_nlow ⊢
          have hle : deficiency G q w ≤ 0 := by
            by_contra hgt
            dsimp only [G, q] at hgt
            exact hw_nlow ⟨Finset.mem_univ w, by omega⟩
          dsimp only [G, q] at hle
          simp [Int.toNat_of_nonpos hle]
        rw [h0, zero_add]
        refine Finset.sum_le_sum fun w hw => ?_
        have hw_low := (Finset.mem_inter.mp hw).2
        dsimp only [Low] at hw_low
        rw [lowSet, Finset.mem_filter] at hw_low
        dsimp only [G, q] at hw_low ⊢
        omega
      have heq_part : G.neighborFinset u ∩ Low =
          (G.neighborFinset u ∩ T) ∪ (G.neighborFinset u ∩ X) := by
        refine Finset.Subset.antisymm hsub_part ?_
        refine Finset.union_subset ?_ ?_
        · exact Finset.inter_subset_inter_left hT_sub
        · exact Finset.inter_subset_inter_left Finset.sdiff_subset
      have hdisj_TX : Disjoint (G.neighborFinset u ∩ T) (G.neighborFinset u ∩ X) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (Finset.mem_inter.mp hw1).2
      rw [heq_part, Finset.sum_union hdisj_TX] at hle_low
      have hT_le : ∑ w ∈ G.neighborFinset u ∩ T, deficiency G q w ≤ (B.K0 : ℤ) := by
        calc ∑ w ∈ G.neighborFinset u ∩ T, deficiency G q w
            ≤ ∑ _w ∈ G.neighborFinset u ∩ T, (B.K0 : ℤ) :=
              Finset.sum_le_sum fun w _ => B.hK0 i w
          _ = ((G.neighborFinset u ∩ T).card : ℤ) * (B.K0 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (B.K0 : ℤ) := by
              gcongr; exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc u
          _ = (B.K0 : ℤ) := one_mul _
      linarith
    have hsum_X : ∑ u ∈ S_c, ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x ≤
        (K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by
      have hswap : ∑ u ∈ S_c, ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x =
          ∑ x ∈ X, ((G.neighborFinset x ∩ S_c).card : ℤ) * deficiency G q x := by
        have h1 : ∀ u ∈ S_c, ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x =
            ∑ x ∈ X, if G.Adj u x then deficiency G q x else 0 := fun u _ => by
          rw [← Finset.sum_filter]
          congr 1; ext x; simp [Finset.mem_inter, Finset.mem_filter,
            SimpleGraph.mem_neighborFinset, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h2 : ∑ u ∈ S_c, (if G.Adj u x then deficiency G q x else 0) =
            ((S_c.filter fun u => G.Adj u x).card : ℤ) * deficiency G q x := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [h2, show (S_c.filter fun u => G.Adj u x) = G.neighborFinset x ∩ S_c by
          ext u; simp [Finset.mem_inter, Finset.mem_filter,
            SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]]
      rw [hswap]
      have hpair_X : ∑ x ∈ X, ((G.neighborFinset x ∩ S_c).card - 1) ≤ S_c.card * S_c.card := by
        have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ S_c).card - 1 ≤
            (G.neighborFinset x ∩ S_c).card * ((G.neighborFinset x ∩ S_c).card - 1) :=
          fun x _ => Nat.le_mul_self _ |> fun _ => by
            (rcases (G.neighborFinset x ∩ S_c).card with _ | k; simp; nlinarith)
        have h2 : ∑ x ∈ X, (G.neighborFinset x ∩ S_c).card *
            ((G.neighborFinset x ∩ S_c).card - 1) ≤ S_c.card * (S_c.card - 1) := by
          have h3 : ∀ x ∈ X, (G.neighborFinset x ∩ S_c).card *
              ((G.neighborFinset x ∩ S_c).card - 1) =
              ∑ u1 ∈ S_c, ∑ u2 ∈ S_c.erase u1, if G.Adj u1 x ∧ G.Adj u2 x then 1 else 0 :=
            fun x _ => by
            let A := G.neighborFinset x ∩ S_c
            have hA : A.card * (A.card - 1) = ∑ u1 ∈ A, (A.erase u1).card := by
              symm
              calc ∑ u1 ∈ A, (A.erase u1).card
                  = ∑ _u1 ∈ A, (A.card - 1) :=
                      Finset.sum_congr rfl fun u1 hu1 => Finset.card_erase_of_mem hu1
                _ = A.card * (A.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
            rw [hA]
            have hL : ∑ u1 ∈ A, (A.erase u1).card =
                ∑ u1 ∈ S_c, if u1 ∈ G.neighborFinset x then (A.erase u1).card else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext u1; simp [A, Finset.mem_inter, Finset.mem_filter, and_comm]
            rw [hL]
            refine Finset.sum_congr rfl fun u1 _ => ?_
            by_cases hu1 : u1 ∈ G.neighborFinset x
            · rw [ite_eq_left hu1, Finset.sum_boole]
              congr 2; ext u2
              simp only [A, Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                adj_of_mem_nbr hu1, G.adj_comm, Finset.mem_filter, true_and]
              tauto
            · rw [ite_eq_right hu1]; symm
              refine Finset.sum_eq_zero fun u2 _ => ?_
              have hnad : ¬ G.Adj u1 x := fun h => hu1 (mem_nbr_of_adj h.symm)
              simp [hnad]
          rw [Finset.sum_congr rfl h3, Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := X)]
          calc ∑ u1 ∈ S_c, ∑ u2 ∈ S_c.erase u1,
                ∑ x ∈ X, (if G.Adj u1 x ∧ G.Adj u2 x then 1 else 0)
              ≤ ∑ u1 ∈ S_c, ∑ _u2 ∈ S_c.erase u1, 1 := by
                refine Finset.sum_le_sum fun u1 _ => Finset.sum_le_sum fun u2 hu2 => ?_
                rw [Finset.sum_boole]
                have hne : u1 ≠ u2 := (Finset.mem_erase.mp hu2).1.symm
                have hsub_cod : X.filter (fun x => G.Adj u1 x ∧ G.Adj u2 x) ⊆
                    G.neighborFinset u1 ∩ G.neighborFinset u2 := by
                  intro x hx
                  rw [Finset.mem_filter] at hx
                  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                    SimpleGraph.mem_neighborFinset]
                  exact hx.2
                exact le_trans (Finset.card_le_card hsub_cod) ((S.ext i).c4free u1 u2 hne)
            _ = S_c.card * (S_c.card - 1) := by
                have hterm : ∀ u1 ∈ S_c, ∑ _u2 ∈ S_c.erase u1, 1 = S_c.card - 1 :=
                  fun u1 hu1 => by
                  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu1]
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        exact le_trans (Finset.sum_le_sum h1) (le_trans h2 (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      have hterm_le : ∀ x ∈ X, ((G.neighborFinset x ∩ S_c).card : ℤ) * deficiency G q x ≤
            deficiency G q x + (((G.neighborFinset x ∩ S_c).card - 1 : ℕ) : ℤ) * (B.K0 : ℤ) := by
        intro x hx
        have hx_low : x ∈ Low := (Finset.mem_sdiff.mp hx).1
        dsimp only [Low] at hx_low
        rw [lowSet, Finset.mem_filter] at hx_low
        dsimp only [G, q] at hx_low ⊢
        have hfx_pos : 0 < deficiency G q x := hx_low.2
        have hfx_le : deficiency G q x ≤ (B.K0 : ℤ) := B.hK0 i x
        have hcard_le : ((G.neighborFinset x ∩ S_c).card : ℤ) ≤
            1 + (((G.neighborFinset x ∩ S_c).card - 1 : ℕ) : ℤ) := by omega
        nlinarith
      calc ∑ x ∈ X, ((G.neighborFinset x ∩ S_c).card : ℤ) * deficiency G q x
          ≤ ∑ x ∈ X, (deficiency G q x +
              (((G.neighborFinset x ∩ S_c).card - 1 : ℕ) : ℤ) * (B.K0 : ℤ)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ x ∈ X, deficiency G q x) +
              (∑ x ∈ X, (((G.neighborFinset x ∩ S_c).card - 1 : ℕ) : ℤ)) * (B.K0 : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ x ∈ X, deficiency G q x) + (K_conn ^ 2 : ℤ) * (B.K0 : ℤ) := by
            gcongr
            have hq : ∑ x ∈ X, ((G.neighborFinset x ∩ S_c).card - 1) ≤ K_conn ^ 2 := by
              calc ∑ x ∈ X, ((G.neighborFinset x ∩ S_c).card - 1) ≤ S_c.card * S_c.card := hpair_X
                _ ≤ K_conn * K_conn := Nat.mul_le_mul hS_c_card hS_c_card
                _ = K_conn ^ 2 := by ring
            exact_mod_cast hq
        _ = (K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by ring
    calc ∑ u ∈ S_c, (cfPos G q u : ℤ)
        ≤ ∑ u ∈ S_c, ((B.K0 : ℤ) + ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x) :=
          Finset.sum_le_sum hu_split
      _ = (S_c.card : ℤ) * (B.K0 : ℤ) +
            ∑ u ∈ S_c, ∑ x ∈ G.neighborFinset u ∩ X, deficiency G q x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S_c.card * B.K0 + K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by linarith
  calc (((Conn \ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ)
      ≤ ∑ u ∈ S_c, ((T_unit.filter fun t => u ∈ outZero t).card : ℤ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ u ∈ S_c, (4 + (cfPos G q u : ℤ)) := Finset.sum_le_sum hu_bound
    _ = (S_c.card : ℤ) * 4 + ∑ u ∈ S_c, (cfPos G q u : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K_conn : ℤ) * 4 + ((S_c.card * B.K0 + K_conn ^ 2 * B.K0 : ℤ) +
          ∑ x ∈ X, deficiency G q x) := by
        have h1 : (S_c.card : ℤ) ≤ (K_conn : ℤ) := by exact_mod_cast hS_c_card
        linarith
    _ ≤ (K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x := by
        have h1 : (S_c.card : ℤ) ≤ (K_conn : ℤ) := by exact_mod_cast hS_c_card
        nlinarith [B.hK0 i]

lemma hole_count_contradiction (S : AssumedSeq) (B : BoundedStructure S)
    (K_d K_out K_eta : ℕ) :
    ∃ H_0 I_0 : ℕ, ∀ i, I_0 ≤ i →
      ∀ T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T ⊆ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ →
        IsZeroCodegSet (S.G i) T →
        T.card ≤ S.q i →
        S.q i + 2 - T.card ≤ K_d →
        (∀ w ∈ lowSet (S.G i) (S.q i) \ T,
          (T.filter fun t => codeg (S.G i) w t = 0).card ≤ K_out) →
        let Low := lowSet (S.G i) (S.q i)
        let NT := T.biUnion fun t => (S.G i).neighborFinset t
        let Holes := (Finset.univ \ Low) \ NT
        let eta := ((Low \ T) ∩ NT).card
        H_0 ≤ Holes.card → eta ≤ K_eta * Holes.card → False := by
  let K_U : ℕ := K_d + B.C * B.K0 + 3 * B.C
  let K_L : ℕ := K_d + K_out
  let K_1 : ℕ := 2 * K_L * K_eta
  let K_conn : ℕ := 4 * K_U + 1
  let K_extra : ℕ := K_1 + K_conn * K_out + K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 + 2 * K_d + B.C
  let H_0 : ℕ := max 2 ((4 * K_U + 1) ^ 2 + 1)
  -- Need 2 * S.a i > K_extra, i.e., 2 * S.eps * 2^(S.k i) > K_extra
  let M_k : ℕ := Nat.ceil (((K_extra : ℚ) + 2) / (2 * S.eps)) + 2
  refine ⟨H_0, M_k, fun i hi T hT_nl hT_zc hT_le_q hd_le hT_out => ?_⟩
  intro Low NT Holes eta hH_ge heta_le
  let G := S.G i
  let q := S.q i
  let V := Fin (q ^ 2 + q + 2)
  let L := lightSet G q B.θ
  let X := Low \ T
  let T_unit := T.filter fun t => deficiency G q t = 1
  let d : ℕ := q + 2 - T.card
  have hT_sub : T ⊆ Low := Finset.Subset.trans hT_nl Finset.sdiff_subset
  have hFX_eq : (∑ x ∈ X, deficiency G q x) =
      (Fpos G q : ℤ) - ∑ t ∈ T, deficiency G q t := by
    have h1 : (Fpos G q : ℤ) = ∑ v ∈ Low, deficiency G q v := by
      unfold Fpos
      rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ Low)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [Low] at hv
        rw [lowSet, Finset.mem_filter] at hv
        have hv2 : 0 < deficiency G q v := hv.2
        exact Int.toNat_of_nonneg (le_of_lt hv2)
      · intro v _ hv_not
        dsimp only [Low] at hv_not
        rw [lowSet, Finset.mem_filter] at hv_not
        have hle0 : deficiency G q v ≤ 0 := by
          by_contra hgt
          dsimp only [G, q] at hgt
          exact hv_not ⟨Finset.mem_univ v, by omega⟩
        simp [Int.toNat_of_nonpos hle0]
    have hpart := sum_sdiff_add_sum_inter Low T (fun v => deficiency G q v)
    have hinter : Low ∩ T = T := Finset.inter_eq_right.mpr hT_sub
    rw [hinter] at hpart
    linarith
  have hTunit_ge : (∑ x ∈ X, deficiency G q x) + 2 * (S.a i : ℤ) + 2 - 2 * (d : ℤ) -
      ((highSet G q).card : ℤ) ≤ (T_unit.card : ℤ) := by
    have htau_ge : (T.card : ℤ) - (T_unit.card : ℤ) ≤ ∑ t ∈ T, (deficiency G q t - 1) := by
      have h1 : (T.card : ℤ) - (T_unit.card : ℤ) = ((T \ T_unit).card : ℤ) := by
        have hsub : T_unit ⊆ T := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have h1' : ((T \ T_unit).card : ℤ) = ∑ _t ∈ T \ T_unit, (1 : ℤ) := by simp
      rw [h1, h1']
      have hsplit := sum_sdiff_add_sum_inter T T_unit (fun t => deficiency G q t - 1)
      have hinter : T ∩ T_unit = T_unit := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      have hunit0 : ∑ t ∈ T_unit, (deficiency G q t - 1) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_filter] at ht; omega
      rw [hinter, hunit0, add_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at ht
      have hne1 : deficiency G q t ≠ 1 := fun h => ht.2 ⟨ht.1, h⟩
      have ht_low := hT_sub ht.1
      dsimp only [Low] at ht_low
      rw [lowSet, Finset.mem_filter] at ht_low
      dsimp only [G, q] at hne1 ht_low ⊢
      omega
    have hsum_T : ∑ t ∈ T, (deficiency G q t - 1) =
        (∑ t ∈ T, deficiency G q t) - (T.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hFpos := Fpos_eq_assumed S B i
    have hd_eq : (d : ℤ) = (q : ℤ) + 2 - (T.card : ℤ) := by
      have hpq : T.card ≤ q + 2 := by omega
      rw [Nat.cast_sub hpq]; push_cast; ring
    linarith
  -- Every hole w ∈ Holes has a neighbor in outside zero partners of each unit row t ∈ T_unit
  let outZero : _ → Finset V := fun t => (Finset.univ \ T).filter fun u => codeg G t u = 0
  have hhole_nbr : ∀ t ∈ T_unit, ∀ w ∈ Holes,
      ∃ u ∈ outZero t, G.Adj w u := by
    intro t ht w hw
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have hft : deficiency G q t = 1 := (Finset.mem_filter.mp ht).2
    have hdt : G.degree t = q := by unfold deficiency at hft; omega
    have hw_not_low : w ∉ Low := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
    have hw_not_NT : w ∉ NT := (Finset.mem_sdiff.mp hw).2
    have hdw : q + 1 ≤ G.degree w := by
      dsimp only [Low] at hw_not_low
      rw [lowSet, Finset.mem_filter] at hw_not_low
      dsimp only [G, q]
      unfold deficiency at hw_not_low
      by_contra hlt; exact hw_not_low ⟨Finset.mem_univ w, by omega⟩
    have hbad_le : (G.neighborFinset w \ outZero t).card ≤ q := by
      have hsub_bad : G.neighborFinset w \ outZero t ⊆
          (G.neighborFinset w).filter fun u => 0 < codeg G t u := by
        intro u hu
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
        refine Finset.mem_filter.mpr ⟨mem_nbr_of_adj hu.1, ?_⟩
        by_contra h0
        apply hu.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huT => ?_⟩,
          Nat.eq_zero_of_not_pos h0⟩
        exact hw_not_NT (Finset.mem_biUnion.mpr ⟨u, huT, mem_nbr_of_adj hu.1.symm⟩)
      have hmap : ∀ u ∈ (G.neighborFinset w).filter fun u => 0 < codeg G t u,
          ∃ x ∈ G.neighborFinset t, G.Adj u x := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hu.2
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
        exact ⟨x, mem_nbr_of_adj hx.1, hx.2⟩
      choose xf hxf_mem hxf_adj using fun u (hu : u ∈ (G.neighborFinset w).filter fun u =>
        0 < codeg G t u) => hmap u hu
      have hinj : ∀ u1 (hu1 : u1 ∈ (G.neighborFinset w).filter fun u => 0 < codeg G t u)
          u2 (hu2 : u2 ∈ (G.neighborFinset w).filter fun u => 0 < codeg G t u),
          xf u1 hu1 = xf u2 hu2 → u1 = u2 := by
        intro u1 hu1 u2 hu2 heq
        let x := xf u1 hu1
        have hx_not_w : w ≠ x := by
          intro hwx
          apply hw_not_NT
          refine Finset.mem_biUnion.mpr ⟨t, htT, ?_⟩
          rw [hwx]; exact hxf_mem u1 hu1
        have hcod1 : (G.neighborFinset w ∩ G.neighborFinset x).card ≤ 1 :=
          (S.ext i).c4free w x hx_not_w
        have hm1 : u1 ∈ G.neighborFinset w ∩ G.neighborFinset x :=
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu1).1,
            mem_nbr_of_adj (hxf_adj u1 hu1).symm⟩
        have hm2 : u2 ∈ G.neighborFinset w ∩ G.neighborFinset x := by
          rw [Finset.mem_inter]
          refine ⟨(Finset.mem_filter.mp hu2).1, mem_nbr_of_adj ?_⟩
          dsimp only [x]; rw [heq]; exact (hxf_adj u2 hu2).symm
        have hcard1 : (G.neighborFinset w ∩ G.neighborFinset x).card = 1 :=
          le_antisymm hcod1 (Finset.card_pos.mpr ⟨u1, hm1⟩)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        rw [ha, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      have hle_t : ((G.neighborFinset w).filter fun u => 0 < codeg G t u).card ≤
          (G.neighborFinset t).card := by
        refine Finset.card_le_card_of_injOn
          (fun u => if hu : u ∈ (G.neighborFinset w).filter fun u => 0 < codeg G t u
            then xf u hu else t) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe] at hu ⊢
          simp only [dite_eq_left hu]
          exact hxf_mem u hu
        · intro u1 hu1 u2 hu2 heq
          simp only [Finset.mem_coe] at hu1 hu2
          simp only [dite_eq_left hu1, dite_eq_left hu2] at heq
          exact hinj u1 hu1 u2 hu2 heq
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdt] at hle_t
      exact le_trans (Finset.card_le_card hsub_bad) hle_t
    have hpos_inter : 0 < (G.neighborFinset w ∩ outZero t).card := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset w) (outZero t)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_inter
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨u, hu.2, hu.1⟩
  -- Split `outZero t` into `outZero t ∩ (G.neighborFinset t ∩ L)` and `outZero t \
  -- (G.neighborFinset t ∩ L)`
  have hout_nonlight_le : ∀ t ∈ T_unit,
      (outZero t \ (G.neighborFinset t ∩ L)).card ≤ K_U := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have hft : deficiency G q t = 1 := (Finset.mem_filter.mp ht).2
    have hZ0 := Z0Mat_row_sum G (S.ext i).c4free q (Fintype.card_fin _) t
    have hout_card : ((outZero t).card : ℤ) = (d : ℤ) + cf G q t := by
      have hpart := sum_sdiff_add_sum_inter (Finset.univ : Finset V) T (fun w => Z0Mat G t w)
      rw [Finset.univ_inter] at hpart
      have hT_sum : ∑ w ∈ T, Z0Mat G t w = (T.card : ℚ) - 1 := by
        have hterm : ∀ w ∈ T, Z0Mat G t w = if w = t then (0 : ℚ) else 1 := fun w hw => by
          by_cases hwt : w = t
          · subst hwt; simp [Z0Mat]
          · have hcod : codeg G t w = 0 := hT_zc t htT w hw (Ne.symm hwt)
            simp [Z0Mat, Matrix.of_apply, Ne.symm hwt, hcod, hwt]
        rw [Finset.sum_congr rfl hterm]
        have h1 : (∑ w ∈ T, if w = t then (0 : ℚ) else 1) = ((T.erase t).card : ℚ) := by
          rw [← sum_sdiff_add_sum_inter T {t} (fun w => if w = t then (0 : ℚ) else 1)]
          have hinter : T ∩ {t} = {t} :=
            Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr htT)
          have hsdiff : T \ {t} = T.erase t := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
          rw [hinter, hsdiff, Finset.sum_singleton, ite_eq_left rfl, add_zero]
          rw [Finset.sum_congr rfl (fun w hw => ite_eq_right (Finset.mem_erase.mp hw).1)]
          simp
        rw [h1, Finset.card_erase_of_mem htT, Nat.cast_sub (Finset.card_pos.mpr ⟨t, htT⟩)]
        ring
      have hout_sum : ∑ w ∈ Finset.univ \ T, Z0Mat G t w = ((outZero t).card : ℚ) := by
        have hterm : ∀ w ∈ Finset.univ \ T, Z0Mat G t w = if codeg G t w = 0 then (1 : ℚ) else 0 :=
          fun w hw => by
            have htw : t ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ htT)
            simp [Z0Mat, Matrix.of_apply, htw]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      rw [hT_sum, hout_sum] at hpart
      have hd_eq : (d : ℚ) = (q : ℚ) + 2 - (T.card : ℚ) := by
        have hpq : T.card ≤ q + 2 := by omega
        rw [Nat.cast_sub hpq]; push_cast; ring
      have hq_eq : ((outZero t).card : ℚ) = (d : ℚ) + (cf G q t : ℚ) := by
        dsimp only [G, q] at hft hZ0 hpart hd_eq ⊢
        rw [hft] at hZ0
        simp only [Int.cast_one, mul_one] at hZ0
        linarith
      exact_mod_cast hq_eq
    have htri_le := triangular_light_neighbors_le S B i (hT_sub htT)
    have hinter_ge : (G.neighborFinset t ∩ L).card ≤
        (outZero t ∩ (G.neighborFinset t ∩ L)).card + 3 * B.C := by
      have hsub_tr : (G.neighborFinset t ∩ L) \ outZero t ⊆
          (G.neighborFinset t ∩ L).filter fun x => 0 < codeg G t x := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
        by_contra h0
        apply hx.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT => ?_⟩,
          Nat.eq_zero_of_not_pos h0⟩
        exact (Finset.mem_sdiff.mp (hT_nl hxT)).2 (Finset.mem_inter.mp hx.1).2
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset t ∩ L) (outZero t)
      have hc_tr := le_trans (Finset.card_le_card hsub_tr) htri_le
      rw [Finset.inter_comm (G.neighborFinset t ∩ L) (outZero t)] at hpart
      omega
    have hcf_le := cf_le_light_add S B i t
    have hpart_out := Finset.card_sdiff_add_card_inter (outZero t) (G.neighborFinset t ∩ L)
    zify at hinter_ge hpart_out hd_le
    dsimp only [G, q, d, K_U, L] at *
    omega
  -- Each l ∈ (Low \ T) ∩ NT has ≤ K_L hole neighbors
  have hl_holes_le : ∀ l ∈ (Low \ T) ∩ NT, (G.neighborFinset l ∩ Holes).card ≤ K_L := by
    intro l hl
    rw [Finset.mem_inter, Finset.mem_sdiff] at hl
    have hl_low : l ∈ Low := hl.1.1
    have hl_nT : l ∉ T := hl.1.2
    have hdl_le : G.degree l ≤ q := by
      dsimp only [Low] at hl_low
      rw [lowSet, Finset.mem_filter] at hl_low
      unfold deficiency at hl_low
      dsimp only [G, q] at *
      omega
    have hl_out := hT_out l (Finset.mem_sdiff.mpr ⟨hl_low, hl_nT⟩)
    have hpos_cod : ∀ t ∈ T.filter (fun t => 0 < codeg G l t),
        ∃ x ∈ G.neighborFinset l ∩ NT, G.Adj t x := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨x, hx⟩ := Finset.card_pos.mp ht.2
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
      refine ⟨x, Finset.mem_inter.mpr ⟨mem_nbr_of_adj hx.1, ?_⟩, hx.2⟩
      exact Finset.mem_biUnion.mpr ⟨t, ht.1, mem_nbr_of_adj hx.2⟩
    choose xf hxf_mem hxf_adj using
      fun t (ht : t ∈ T.filter fun t => 0 < codeg G l t) => hpos_cod t ht
    have hinj : ∀ t1 (ht1 : t1 ∈ T.filter fun t => 0 < codeg G l t)
        t2 (ht2 : t2 ∈ T.filter fun t => 0 < codeg G l t),
        xf t1 ht1 = xf t2 ht2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      by_contra hne
      have hcod := hT_zc t1 (Finset.mem_filter.mp ht1).1 t2 (Finset.mem_filter.mp ht2).1 hne
      have hx_mem : xf t1 ht1 ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        refine ⟨hxf_adj t1 ht1, ?_⟩
        rw [heq]; exact hxf_adj t2 ht2
      have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨_, hx_mem⟩
      dsimp only [G] at hpos
      omega
    have hNT_ge : (T.filter fun t => 0 < codeg G l t).card ≤ (G.neighborFinset l ∩ NT).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => if ht : t ∈ T.filter fun t => 0 < codeg G l t then xf t ht else l) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe] at ht ⊢
        simp only [dite_eq_left ht]
        exact hxf_mem t ht
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        simp only [dite_eq_left ht1, dite_eq_left ht2] at heq
        exact hinj t1 ht1 t2 ht2 heq
    have hsplit_T : (T.filter fun t => codeg G l t = 0).card +
        (T.filter fun t => 0 < codeg G l t).card = T.card := by
      have hpart := Finset.card_sdiff_add_card_inter T (T.filter fun t => codeg G l t = 0)
      have hsdiff : T \ (T.filter fun t => codeg G l t = 0) =
          T.filter fun t => 0 < codeg G l t := by
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.pos_iff_ne_zero]
        tauto
      have hinter : T ∩ (T.filter fun t => codeg G l t = 0) =
          T.filter fun t => codeg G l t = 0 :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hsdiff, hinter] at hpart; linarith
    have hdisj_HN : Disjoint (G.neighborFinset l ∩ Holes) (G.neighborFinset l ∩ NT) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
    have hsub_nbr : (G.neighborFinset l ∩ Holes) ∪ (G.neighborFinset l ∩ NT) ⊆
        G.neighborFinset l :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hsum_nbr := le_trans (Finset.card_le_card hsub_nbr)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree])
    rw [Finset.card_union_of_disjoint hdisj_HN] at hsum_nbr
    dsimp only [G, q, d, K_L] at *
    omega
  let T_light := T_unit.filter fun t =>
    Holes.card ≤ 2 * ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L), (G.neighborFinset l ∩ Holes).card
  have hT_light_le : T_light.card ≤ K_1 := by
    have hdisj_L : ∀ t1 ∈ T_light, ∀ t2 ∈ T_light, t1 ≠ t2 →
        Disjoint (outZero t1 ∩ (G.neighborFinset t1 ∩ L))
          (outZero t2 ∩ (G.neighborFinset t2 ∩ L)) := by
      intro t1 ht1 t2 ht2 hne
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have ht1T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1
      have ht2T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1
      have hcod := hT_zc t1 ht1T t2 ht2T hne
      have hl_mem : l ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hl1).2).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hl2).2).1⟩
      have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨l, hl_mem⟩
      dsimp only [G] at hpos
      omega
    have hbi_sub : T_light.biUnion (fun t => outZero t ∩ (G.neighborFinset t ∩ L)) ⊆
        (Low \ T) ∩ NT := by
      intro l hl
      rw [Finset.mem_biUnion] at hl
      obtain ⟨t, ht, hl_mem⟩ := hl
      have htT := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      rw [Finset.mem_inter, Finset.mem_inter] at hl_mem
      have hl_out := Finset.mem_filter.mp hl_mem.1
      have hl_nT : l ∉ T := (Finset.mem_sdiff.mp hl_out.1).2
      have hl_low : l ∈ Low := by
        have := hl_mem.2.2
        dsimp only [L] at this
        rw [lightSet, Finset.mem_filter] at this
        exact this.1
      have hl_NT : l ∈ NT := Finset.mem_biUnion.mpr ⟨t, htT, hl_mem.2.1⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl_low, hl_nT⟩, hl_NT⟩
    have hsum1 : T_light.card * Holes.card ≤
        2 * ∑ t ∈ T_light, ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L),
          (G.neighborFinset l ∩ Holes).card := by
      calc T_light.card * Holes.card
          = ∑ _t ∈ T_light, Holes.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ T_light, 2 * ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L),
              (G.neighborFinset l ∩ Holes).card := by
            refine Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
        _ = 2 * ∑ t ∈ T_light, ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L),
              (G.neighborFinset l ∩ Holes).card := by rw [← Finset.mul_sum]
    have hsum2 : ∑ t ∈ T_light, ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L),
          (G.neighborFinset l ∩ Holes).card ≤
        ∑ l ∈ (Low \ T) ∩ NT, (G.neighborFinset l ∩ Holes).card := by
      rw [← Finset.sum_biUnion hdisj_L]
      exact Finset.sum_le_sum_of_subset hbi_sub
    have hsum3 : ∑ l ∈ (Low \ T) ∩ NT, (G.neighborFinset l ∩ Holes).card ≤ eta * K_L := by
      calc ∑ l ∈ (Low \ T) ∩ NT, (G.neighborFinset l ∩ Holes).card
          ≤ ∑ _l ∈ (Low \ T) ∩ NT, K_L := Finset.sum_le_sum hl_holes_le
        _ = eta * K_L := by rw [Finset.sum_const, smul_eq_mul]
    have hH_pos : 0 < Holes.card := by
      have : 2 ≤ H_0 := le_max_left _ _
      omega
    have hmul_le : T_light.card * Holes.card ≤ K_1 * Holes.card := by
      have h123 : T_light.card * Holes.card ≤ 2 * (eta * K_L) :=
        le_trans hsum1 (le_trans (Nat.mul_le_mul_left 2 hsum2) (Nat.mul_le_mul_left 2 hsum3))
      calc T_light.card * Holes.card ≤ 2 * (eta * K_L) := h123
        _ ≤ 2 * (K_eta * Holes.card * K_L) := by gcongr
        _ = K_1 * Holes.card := by dsimp only [K_1]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hH_pos
  let U : _ → Finset V := fun t => outZero t \ (G.neighborFinset t ∩ L)
  let H_good : _ → Finset V := fun t => Holes.filter fun w => ∃ u ∈ U t, G.Adj w u
  have hH_good_ge : ∀ t ∈ T_unit \ T_light, Holes.card ≤ 2 * (H_good t).card := by
    intro t ht
    have ht_unit : t ∈ T_unit := (Finset.mem_sdiff.mp ht).1
    have ht_nlight : t ∉ T_light := (Finset.mem_sdiff.mp ht).2
    have ht_not_light : 2 * ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L),
        (G.neighborFinset l ∩ Holes).card < Holes.card := by
      by_contra hle; apply ht_nlight
      rw [Finset.mem_filter]
      exact ⟨ht_unit, by omega⟩
    have hsub_bad : Holes \ H_good t ⊆
        (outZero t ∩ (G.neighborFinset t ∩ L)).biUnion fun l => G.neighborFinset l ∩ Holes := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_filter] at hw
      obtain ⟨u, hu_out, hwu⟩ := hhole_nbr t ht_unit w hw.1
      have hu_not_U : u ∉ U t := fun huU => hw.2 ⟨hw.1, u, huU, hwu⟩
      have hu_L : u ∈ outZero t ∩ (G.neighborFinset t ∩ L) := by
        rw [Finset.mem_inter]
        refine ⟨hu_out, ?_⟩
        by_contra huL
        exact hu_not_U (Finset.mem_sdiff.mpr ⟨hu_out, huL⟩)
      exact Finset.mem_biUnion.mpr ⟨u, hu_L, Finset.mem_inter.mpr ⟨mem_nbr_of_adj hwu.symm, hw.1⟩⟩
    have hbad_le : (Holes \ H_good t).card ≤
        ∑ l ∈ outZero t ∩ (G.neighborFinset t ∩ L), (G.neighborFinset l ∩ Holes).card :=
      le_trans (Finset.card_le_card hsub_bad) Finset.card_biUnion_le
    have hpart := Finset.card_sdiff_add_card_inter Holes (H_good t)
    have hinter : Holes ∩ H_good t = H_good t :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hpart
    omega
  let RepCands := @Finset.filter _ (fun S => S ⊆ T_unit \ T_light ∧
      ∀ t1 ∈ S, ∀ t2 ∈ S, t1 ≠ t2 → Disjoint (U t1) (U t2))
    (Classical.decPred _) (T_unit \ T_light).powerset
  have hRepCands_ne : RepCands.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [RepCands, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨S_rep, hS_rep_mem, hS_rep_max⟩ :=
    Finset.exists_max_image RepCands Finset.card hRepCands_ne
  simp only [RepCands, Finset.mem_filter, Finset.mem_powerset] at hS_rep_mem
  rcases hS_rep_mem with ⟨hS_rep_sub, _, hS_rep_disj⟩
  have hS_rep_le4 : S_rep.card ≤ 4 :=
    hS_rep_card_le4 S i K_U Holes S_rep U H_good hS_rep_disj
      (fun t ht => hout_nonlight_le t (Finset.mem_sdiff.mp (hS_rep_sub ht)).1)
      (fun t ht => hH_good_ge t (hS_rep_sub ht))
      (fun t _ => Finset.filter_subset _ _)
      (fun t _ w hw => (Finset.mem_filter.mp hw).2)
      (le_trans (le_max_right _ _) hH_ge)
  let Conn := S_rep.biUnion U
  have hConn_card : Conn.card ≤ K_conn := by
    calc Conn.card ≤ ∑ t ∈ S_rep, (U t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ S_rep, K_U := Finset.sum_le_sum fun t ht =>
          hout_nonlight_le t (Finset.mem_sdiff.mp (hS_rep_sub ht)).1
      _ = S_rep.card * K_U := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * K_U := Nat.mul_le_mul_right _ hS_rep_le4
      _ ≤ K_conn := by dsimp only [K_conn]; omega
  have hT_diff_sub : T_unit \ T_light ⊆
      Conn.biUnion (fun u => T_unit.filter fun t => u ∈ outZero t) := by
    intro t ht
    have hdisj_or_ex : ∃ t' ∈ S_rep, ¬ Disjoint (U t) (U t') := by
      by_contra hno
      push Not at hno
      have hnew_mem : insert t S_rep ∈ RepCands := by
        simp only [RepCands, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨ht, hS_rep_sub⟩,
          Finset.insert_subset_iff.mpr ⟨ht, hS_rep_sub⟩, ?_⟩
        intro t1 ht1 t2 ht2 hne
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1 with rfl | ht1 <;> rcases ht2 with rfl | ht2
        · exact absurd rfl hne
        · exact hno t2 ht2
        · exact (hno t1 ht1).symm
        · exact hS_rep_disj t1 ht1 t2 ht2 hne
      have ht_not_S : t ∉ S_rep := fun htS =>
        Finset.not_disjoint_iff.mpr ?_ (hno t htS)
      · have hle := hS_rep_max (insert t S_rep) hnew_mem
        rw [Finset.card_insert_of_notMem ht_not_S] at hle
        omega
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
          have : 2 ≤ H_0 := le_max_left _ _; omega : 0 < Holes.card)
        have : (H_good t).Nonempty := Finset.card_pos.mp (by
          have := hH_good_ge t ht; omega)
        obtain ⟨w', hw'⟩ := this
        rw [Finset.mem_filter] at hw'
        exact hw'.2.imp fun u hu => ⟨hu.1, hu.1⟩
    obtain ⟨t', ht', hnd⟩ := hdisj_or_ex
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_biUnion.mpr ⟨t', ht', hu2⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, (Finset.mem_sdiff.mp hu1).1⟩⟩
  have hlow_conn : ((Conn ∩ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card ≤
      K_conn * K_out := by
    calc ((Conn ∩ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card
        ≤ ∑ u ∈ Conn ∩ Low, (T_unit.filter fun t => u ∈ outZero t).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Conn ∩ Low, K_out := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_inter] at hu
          obtain ⟨t', _, huU⟩ := Finset.mem_biUnion.mp hu.1
          have hu_nT : u ∉ T :=
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huU).1).1).2
          have hsub_u : T_unit.filter (fun t => u ∈ outZero t) ⊆
              T.filter fun t => codeg G u t = 0 := by
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_filter]
            refine ⟨(Finset.mem_filter.mp ht.1).1, ?_⟩
            rw [codeg_comm]
            exact (Finset.mem_filter.mp ht.2).2
          exact le_trans (Finset.card_le_card hsub_u)
            (hT_out u (Finset.mem_sdiff.mpr ⟨hu.2, hu_nT⟩))
      _ = (Conn ∩ Low).card * K_out := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Conn.card * K_out := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
      _ ≤ K_conn * K_out := Nat.mul_le_mul_right _ hConn_card
  have hTunit_diff_le : ((T_unit \ T_light).card : ℤ) ≤
      (K_conn * K_out + K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 : ℤ) +
        ∑ x ∈ X, deficiency G q x := by
    have hsplit_conn : ((Conn.biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) ≤
        (((Conn ∩ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) +
        (((Conn \ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) := by
      have hsub : Conn.biUnion (fun u => T_unit.filter fun t => u ∈ outZero t) ⊆
          (Conn ∩ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t) ∪
          (Conn \ Low).biUnion (fun u => T_unit.filter fun t => u ∈ outZero t) := by
        intro t ht
        rw [Finset.mem_biUnion] at ht
        obtain ⟨u, hu, ht_u⟩ := ht
        by_cases huL : u ∈ Low
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huL⟩, ht_u⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huL⟩, ht_u⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hle_diff : ((T_unit \ T_light).card : ℤ) ≤
        ((Conn.biUnion (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) := by
      exact_mod_cast Finset.card_le_card hT_diff_sub
    have hnonlow_conn : (((Conn \ Low).biUnion
        (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) ≤
        (K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 : ℤ) + ∑ x ∈ X, deficiency G q x :=
      hnonlow_conn_bound S B i T Conn K_conn hT_sub hT_zc hConn_card
    have hlow_conn_z : (((Conn ∩ Low).biUnion
        (fun u => T_unit.filter fun t => u ∈ outZero t)).card : ℤ) ≤ (K_conn * K_out : ℤ) := by
      exact_mod_cast hlow_conn
    linarith
  have hTunit_le : (T_unit.card : ℤ) ≤
      (K_1 + K_conn * K_out + K_conn * (4 + B.K0) + K_conn ^ 2 * B.K0 : ℤ) +
        ∑ x ∈ X, deficiency G q x := by
    have hpart := Finset.card_sdiff_add_card_inter T_unit T_light
    have hinter_le : (T_unit ∩ T_light).card ≤ K_1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hT_light_le
    have hq1 : (T_unit.card : ℤ) ≤ ((T_unit \ T_light).card : ℤ) + (K_1 : ℤ) := by
      exact_mod_cast (by omega : T_unit.card ≤ (T_unit \ T_light).card + K_1)
    linarith
  have h2a_le : 2 * (S.a i : ℤ) ≤ (K_extra : ℤ) := by
    have hh : (highSet G q).card ≤ B.C := B.hhigh_card i
    have hd_z : (d : ℤ) ≤ (K_d : ℤ) := by exact_mod_cast hd_le
    dsimp only [K_extra]
    push_cast
    linarith
  have ha_ge := S.ha i
  have h2k_gt : (K_extra : ℚ) + 2 < 2 * S.eps * (2 ^ (S.k i) : ℚ) := by
    have hki : M_k ≤ S.k i := by have := S.k_ge i; omega
    have hMk : ((K_extra : ℚ) + 2) / (2 * S.eps) ≤ (M_k : ℚ) - 2 := by
      have h1 : ((K_extra : ℚ) + 2) / (2 * S.eps) ≤
          (Nat.ceil (((K_extra : ℚ) + 2) / (2 * S.eps)) : ℚ) := Nat.le_ceil _
      have hMk_eq : (M_k : ℚ) = (Nat.ceil (((K_extra : ℚ) + 2) / (2 * S.eps)) : ℚ) + 2 := by
        dsimp only [M_k]; push_cast; ring
      linarith
    have hlt_pow : (S.k i : ℚ) < (2 ^ (S.k i) : ℚ) := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    have hMk_lt : (M_k : ℚ) - 2 < (2 ^ (S.k i) : ℚ) := by
      have h2Mk : 2 ≤ M_k := by dsimp only [M_k]; omega
      have hnat : M_k - 2 < S.k i := by omega
      have h1 : ((M_k - 2 : ℕ) : ℚ) < (S.k i : ℚ) := Nat.cast_lt.mpr hnat
      rw [Nat.cast_sub h2Mk] at h1
      push_cast at h1
      linarith
    have heps_pos : (0 : ℚ) < 2 * S.eps := mul_pos two_pos S.heps_pos
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hMk hMk_lt) heps_pos
    rw [mul_div_cancel₀ _ (ne_of_gt heps_pos)] at hmul
    exact hmul
  have h2a_q : 2 * (S.a i : ℚ) ≤ (K_extra : ℚ) := by exact_mod_cast h2a_le
  linarith

lemma packing_size_eq_q (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ (K_out I0 : ℕ), ∀ i, I0 ≤ i →
      ∃ T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T ⊆ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ ∧
        IsZeroCodegSet (S.G i) T ∧
        T.card = S.q i ∧
        (∀ w ∈ lowSet (S.G i) (S.q i) \ T,
          (T.filter fun t => codeg (S.G i) w t = 0).card ≤ K_out) := by
  obtain ⟨K_d, K_out, I_bp, hbp⟩ := exists_bounded_packing S B
  obtain ⟨H_0, I_hc, hhc⟩ := hole_count_contradiction S B K_d K_out 2
  let M_k : ℕ := Nat.ceil (((H_0 + B.C : ℚ)) / (2 * S.eps)) + 2
  refine ⟨K_out, max (max I_bp I_hc) M_k, fun i hi => ?_⟩
  obtain ⟨T, hT_nl, hT_zc, hT_le_q, hd_le, hT_out⟩ :=
    hbp i (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi))
  refine ⟨T, hT_nl, hT_zc, ?_, hT_out⟩
  by_contra hne
  have hd_ge3 : 3 ≤ S.q i + 2 - T.card := by omega
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let NT := T.biUnion fun t => G.neighborFinset t
  let Holes := (Finset.univ \ Low) \ NT
  let X := Low \ T
  let eta := (X ∩ NT).card
  have hT_sub : T ⊆ Low := Finset.Subset.trans hT_nl Finset.sdiff_subset
  -- Count |Finset.univ \ Low| = (q^2 + q + 2) - |Low| = Holes.card + |(Finset.univ \ Low) ∩ NT|
  have hdisj_NT : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 →
      Disjoint (G.neighborFinset t1) (G.neighborFinset t2) := fun t1 ht1 t2 ht2 hne' => by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hcod := hT_zc t1 ht1 t2 ht2 hne'
    have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
    dsimp only [G] at hcod hpos
    omega
  have hNT_card : NT.card = ∑ t ∈ T, G.degree t := by
    rw [Finset.card_biUnion hdisj_NT]
    refine Finset.sum_congr rfl fun t _ => SimpleGraph.card_neighborFinset_eq_degree G t
  have hNT_split : NT.card = (NT ∩ Low).card + (NT \ Low).card := by
    have h := Finset.card_sdiff_add_card_inter NT Low
    omega
  have hNT_Low_ge : eta ≤ (NT ∩ Low).card := by
    refine Finset.card_le_card ?_
    intro w hw
    rw [Finset.mem_inter] at hw ⊢
    exact ⟨hw.2, (Finset.mem_sdiff.mp hw.1).1⟩
  have hHoles_eq : Holes.card = (q ^ 2 + q + 2) - Low.card - (NT \ Low).card := by
    have hsub : NT \ Low ⊆ Finset.univ \ Low :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have h1 : Holes = (Finset.univ \ Low) \ (NT \ Low) := by
      ext w; simp only [Holes, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hNT_val : (NT.card : ℤ) = (T.card : ℤ) * ((q : ℤ) + 1) - ∑ t ∈ T, deficiency G q t := by
    rw [hNT_card, Nat.cast_sum]
    have hterm : ∀ t ∈ T, (G.degree t : ℤ) = (q : ℤ) + 1 - deficiency G q t := fun t _ => by
      unfold deficiency; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hFpos_eq := Fpos_eq_assumed S B i
  have hFpos_ge : (Low.card : ℤ) + (∑ t ∈ T, (deficiency G q t - 1)) ≤ (Fpos G q : ℤ) := by
    have h1 : (Fpos G q : ℤ) = ∑ v ∈ Low, deficiency G q v := by
      unfold Fpos
      rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ Low)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [Low] at hv
        rw [lowSet, Finset.mem_filter] at hv
        have hv2 : 0 < deficiency G q v := hv.2
        exact Int.toNat_of_nonneg (le_of_lt hv2)
      · intro v _ hv
        dsimp only [Low] at hv
        rw [lowSet, Finset.mem_filter] at hv
        have : deficiency G q v ≤ 0 := by
          by_contra hgt
          exact hv ⟨Finset.mem_univ v, lt_of_not_ge hgt⟩
        rw [Int.toNat_of_nonpos this]
        rfl
    have hpart := sum_sdiff_add_sum_inter Low T (fun v => deficiency G q v)
    rw [Finset.inter_eq_right.mpr hT_sub] at hpart
    have hX_ge : (X.card : ℤ) ≤ ∑ x ∈ X, deficiency G q x := by
      have hcard : (X.card : ℤ) = ∑ _x ∈ X, (1 : ℤ) := by simp
      rw [hcard]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_low := (Finset.mem_sdiff.mp hx).1
      dsimp only [Low] at hx_low
      rw [lowSet, Finset.mem_filter] at hx_low; dsimp only [G, q] at hx_low ⊢; omega
    have hLow_eq : (Low.card : ℤ) = (X.card : ℤ) + (T.card : ℤ) := by
      have h := Finset.card_sdiff_add_card_inter Low T
      rw [Finset.inter_eq_right.mpr hT_sub] at h
      exact_mod_cast (by omega : Low.card = (Low \ T).card + T.card)
    have hsumT : ∑ t ∈ T, (deficiency G q t - 1) = (∑ t ∈ T, deficiency G q t) - (T.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hHoles_ge : 2 * (S.a i : ℤ) + (eta : ℤ) - ((highSet G q).card : ℤ) ≤ (Holes.card : ℤ) := by
    have hsub1 : Low.card ≤ q ^ 2 + q + 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Low
    have hsub2 : (NT \ Low).card ≤ (q ^ 2 + q + 2) - Low.card := by
      have h := Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Finset.subset_univ NT) (Finset.Subset.refl Low))
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (q ^ 2 + q + 2))) Low
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hH_z : (Holes.card : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 2 - (Low.card : ℤ) -
        ((NT \ Low).card : ℤ) := by
      rw [hHoles_eq, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
      push_cast; ring
    have hT_z : (T.card : ℤ) ≤ (q : ℤ) := by exact_mod_cast hT_le_q
    have hd_z : (3 : ℤ) ≤ (q : ℤ) + 2 - (T.card : ℤ) := by
      have hq_le : T.card ≤ q + 2 := by dsimp only [q]; omega
      have h1 : (3 : ℤ) ≤ ((q + 2 - T.card : ℕ) : ℤ) := by exact_mod_cast hd_ge3
      rw [Nat.cast_sub hq_le] at h1
      push_cast at h1
      exact h1
    have hsumT : ∑ t ∈ T, (deficiency G q t - 1) = (∑ t ∈ T, deficiency G q t) - (T.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hq_ge1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num : 1 ≤ 4)
    have hmul_le : ((q : ℤ) + 2 - (T.card : ℤ)) * (q : ℤ) ≥ 3 * (q : ℤ) := by nlinarith
    have hsumT_nonneg : 0 ≤ ∑ t ∈ T, (deficiency G q t - 1) := by
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_low := hT_sub ht
      dsimp only [Low] at ht_low
      rw [lowSet, Finset.mem_filter] at ht_low
      have ht2 : 0 < deficiency G q t := ht_low.2
      omega
    have hmul_ge0 : ((q : ℤ) - 1 - (T.card : ℤ)) * (q : ℤ) ≥ 0 := by
      have hq_ge0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
      have hsub_ge0 : (0 : ℤ) ≤ (q : ℤ) - 1 - (T.card : ℤ) := by linarith only [hd_z]
      exact mul_nonneg hsub_ge0 hq_ge0
    have hFpos_eq' : (Fpos G q : ℤ) =
        2 * (q : ℤ) + 2 - 2 * (S.a i : ℤ) + ((highSet G q).card : ℤ) := hFpos_eq
    linarith only [hH_z, hFpos_eq', hFpos_ge, hNT_val, hNT_split, hNT_Low_ge, hsumT,
      hsumT_nonneg, hmul_ge0,
      show (T.card : ℤ) * ((q : ℤ) + 1) = (T.card : ℤ) * (q : ℤ) + (T.card : ℤ) by ring,
      show ((q : ℤ) - 1 - (T.card : ℤ)) * (q : ℤ) =
        (q : ℤ) ^ 2 - (q : ℤ) - (T.card : ℤ) * (q : ℤ) by ring]
  have h2a_gt : (H_0 + B.C : ℚ) < 2 * (S.a i : ℚ) := by
    have ha := S.ha i
    have hki : M_k ≤ S.k i := by have := S.k_ge i; omega
    have hMk : ((H_0 + B.C : ℚ)) / (2 * S.eps) ≤ (M_k : ℚ) - 2 := by
      calc ((H_0 + B.C : ℚ)) / (2 * S.eps)
          ≤ (Nat.ceil (((H_0 + B.C : ℚ)) / (2 * S.eps)) : ℚ) := Nat.le_ceil _
        _ ≤ (M_k : ℚ) - 2 := by dsimp only [M_k]; push_cast; linarith
    have hlt_pow : (S.k i : ℚ) < (2 ^ (S.k i) : ℚ) := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    have hMk_lt : (M_k : ℚ) - 2 < (2 ^ (S.k i) : ℚ) := by
      have h2Mk : 2 ≤ M_k := by dsimp only [M_k]; omega
      have hnat : M_k - 2 < S.k i := by omega
      have h1 : ((M_k - 2 : ℕ) : ℚ) < (S.k i : ℚ) := Nat.cast_lt.mpr hnat
      rw [Nat.cast_sub h2Mk] at h1
      push_cast at h1
      linarith
    have heps_pos : (0 : ℚ) < 2 * S.eps := mul_pos two_pos S.heps_pos
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hMk hMk_lt) heps_pos
    rw [mul_div_cancel₀ _ (ne_of_gt heps_pos)] at hmul
    linarith
  have hh_le : (highSet G q).card ≤ B.C := B.hhigh_card i
  have h2a_int : H_0 + B.C < 2 * S.a i := by
    have : ((H_0 + B.C : ℕ) : ℚ) < ((2 * S.a i : ℕ) : ℚ) := by push_cast; exact h2a_gt
    exact_mod_cast this
  have hH_ge : H_0 ≤ Holes.card := by omega
  have heta_le : eta ≤ 2 * Holes.card := by omega
  exact hhc i (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi))
    T hT_nl hT_zc hT_le_q hd_le hT_out hH_ge heta_le

lemma replaceNbrs_phi_ineq {k : ℕ} (E : ExtremizerAt k)
    (v : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))
    (U : Finset (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))) (hvU : v ∉ U)
    (hU : IsZeroCodegSet E.G U) (hdeg : U.card = E.G.degree v) :
    (∑ w ∈ U \ E.G.neighborFinset v, (2 * (E.G.degree w : ℤ) + 1)) +
      (∑ w ∈ E.G.neighborFinset v \ U, (1 - 2 * (E.G.degree w : ℤ))) +
      2 * ((E.G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U).card : ℤ) -
      2 * (triCount E.G v : ℤ) ≥ 0 := by
  let G := E.G
  let G' := replaceNbrs G v U hvU
  have hfree : C4Free G' := replaceNbrs_c4free G E.c4free v U hvU hU
  have hed : G'.edgeFinset.card = G.edgeFinset.card := by
    have h := replaceNbrs_card_edges G v U hvU
    dsimp only [G, G'] at h ⊢
    rw [hdeg] at h
    omega
  have hphi := E.phiMin G' hfree hed
  have hdeg_sq : (∑ w : _, (G'.degree w : ℤ) ^ 2) - (∑ w : _, (G.degree w : ℤ) ^ 2) =
      (∑ w ∈ U \ G.neighborFinset v, (2 * (G.degree w : ℤ) + 1)) +
      (∑ w ∈ G.neighborFinset v \ U, (1 - 2 * (G.degree w : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ w : _, (G'.degree w : ℤ) ^ 2 - (G.degree w : ℤ) ^ 2 =
        if w ∈ U \ G.neighborFinset v then 2 * (G.degree w : ℤ) + 1
        else if w ∈ G.neighborFinset v \ U then 1 - 2 * (G.degree w : ℤ) else 0 := by
      intro w
      by_cases hwv : w = v
      · subst hwv
        have hdv : G'.degree w = U.card := replaceNbrs_degree_v G w U hvU
        have h1 : w ∉ U \ G.neighborFinset w := fun h => hvU (Finset.mem_sdiff.mp h).1
        have h2 : w ∉ G.neighborFinset w \ U := fun h =>
          G.loopless.irrefl w (adj_of_mem_nbr (Finset.mem_sdiff.mp h).1)
        rw [ite_eq_right h1, ite_eq_right h2, hdv, hdeg, sub_self]
      · have hdw := replaceNbrs_degree_ne G v U hvU hwv
        by_cases hwU : w ∈ U <;> by_cases hwa : G.Adj w v
        · have h1 : w ∉ U \ G.neighborFinset v := fun h =>
            (Finset.mem_sdiff.mp h).2 (mem_nbr_of_adj hwa.symm)
          have h2 : w ∉ G.neighborFinset v \ U := fun h => (Finset.mem_sdiff.mp h).2 hwU
          rw [ite_eq_right h1, ite_eq_right h2, hdw, ite_eq_left hwa, ite_eq_left hwU]; ring
        · have h1 : w ∈ U \ G.neighborFinset v :=
            Finset.mem_sdiff.mpr ⟨hwU, fun h => hwa (adj_of_mem_nbr h).symm⟩
          rw [ite_eq_left h1, hdw, ite_eq_right hwa, ite_eq_left hwU]; ring
        · have h1 : w ∉ U \ G.neighborFinset v := fun h => hwU (Finset.mem_sdiff.mp h).1
          have h2 : w ∈ G.neighborFinset v \ U :=
            Finset.mem_sdiff.mpr ⟨mem_nbr_of_adj hwa.symm, hwU⟩
          rw [ite_eq_right h1, ite_eq_left h2, hdw, ite_eq_left hwa, ite_eq_right hwU]; ring
        · have h1 : w ∉ U \ G.neighborFinset v := fun h => hwU (Finset.mem_sdiff.mp h).1
          have h2 : w ∉ G.neighborFinset v \ U := fun h =>
            hwa (adj_of_mem_nbr (Finset.mem_sdiff.mp h).1).symm
          rw [ite_eq_right h1, ite_eq_right h2, hdw, ite_eq_right hwa, ite_eq_right hwU]; ring
    rw [Finset.sum_congr rfl fun w _ => hterm w]
    have hdisj : Disjoint (U \ G.neighborFinset v) (G.neighborFinset v \ U) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have h1 : ∀ w : _, (if w ∈ U \ G.neighborFinset v then 2 * (G.degree w : ℤ) + 1
        else if w ∈ G.neighborFinset v \ U then 1 - 2 * (G.degree w : ℤ) else 0) =
        (if w ∈ U \ G.neighborFinset v then 2 * (G.degree w : ℤ) + 1 else 0) +
        (if w ∈ G.neighborFinset v \ U then 1 - 2 * (G.degree w : ℤ) else 0) := by
      intro w
      by_cases hA : w ∈ U \ G.neighborFinset v
      · have hB : w ∉ G.neighborFinset v \ U := Finset.disjoint_left.mp hdisj hA
        rw [ite_eq_left hA, ite_eq_left hA, ite_eq_right hB, add_zero]
      · rw [ite_eq_right hA, ite_eq_right hA, zero_add]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_add_distrib]
  -- Now compare N3 G' and N3 G:
  have hN3_le : (N3 G' : ℤ) - (N3 G : ℤ) =
      ((G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U).card : ℤ) - (triCount G v : ℤ) := by
    let T3_G := Finset.univ.powersetCard 3 |>.filter fun t =>
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y
    let T3_G' := Finset.univ.powersetCard 3 |>.filter fun t =>
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G'.Adj x y
    have hpartG := Finset.card_filter_add_card_filter_not (s := T3_G) (fun t => v ∈ t)
    have hpartG' := Finset.card_filter_add_card_filter_not (s := T3_G') (fun t => v ∈ t)
    have hno_v : (T3_G.filter fun t => v ∉ t) = (T3_G'.filter fun t => v ∉ t) := by
      ext t
      simp only [T3_G, T3_G', Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      constructor
      · rintro ⟨⟨hc, hadj⟩, hnv⟩
        refine ⟨⟨hc, fun x hx y hy hxy => ?_⟩, hnv⟩
        have hxv : x ≠ v := fun h => hnv (h ▸ hx)
        have hyv : y ≠ v := fun h => hnv (h ▸ hy)
        simpa [G', replaceNbrs, hxv, hyv] using hadj x hx y hy hxy
      · rintro ⟨⟨hc, hadj⟩, hnv⟩
        refine ⟨⟨hc, fun x hx y hy hxy => ?_⟩, hnv⟩
        have hxv : x ≠ v := fun h => hnv (h ▸ hx)
        have hyv : y ≠ v := fun h => hnv (h ▸ hy)
        simpa [G', replaceNbrs, hxv, hyv] using hadj x hx y hy hxy
    have htriG : (T3_G.filter fun t => v ∈ t).card = triCount G v := by
      unfold triCount
      symm
      refine Finset.card_bij (fun e _ => insert v e.toFinset) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp he.1
        have hne_ab : a ≠ b := G.ne_of_adj hab
        have hva : G.Adj v a := he.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
        have hvb : G.Adj v b := he.2 b (Sym2.mem_iff.mpr (Or.inr rfl))
        have hv_ne : v ∉ s(a, b).toFinset := fun hv => by
          rw [Sym2.mem_toFinset] at hv
          exact G.loopless.irrefl v (he.2 v hv)
        have hcard3 : (insert v s(a, b).toFinset).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_ne,
            Sym2.card_toFinset_of_not_isDiag s(a, b) (G.not_isDiag_of_mem_edgeSet he.1)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, ?_⟩,
          Finset.mem_insert_self v _⟩
        intro x hx y hy hxy
        rw [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hva
        · exact hvb
        · exact hva.symm
        · exact absurd rfl hxy
        · exact hab
        · exact hvb.symm
        · exact hab.symm
        · exact absurd rfl hxy
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2
        have hv1 : v ∉ e1.toFinset := fun hv =>
          G.loopless.irrefl v (he1.2 v (Sym2.mem_toFinset.mp hv))
        have hv2 : v ∉ e2.toFinset := fun hv =>
          G.loopless.irrefl v (he2.2 v (Sym2.mem_toFinset.mp hv))
        have hto : e1.toFinset = e2.toFinset := by
          have := congrArg (fun s => Finset.erase s v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        induction e1 using Sym2.ind with | _ a1 b1 =>
        induction e2 using Sym2.ind with | _ a2 b2 =>
        have ha1 : a1 ∈ s(a2, b2).toFinset := by
          rw [← hto, Sym2.mem_toFinset]; exact Sym2.mem_iff.mpr (Or.inl rfl)
        have hb1 : b1 ∈ s(a2, b2).toFinset := by
          rw [← hto, Sym2.mem_toFinset]; exact Sym2.mem_iff.mpr (Or.inr rfl)
        have hne1 : a1 ≠ b1 := G.ne_of_adj (G.mem_edgeSet.mp he1.1)
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at ht
        have hcard2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem ht.2, ht.1.1.2]
        obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp hcard2
        refine ⟨s(a, b), ?_, ?_⟩
        · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          have ha_er : a ∈ t.erase v := by rw [htab]; simp
          have hb_er : b ∈ t.erase v := by rw [htab]; simp
          have ha_t : a ∈ t := (Finset.mem_erase.mp ha_er).2
          have hb_t : b ∈ t := (Finset.mem_erase.mp hb_er).2
          have hav : a ≠ v := (Finset.mem_erase.mp ha_er).1
          have hbv : b ≠ v := (Finset.mem_erase.mp hb_er).1
          refine ⟨G.mem_edgeSet.mpr (ht.1.2 a ha_t b hb_t hab), fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact ht.1.2 v ht.2 u ha_t hav.symm
          · exact ht.1.2 v ht.2 u hb_t hbv.symm
        · have hto : s(a, b).toFinset = t.erase v := by
            rw [htab]; ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [hto, Finset.insert_erase ht.2]
    have htriG' : (T3_G'.filter fun t => v ∈ t).card =
        (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U).card := by
      symm
      refine Finset.card_bij (fun e _ => insert v e.toFinset) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp he.1
        have haU : a ∈ U := he.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
        have hbU : b ∈ U := he.2 b (Sym2.mem_iff.mpr (Or.inr rfl))
        have hv_ne : v ∉ s(a, b).toFinset := fun hv =>
          hvU (he.2 v (Sym2.mem_toFinset.mp hv))
        have hcard3 : (insert v s(a, b).toFinset).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_ne,
            Sym2.card_toFinset_of_not_isDiag s(a, b) (G.not_isDiag_of_mem_edgeSet he.1)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, ?_⟩,
          Finset.mem_insert_self v _⟩
        intro x hx y hy hxy
        rw [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff] at hx hy
        have hav : a ≠ v := fun h => hvU (h ▸ haU)
        have hbv : b ≠ v := fun h => hvU (h ▸ hbU)
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · rw [replaceNbrs_adj, ite_eq_left rfl]; exact haU
        · rw [replaceNbrs_adj, ite_eq_left rfl]; exact hbU
        · rw [replaceNbrs_adj, ite_eq_right hav, ite_eq_left rfl]; exact haU
        · exact absurd rfl hxy
        · rw [replaceNbrs_adj, ite_eq_right hav, ite_eq_right hbv]; exact hab
        · rw [replaceNbrs_adj, ite_eq_right hbv, ite_eq_left rfl]; exact hbU
        · rw [replaceNbrs_adj, ite_eq_right hbv, ite_eq_right hav]; exact hab.symm
        · exact absurd rfl hxy
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2
        have hv1 : v ∉ e1.toFinset := fun hv => hvU (he1.2 v (Sym2.mem_toFinset.mp hv))
        have hv2 : v ∉ e2.toFinset := fun hv => hvU (he2.2 v (Sym2.mem_toFinset.mp hv))
        have hto : e1.toFinset = e2.toFinset := by
          have := congrArg (fun s => Finset.erase s v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        induction e1 using Sym2.ind with | _ a1 b1 =>
        induction e2 using Sym2.ind with | _ a2 b2 =>
        have ha1 : a1 ∈ s(a2, b2).toFinset := by
          rw [← hto, Sym2.mem_toFinset]; exact Sym2.mem_iff.mpr (Or.inl rfl)
        have hb1 : b1 ∈ s(a2, b2).toFinset := by
          rw [← hto, Sym2.mem_toFinset]; exact Sym2.mem_iff.mpr (Or.inr rfl)
        have hne1 : a1 ≠ b1 := G.ne_of_adj (G.mem_edgeSet.mp he1.1)
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at ht
        have hcard2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem ht.2, ht.1.1.2]
        obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp hcard2
        have ha_er : a ∈ t.erase v := by rw [htab]; simp
        have hb_er : b ∈ t.erase v := by rw [htab]; simp
        have ha_t : a ∈ t := (Finset.mem_erase.mp ha_er).2
        have hb_t : b ∈ t := (Finset.mem_erase.mp hb_er).2
        have hav : a ≠ v := (Finset.mem_erase.mp ha_er).1
        have hbv : b ≠ v := (Finset.mem_erase.mp hb_er).1
        have haU : a ∈ U := by
          have h := ht.1.2 v ht.2 a ha_t hav.symm
          rwa [replaceNbrs_adj, ite_eq_left rfl] at h
        have hbU : b ∈ U := by
          have h := ht.1.2 v ht.2 b hb_t hbv.symm
          rwa [replaceNbrs_adj, ite_eq_left rfl] at h
        have habG : G.Adj a b := by
          have h := ht.1.2 a ha_t b hb_t hab
          rwa [replaceNbrs_adj, ite_eq_right hav, ite_eq_right hbv] at h
        refine ⟨s(a, b), ?_, ?_⟩
        · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨G.mem_edgeSet.mpr habG, fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl <;> assumption
        · have hto : s(a, b).toFinset = t.erase v := by
            rw [htab]; ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [hto, Finset.insert_erase ht.2]
    have hno_eq : (T3_G.filter fun t => v ∉ t).card = (T3_G'.filter fun t => v ∉ t).card :=
      congrArg Finset.card hno_v
    have hN3G : N3 G = T3_G.card := by
      unfold N3; dsimp only [T3_G]; congr 1; ext t; simp only [Finset.mem_filter]
    have hN3G' : N3 G' = T3_G'.card := by
      unfold N3; dsimp only [T3_G']; congr 1; ext t; simp only [Finset.mem_filter]
    rw [hN3G, hN3G']
    omega
  unfold phi at hphi
  have hphi_z : (∑ w : _, (G.degree w : ℤ) ^ 2) + 2 * (N3 G : ℤ) ≤
      (∑ w : _, (G'.degree w : ℤ) ^ 2) + 2 * (N3 G' : ℤ) := by
    exact_mod_cast hphi
  linarith

lemma phi_replace_X {k : ℕ} (E : ExtremizerAt k)
    (T : Finset (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))) (hT_zc : IsZeroCodegSet E.G T)
    (hT_card : T.card = 4 ^ k)
    {x : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2)} (hxT : x ∉ T)
    (hfx : deficiency E.G (4 ^ k) x = 1) :
    let tau : ℤ := ∑ t ∈ T, (deficiency E.G (4 ^ k) t - 1)
    let eT : ℤ := ((E.G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card : ℤ)
    tau + (triCount E.G x : ℤ) ≤
      cf E.G (4 ^ k) x - ((E.G.neighborFinset x ∩ T).card : ℤ) + eT := by
  let G := E.G
  let q := 4 ^ k
  have hdx : G.degree x = q := by dsimp only [G, q] at hfx ⊢; unfold deficiency at hfx; omega
  have hineq := replaceNbrs_phi_ineq E x T hxT hT_zc (by rw [hT_card, hdx])
  have hdeg_sum : (∑ w ∈ T \ G.neighborFinset x, (2 * (G.degree w : ℤ) + 1)) +
      (∑ w ∈ G.neighborFinset x \ T, (1 - 2 * (G.degree w : ℤ))) =
      2 * (cf G q x - (∑ t ∈ T, (deficiency G q t - 1)) -
        ((G.neighborFinset x ∩ T).card : ℤ)) := by
    have hdeg_f : ∀ w, (G.degree w : ℤ) = (q : ℤ) + 1 - deficiency G q w := fun w => by
      unfold deficiency; ring
    have h1 : ∑ w ∈ T \ G.neighborFinset x, (2 * (G.degree w : ℤ) + 1) =
        ((T \ G.neighborFinset x).card : ℤ) * (2 * (q : ℤ) + 3) -
          2 * ∑ w ∈ T \ G.neighborFinset x, deficiency G q w := by
      have ht : ∀ w ∈ T \ G.neighborFinset x,
          2 * (G.degree w : ℤ) + 1 = (2 * (q : ℤ) + 3) - 2 * deficiency G q w := fun w _ => by
        rw [hdeg_f w]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : ∑ w ∈ G.neighborFinset x \ T, (1 - 2 * (G.degree w : ℤ)) =
        ((G.neighborFinset x \ T).card : ℤ) * (1 - 2 * ((q : ℤ) + 1)) +
          2 * ∑ w ∈ G.neighborFinset x \ T, deficiency G q w := by
      have ht : ∀ w ∈ G.neighborFinset x \ T,
          1 - 2 * (G.degree w : ℤ) = (1 - 2 * ((q : ℤ) + 1)) + 2 * deficiency G q w := fun w _ => by
        rw [hdeg_f w]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hcard_eq : (T \ G.neighborFinset x).card = (G.neighborFinset x \ T).card := by
      have hc1 := Finset.card_sdiff_add_card_inter T (G.neighborFinset x)
      have hc2 := Finset.card_sdiff_add_card_inter (G.neighborFinset x) T
      rw [Finset.inter_comm T (G.neighborFinset x), hT_card] at hc1
      rw [SimpleGraph.card_neighborFinset_eq_degree G x, hdx] at hc2
      omega
    have hc1 : (T \ G.neighborFinset x).card + (G.neighborFinset x ∩ T).card = q := by
      have hc := Finset.card_sdiff_add_card_inter T (G.neighborFinset x)
      rw [Finset.inter_comm, hT_card] at hc
      exact hc
    have hcf_split :=
      sum_sdiff_add_sum_inter (G.neighborFinset x) T (fun w => deficiency G q w)
    have hT_split :=
      sum_sdiff_add_sum_inter T (G.neighborFinset x) (fun w => deficiency G q w)
    rw [Finset.inter_comm (G.neighborFinset x) T] at hcf_split
    have hsumT : ∑ t ∈ T, (deficiency G q t - 1) =
        (∑ t ∈ T, deficiency G q t) - (q : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card]
    change (∑ w ∈ T \ G.neighborFinset x, (2 * (G.degree w : ℤ) + 1)) +
      (∑ w ∈ G.neighborFinset x \ T, (1 - 2 * (G.degree w : ℤ))) = _
    rw [h1, h2, ← hcard_eq]
    have hcf_def : cf G q x = ∑ w ∈ G.neighborFinset x, deficiency G q w := rfl
    have hcz : ((T \ G.neighborFinset x).card : ℤ) =
        (q : ℤ) - ((G.neighborFinset x ∩ T).card : ℤ) := by
      have hsub_le : (G.neighborFinset x ∩ T).card ≤ q := by omega
      rw [← Nat.cast_sub hsub_le]
      exact_mod_cast (by omega : (T \ G.neighborFinset x).card = q - (G.neighborFinset x ∩ T).card)
    linarith
  rw [hdeg_sum] at hineq
  linarith

lemma phi_replace_T_deep {k : ℕ} (E : ExtremizerAt k)
    (T : Finset (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))) (hT_zc : IsZeroCodegSet E.G T)
    (hT_card : T.card = 4 ^ k)
    {t : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2)} (htT : t ∈ T)
    (hft : deficiency E.G (4 ^ k) t = 2) :
    let tau : ℤ := ∑ u ∈ T, (deficiency E.G (4 ^ k) u - 1)
    let eT : ℤ := ((E.G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card : ℤ)
    let dT : ℤ := ((E.G.neighborFinset t ∩ T).card : ℤ)
    tau + (triCount E.G t : ℤ) ≤ 1 + cf E.G (4 ^ k) t + eT - 2 * dT := by
  let G := E.G
  let q := 4 ^ k
  have hdt : G.degree t = q - 1 := by
    dsimp only [G, q] at hft ⊢; unfold deficiency at hft; omega
  let U := T.erase t
  have hU_card : U.card = G.degree t := by
    rw [Finset.card_erase_of_mem htT, hT_card, hdt]
  have hU_zc : IsZeroCodegSet G U := fun u hu v hv huv =>
    hT_zc u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv) huv
  have hineq := replaceNbrs_phi_ineq E t U (Finset.notMem_erase t T) hU_zc hU_card
  have hdeg_sum : (∑ w ∈ U \ G.neighborFinset t, (2 * (G.degree w : ℤ) + 1)) +
      (∑ w ∈ G.neighborFinset t \ U, (1 - 2 * (G.degree w : ℤ))) =
      2 * (1 + cf G q t - (∑ u ∈ T, (deficiency G q u - 1)) -
        ((G.neighborFinset t ∩ T).card : ℤ)) := by
    have hdeg_f : ∀ w, (G.degree w : ℤ) = (q : ℤ) + 1 - deficiency G q w := fun w => by
      unfold deficiency; ring
    have h1 : ∑ w ∈ U \ G.neighborFinset t, (2 * (G.degree w : ℤ) + 1) =
        ((U \ G.neighborFinset t).card : ℤ) * (2 * (q : ℤ) + 3) -
          2 * ∑ w ∈ U \ G.neighborFinset t, deficiency G q w := by
      have ht : ∀ w ∈ U \ G.neighborFinset t,
          2 * (G.degree w : ℤ) + 1 = (2 * (q : ℤ) + 3) - 2 * deficiency G q w := fun w _ => by
        rw [hdeg_f w]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : ∑ w ∈ G.neighborFinset t \ U, (1 - 2 * (G.degree w : ℤ)) =
        ((G.neighborFinset t \ U).card : ℤ) * (1 - 2 * ((q : ℤ) + 1)) +
          2 * ∑ w ∈ G.neighborFinset t \ U, deficiency G q w := by
      have ht : ∀ w ∈ G.neighborFinset t \ U,
          1 - 2 * (G.degree w : ℤ) = (1 - 2 * ((q : ℤ) + 1)) + 2 * deficiency G q w := fun w _ => by
        rw [hdeg_f w]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hcard_eq : (U \ G.neighborFinset t).card = (G.neighborFinset t \ U).card := by
      have hc1 := Finset.card_sdiff_add_card_inter U (G.neighborFinset t)
      have hc2 := Finset.card_sdiff_add_card_inter (G.neighborFinset t) U
      rw [Finset.inter_comm U (G.neighborFinset t), hU_card] at hc1
      rw [SimpleGraph.card_neighborFinset_eq_degree G t] at hc2
      omega
    have hinter_eq : G.neighborFinset t ∩ U = G.neighborFinset t ∩ T := by
      ext w
      simp only [U, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hw1, _, hw2⟩; exact ⟨hw1, hw2⟩
      · rintro ⟨hw1, hw2⟩; exact ⟨hw1, (G.ne_of_adj hw1).symm, hw2⟩
    have hc1 : (U \ G.neighborFinset t).card + (G.neighborFinset t ∩ T).card = q - 1 := by
      have hc := Finset.card_sdiff_add_card_inter U (G.neighborFinset t)
      rw [Finset.inter_comm, hinter_eq, Finset.card_erase_of_mem htT, hT_card] at hc
      exact hc
    have hcf_split :=
      sum_sdiff_add_sum_inter (G.neighborFinset t) U (fun w => deficiency G q w)
    have hU_split :=
      sum_sdiff_add_sum_inter U (G.neighborFinset t) (fun w => deficiency G q w)
    rw [Finset.inter_comm (G.neighborFinset t) U] at hcf_split
    have hU_sum : (∑ w ∈ U, deficiency G q w) + deficiency G q t = ∑ u ∈ T, deficiency G q u :=
      Finset.sum_erase_add T (fun u => deficiency G q u) htT
    have hsumT : ∑ u ∈ T, (deficiency G q u - 1) =
        (∑ u ∈ T, deficiency G q u) - (q : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card]
    have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
    have hcz : ((U \ G.neighborFinset t).card : ℤ) =
        (q : ℤ) - 1 - ((G.neighborFinset t ∩ T).card : ℤ) := by
      have hsub_le : (G.neighborFinset t ∩ T).card ≤ q - 1 := by omega
      have h1_le : 1 ≤ q := hq1
      have hnat : (U \ G.neighborFinset t).card = q - 1 - (G.neighborFinset t ∩ T).card := by omega
      rw [hnat, Nat.cast_sub hsub_le, Nat.cast_sub h1_le]
      push_cast; ring
    rw [h1, h2, ← hcard_eq]
    have hcf_def : cf G q t = ∑ w ∈ G.neighborFinset t, deficiency G q w := rfl
    linarith
  have heU_eq : (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U).card +
      (G.neighborFinset t ∩ T).card =
      (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T) (fun e => t ∈ e)
    have hno_t : ((G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).filter fun e => ¬ (t ∈ e)) =
        (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U) := by
      ext e
      simp only [U, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨he, hT⟩, hnt⟩
        exact ⟨he, fun u hu => ⟨fun h => hnt (h ▸ hu), hT u hu⟩⟩
      · rintro ⟨he, hU⟩
        exact ⟨⟨he, fun u hu => (hU u hu).2⟩, fun ht => (hU t ht).1 rfl⟩
    have hwith_t : ((G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).filter fun e => t ∈ e).card =
        (G.neighborFinset t ∩ T).card := by
      symm
      refine Finset.card_bij (fun w _ => s(t, w)) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hw.1, fun u hu => ?_⟩, Sym2.mem_mk_left t w⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact htT
        · exact hw.2
      · intro w1 hw1 w2 _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (G.loopless.irrefl w1 (adj_of_mem_nbr (Finset.mem_inter.mp hw1).1)).elim
      · intro e he
        rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
        rw [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · refine ⟨b, Finset.mem_inter.mpr ⟨mem_nbr_of_adj he.1.1,
            he.1.2 b (Sym2.mem_mk_right t b)⟩, rfl⟩
        · refine ⟨a, Finset.mem_inter.mpr ⟨mem_nbr_of_adj he.1.1.symm,
            he.1.2 a (Sym2.mem_mk_left a t)⟩, Sym2.eq_swap⟩
    rw [hno_t, hwith_t] at hpart
    omega
  rw [hdeg_sum] at hineq
  linarith

private lemma K_h_le_two_a (S : AssumedSeq) (i K_h : ℕ)
    (hk : Nat.ceil ((K_h : ℚ) / (2 * S.eps)) + 2 ≤ S.k i) :
    K_h ≤ 2 * S.a i := by
  have h2eps : 0 < 2 * S.eps := by linarith [S.heps_pos]
  have hceil : (K_h : ℚ) / (2 * S.eps) ≤ (S.k i : ℚ) := by
    have h1 : (K_h : ℚ) / (2 * S.eps) ≤ (Nat.ceil ((K_h : ℚ) / (2 * S.eps)) : ℚ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((K_h : ℚ) / (2 * S.eps)) : ℚ) ≤ (S.k i : ℚ) := by
      exact_mod_cast (by omega : Nat.ceil ((K_h : ℚ) / (2 * S.eps)) ≤ S.k i)
    linarith
  have h1 : (K_h : ℚ) ≤ 2 * S.eps * (S.k i : ℚ) := by
    calc (K_h : ℚ) = ((K_h : ℚ) / (2 * S.eps)) * (2 * S.eps) :=
          (div_mul_cancel₀ _ (ne_of_gt h2eps)).symm
      _ ≤ (S.k i : ℚ) * (2 * S.eps) := mul_le_mul_of_nonneg_right hceil h2eps.le
      _ = 2 * S.eps * (S.k i : ℚ) := mul_comm _ _
  have h2 : (S.k i : ℚ) ≤ (2 : ℚ) ^ (S.k i) := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
  have h3 : 2 * S.eps * (2 : ℚ) ^ (S.k i) ≤ 2 * (S.a i : ℚ) := by
    have := S.ha i; linarith
  have h4 : (K_h : ℚ) ≤ 2 * (S.a i : ℚ) :=
    le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 h2eps.le) h3)
  exact_mod_cast h4

private lemma tau_lt_contradiction (tau q BC kT eT cfP : ℕ)
    (hle : q ≤ 5 * tau) (hq_100 : 100 < q) (hq_gt : 10 * BC + 50 < q)
    (hkT_lt : 10 * kT < q) (heT_kT : 2 * eT = kT) (ht_cf : tau * cfP ≤ 2 * q + BC)
    (htau_ineq : (tau : ℤ) ≤ 1 + (cfP : ℤ) + (eT : ℤ)) : False := by
  have h1 : (tau : ℤ) * (tau : ℤ) ≤ (tau : ℤ) * (1 + (cfP : ℤ) + (eT : ℤ)) :=
    mul_le_mul_of_nonneg_left htau_ineq (Int.natCast_nonneg tau)
  have h2 : (tau : ℤ) * (cfP : ℤ) ≤ 2 * (q : ℤ) + (BC : ℤ) := by exact_mod_cast ht_cf
  have h3 : (2 : ℤ) * (eT : ℤ) = (kT : ℤ) := by exact_mod_cast heT_kT
  have h4 : (q : ℤ) ≤ 5 * (tau : ℤ) := by exact_mod_cast hle
  have h5a : 100 < (q : ℤ) := by exact_mod_cast hq_100
  have h5b : 10 * (BC : ℤ) + 50 < (q : ℤ) := by exact_mod_cast hq_gt
  have h6 : 10 * (kT : ℤ) < (q : ℤ) := by exact_mod_cast hkT_lt
  have htau_ge : 20 ≤ (tau : ℤ) := by omega
  have hBC_le : (BC : ℤ) ≤ (tau : ℤ) := by omega
  have hkT_lt_tau : 2 * (kT : ℤ) < (tau : ℤ) := by omega
  nlinarith only [h1, h2, h3, h4, htau_ge, hBC_le, hkT_lt_tau]

private lemma triRegDeg_le_two_triCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (x : V) :
    triRegDeg G q x ≤ 2 * triCount G x := by
  let TriE := G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj x u
  let S_tr := (G.neighborFinset x ∩ regSet G q).filter fun w =>
    ∃ u, G.Adj x u ∧ G.Adj w u
  have hex : ∀ w ∈ S_tr, ∃ e ∈ TriE, w ∈ e := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨u, hxu, hwu⟩ := hw.2
    refine ⟨s(w, u), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hwu,
      fun z hz => ?_⟩, Sym2.mem_mk_left w u⟩
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hw.1.1
    · exact hxu
  have hsub_union : S_tr ⊆ TriE.biUnion Sym2.toFinset := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := hex w hw
    exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hwe⟩
  have hcard_bi : (TriE.biUnion Sym2.toFinset).card ≤ 2 * TriE.card := by
    calc (TriE.biUnion Sym2.toFinset).card
        ≤ ∑ e ∈ TriE, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ TriE, 2 := Finset.sum_le_sum fun e _ => by
          rcases e with ⟨a, b⟩
          simp only [Sym2.toFinset_mk_eq]
          exact Finset.card_le_two
      _ = 2 * TriE.card := by simp [mul_comm]
  exact le_trans (Finset.card_le_card hsub_union) hcard_bi

private lemma packing_hX_sub_L (S : AssumedSeq) (B : BoundedStructure S) (i K_out : ℕ)
    (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_card : T.card = S.q i)
    (hT_zc : IsZeroCodegSet (S.G i) T)
    (hT_out : ∀ w ∈ lowSet (S.G i) (S.q i) \ T,
      (T.filter fun t => codeg (S.G i) w t = 0).card ≤ K_out)
    (hX_unit : ∀ x ∈ lowSet (S.G i) (S.q i) \ T, deficiency (S.G i) (S.q i) x = 1)
    (heT0 : ((S.G i).edgeFinset.filter fun e => ∀ w ∈ e, w ∈ T).card = 0)
    (htau_cast : ((∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat : ℕ) : ℤ) =
      ∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1))
    (hq_100 : 100 + 8 * B.C * B.K0 < S.q i)
    (hq_big : (3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ < (S.q i : ℚ)) :
    lowSet (S.G i) (S.q i) \ T ⊆ lightSet (S.G i) (S.q i) B.θ := by
  let V := Fin ((S.q i) ^ 2 + S.q i + 2)
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let X := Low \ T
  let L := lightSet G q B.θ
  let tau : ℕ := ∑ t ∈ T, (deficiency G q t - 1).toNat
  let eT : ℕ := (G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ T).card
  have hX_nohub : ∀ x ∈ X, x ∉ hubSet G q B.θ → x ∈ L := by
    intro x hx hx_nohub
    have hx_low : x ∈ Low := (Finset.mem_sdiff.mp hx).1
    have hdeg_lt : ((G.neighborFinset x ∩ Low).card : ℚ) < B.θ * (q : ℚ) := by
      by_contra hge
      push Not at hge
      exact hx_nohub (Finset.mem_filter.mpr ⟨hx_low, hge⟩)
    have hcf_lt : (cf G q x : ℚ) < B.θ * (q : ℚ) + (B.C : ℚ) * (B.K0 : ℚ) := by
      have h1 := cf_le_light_add S B i x
      have hL_sub : L ⊆ Low := Finset.filter_subset _ _
      have hsub_inter : G.neighborFinset x ∩ L ⊆ G.neighborFinset x ∩ Low := fun w hw => by
        rw [Finset.mem_inter] at hw ⊢; exact ⟨hw.1, hL_sub hw.2⟩
      have h2 : ((G.neighborFinset x ∩ L).card : ℚ) ≤ ((G.neighborFinset x ∩ Low).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_inter)
      have h1q : (cf G q x : ℚ) ≤
          ((G.neighborFinset x ∩ L).card : ℚ) + (B.C : ℚ) * (B.K0 : ℚ) := by exact_mod_cast h1
      linarith only [h1q, h2, hdeg_lt]
    have h8_3 := phi_replace_X (S.ext i) T hT_zc hT_card (Finset.mem_sdiff.mp hx).2 (hX_unit x hx)
    have htri_lt : (triCount G x : ℚ) < B.θ * (q : ℚ) + (B.C : ℚ) * (B.K0 : ℚ) := by
      have htau0 : (0 : ℤ) ≤ (tau : ℤ) := Int.natCast_nonneg _
      have hNT0 : (0 : ℤ) ≤ ((G.neighborFinset x ∩ T).card : ℤ) := Int.natCast_nonneg _
      have heT_z : (eT : ℤ) = 0 := by exact_mod_cast heT0
      have htri_z : (triCount G x : ℤ) ≤ cf G q x := by
        linarith only [h8_3, htau_cast, htau0, hNT0, heT_z]
      have htri_q : (triCount G x : ℚ) ≤ (cf G q x : ℚ) := by exact_mod_cast htri_z
      linarith only [htri_q, hcf_lt]
    have hreg_le : triRegDeg G q x ≤ 2 * triCount G x := triRegDeg_le_two_triCount G q x
    have h2tri_lt : 2 * triRegDeg G q x < q := by
      have h4theta : 4 * B.θ < 1 / 2 := by
        have hK0 : (1 : ℚ) ≤ (B.K0 : ℚ) := by exact_mod_cast B.hK0_pos
        have h1 := B.hθ_small
        have h2 : 1 / (4 * ((B.K0 : ℚ) + 1)) ≤ 1 / 8 := by
          gcongr; linarith
        linarith
      have hq_big2 : (8 : ℚ) * (B.C : ℚ) * (B.K0 : ℚ) + 2 < (q : ℚ) := by
        have h1 : 8 * B.C * B.K0 + 2 < q := by dsimp only [q]; omega
        exact_mod_cast h1
      have hreg_q : (triRegDeg G q x : ℚ) ≤ 2 * (triCount G x : ℚ) := by exact_mod_cast hreg_le
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      have hlt_q : (2 : ℚ) * (triRegDeg G q x : ℚ) < (q : ℚ) := by
        nlinarith
      exact_mod_cast hlt_q
    exact Finset.mem_filter.mpr ⟨hx_low, hdeg_lt, hX_unit x hx, h2tri_lt⟩
  intro x hx
  by_cases hx_hub : x ∈ hubSet G q B.θ
  · exfalso
    have hlow_ge : B.θ * (q : ℚ) ≤ ((G.neighborFinset x ∩ Low).card : ℚ) :=
      (Finset.mem_filter.mp hx_hub).2
    have hpos_ge : (G.neighborFinset x ∩ Low).card ≤ (posPartners G q x).card := by
      have hZ_sum := ZMat_row_sum G q (Fintype.card_fin _) x
      have hZ_split := sum_sdiff_add_sum_inter (Finset.univ : Finset V) (posPartners G q x)
        (fun w => ZMat G q x w)
      rw [Finset.univ_inter] at hZ_split
      have hpos_ub : ∑ w ∈ posPartners G q x, ZMat G q x w ≤
          ((posPartners G q x).card : ℚ) + 1 := by
        have h1 : ∑ w ∈ posPartners G q x, ZMat G q x w ≤
            ∑ w ∈ posPartners G q x, (if w = x then (2 : ℚ) else 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hwx : w = x
          · rw [hwx, ite_eq_left rfl, ZMat_diag, hX_unit x hx]; norm_num
          · rw [ite_eq_right hwx]; exact ZMat_entry_le_one G q (B.hmax_deg i) (Finset.mem_sdiff.mp hx).1 w
        have h2 : ∑ w ∈ posPartners G q x, (if w = x then (2 : ℚ) else 1) ≤
            ((posPartners G q x).card : ℚ) + 1 := by
          have hite : ∀ w : V, (if w = x then (2 : ℚ) else 1) =
              (1 : ℚ) + (if w = x then 1 else 0) := fun w => by split_ifs <;> ring
          simp_rw [hite, Finset.sum_add_distrib]
          have hle1 : ∑ w ∈ posPartners G q x, (if w = x then (1 : ℚ) else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> norm_num
          have hsum1 : ∑ _w ∈ posPartners G q x, (1 : ℚ) = ((posPartners G q x).card : ℚ) := by
            simp
          linarith only [hsum1, hle1]
        exact le_trans h1 h2
      have hneg_sub : G.neighborFinset x ∩ Low ⊆ Finset.univ \ posPartners G q x := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        have hw_low := hw.2
        dsimp only [Low] at hw_low; unfold lowSet at hw_low; rw [Finset.mem_filter] at hw_low
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwp => ?_⟩
        rw [posPartners, Finset.mem_filter] at hwp
        have hxw : x ≠ w := G.ne_of_adj hw.1
        rw [ZMat_offDiag G q hxw, ite_eq_left hw.1, hX_unit x hx] at hwp; push_cast at hwp
        have hfw : 1 ≤ deficiency G q w := hw_low.2
        have hcod0 : (0 : ℤ) ≤ (codeg G x w : ℤ) := Int.natCast_nonneg _
        have hfw_q : (1 : ℚ) ≤ (deficiency G q w : ℚ) := by exact_mod_cast hfw
        have hle0 : ZMat G q x w ≤ 0 := by
          rw [ZMat_offDiag G q hxw, ite_eq_left hw.1, hX_unit x hx]; push_cast
          have : (0 : ℚ) ≤ (codeg G x w : ℚ) := Nat.cast_nonneg _
          linarith [hfw_q]
        linarith [hwp.2, hfw_q]
      have hneg_ub : ∑ w ∈ Finset.univ \ posPartners G q x, ZMat G q x w ≤
          -((G.neighborFinset x ∩ Low).card : ℚ) := by
        have h1 := sum_sdiff_add_sum_inter (Finset.univ \ posPartners G q x)
          (G.neighborFinset x ∩ Low) (fun w => ZMat G q x w)
        rw [Finset.inter_eq_right.mpr hneg_sub] at h1
        have hsdiff_le0 : ∑ w ∈ (Finset.univ \ posPartners G q x) \ (G.neighborFinset x ∩ Low),
            ZMat G q x w ≤ 0 := by
          refine Finset.sum_nonpos fun w hw => ?_
          have hwp : w ∉ posPartners G q x :=
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
          rw [posPartners, Finset.mem_filter] at hwp
          by_contra hgt; exact hwp ⟨Finset.mem_univ w, by linarith⟩
        have hinter_le : ∑ w ∈ G.neighborFinset x ∩ Low, ZMat G q x w ≤
            -((G.neighborFinset x ∩ Low).card : ℚ) := by
          calc ∑ w ∈ G.neighborFinset x ∩ Low, ZMat G q x w
              ≤ ∑ _w ∈ G.neighborFinset x ∩ Low, (-1 : ℚ) := Finset.sum_le_sum fun w hw => by
                rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                have hw_low := hw.2
                dsimp only [Low] at hw_low; unfold lowSet at hw_low
                rw [Finset.mem_filter] at hw_low
                have hxw : x ≠ w := G.ne_of_adj hw.1
                rw [ZMat_offDiag G q hxw, ite_eq_left hw.1, hX_unit x hx]; push_cast
                have : (1 : ℚ) ≤ (deficiency G q w : ℚ) := by exact_mod_cast hw_low.2
                have : (0 : ℚ) ≤ (codeg G x w : ℚ) := Nat.cast_nonneg _
                linarith
            _ = -((G.neighborFinset x ∩ Low).card : ℚ) := by simp
        linarith
      have hfin : (1 : ℚ) ≤ ((posPartners G q x).card : ℚ) + 1 -
          ((G.neighborFinset x ∩ Low).card : ℚ) := by linarith
      exact_mod_cast (by linarith : ((G.neighborFinset x ∩ Low).card : ℚ) ≤
        ((posPartners G q x).card : ℚ))
    have hpos_ub : (posPartners G q x).card ≤ 3 * B.C + K_out := by
      have hsub : posPartners G q x ⊆
          (posPartners G q x ∩ (regSet G q ∪ L)) ∪
          highSet G q ∪ hubSet G q B.θ ∪
          (T.filter fun t => codeg G x t = 0) := by
        intro w hw
        by_cases hrl : w ∈ regSet G q ∪ L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hw, hrl⟩)))
        · by_cases hh : w ∈ highSet G q
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
          · by_cases hhub : w ∈ hubSet G q B.θ
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hhub)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
              · by_contra hwT
                have hw_low : w ∈ Low := by
                  by_contra hnl
                  apply hrl (Finset.mem_union_left _ ?_)
                  rw [regSet, Finset.mem_filter]
                  refine ⟨Finset.mem_univ w, ?_⟩
                  have hle0 : deficiency G q w ≤ 0 := by
                    by_contra hgt; exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
                  have hge0 : 0 ≤ deficiency G q w := by
                    by_contra hlt; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
                  omega
                exact hrl (Finset.mem_union_right _
                  (hX_nohub w (Finset.mem_sdiff.mpr ⟨hw_low, hwT⟩) hhub))
              · have hw_pos : 0 < ZMat G q x w := (Finset.mem_filter.mp hw).2
                have hwx_ne : x ≠ w := fun h => by
                  rw [← h] at hrl hhub
                  exact hrl (Finset.mem_union_right _ (hX_nohub x hx hhub))
                rw [ZMat_offDiag G q hwx_ne] at hw_pos
                by_cases hadj : G.Adj x w
                · rw [ite_eq_left hadj, hX_unit x hx] at hw_pos
                  have hw_low : w ∈ Low := by
                    by_contra hnl
                    apply hrl (Finset.mem_union_left _ ?_)
                    rw [regSet, Finset.mem_filter]
                    refine ⟨Finset.mem_univ w, ?_⟩
                    have hle0 : deficiency G q w ≤ 0 := by
                      by_contra hgt; exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                        by omega⟩)
                    have hge0 : 0 ≤ deficiency G q w := by
                      by_contra hlt; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                        by omega⟩)
                    omega
                  have hfw : 1 ≤ deficiency G q w := (Finset.mem_filter.mp hw_low).2
                  have : (1 : ℚ) ≤ (deficiency G q w : ℚ) := by exact_mod_cast hfw
                  have : (0 : ℚ) ≤ (codeg G x w : ℚ) := Nat.cast_nonneg _
                  push_cast at hw_pos
                  linarith
                · rw [ite_eq_right hadj] at hw_pos
                  have : (codeg G x w : ℚ) < 1 := by linarith
                  have : codeg G x w < 1 := by exact_mod_cast this
                  omega
      have hcard_le := Finset.card_le_card hsub
      have h1 := le_trans hcard_le (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le
        ((posPartners G q x ∩ (regSet G q ∪ L)) ∪ highSet G q) (hubSet G q B.θ)
      have h3 := Finset.card_union_le (posPartners G q x ∩ (regSet G q ∪ L)) (highSet G q)
      have hp : (posPartners G q x ∩ (regSet G q ∪ L)).card ≤ B.C :=
        B.hprop i x (Finset.mem_sdiff.mp hx).1
      have hh : (highSet G q).card ≤ B.C := B.hhigh_card i
      have hhub : (hubSet G q B.θ).card ≤ B.C := B.hhubs_card i
      have hout : (T.filter fun t => codeg G x t = 0).card ≤ K_out := hT_out x hx
      omega
    have hlt : 3 * (B.C : ℚ) + (K_out : ℚ) + 1 < B.θ * (q : ℚ) := by
      calc 3 * (B.C : ℚ) + (K_out : ℚ) + 1
          = B.θ * ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ) := by
            have := ne_of_gt B.hθ_pos; field_simp
        _ < B.θ * (q : ℚ) := mul_lt_mul_of_pos_left hq_big B.hθ_pos
    have hpos_q : ((posPartners G q x).card : ℚ) ≤ 3 * (B.C : ℚ) + (K_out : ℚ) := by
      exact_mod_cast hpos_ub
    have hle_q : ((G.neighborFinset x ∩ Low).card : ℚ) ≤ ((posPartners G q x).card : ℚ) := by
      exact_mod_cast hpos_ge
    linarith
  · exact hX_nohub x hx hx_hub

private lemma kT_zero_contradiction (tau q BC kT Xc : ℕ)
    (hkT_ge2 : 2 ≤ kT) (htau_lt : 5 * tau < q) (hkT_lt : 10 * kT < q)
    (hq_gt : 10 * BC + 50 < q)
    (h8_2 : (kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤ (Xc : ℤ))
    (hX_le : Xc ≤ q + BC) : False := by
  have htau_z : 5 * (tau : ℤ) < (q : ℤ) := by exact_mod_cast htau_lt
  have hkT_z : 10 * (kT : ℤ) < (q : ℤ) := by exact_mod_cast hkT_lt
  have hq10_z : 10 * (BC : ℤ) + 50 < (q : ℤ) := by exact_mod_cast hq_gt
  have hnonneg : 0 ≤ (q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ) := by omega
  have h2_le : 2 * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤
      (kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkT_ge2) hnonneg
  have hX_z : (Xc : ℤ) ≤ (q : ℤ) + (BC : ℤ) := by exact_mod_cast hX_le
  linarith only [h2_le, h8_2, hX_z, htau_z, hkT_z, hq10_z]

private lemma sum_codeg_nbr_eq_two_triCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : V) :
    ∑ w ∈ G.neighborFinset t, codeg G t w = 2 * triCount G t := by
  let TriE := G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj t u
  have h1 : ∑ w ∈ G.neighborFinset t, codeg G t w =
      ∑ w ∈ G.neighborFinset t, ∑ e ∈ TriE, if w ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_boole]
    refine Finset.card_bij (fun u _ => s(w, u)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hu.2, fun z hz => ?_⟩, Sym2.mem_mk_left w u⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact adj_of_mem_nbr hw
      · exact hu.1
    · intro u1 hu1 u2 _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · have hwu1 : G.Adj w u1 := adj_of_mem_nbr (Finset.mem_inter.mp hu1).2
        rw [← h2] at hwu1
        exact (G.loopless.irrefl u1 hwu1).elim
    · intro e he
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with hwa | hwb
      · refine ⟨b, Finset.mem_inter.mpr ⟨mem_nbr_of_adj (he.1.2 b (Sym2.mem_mk_right a b)),
          mem_nbr_of_adj (hwa ▸ he.1.1)⟩, ?_⟩
        rw [hwa]
      · refine ⟨a, Finset.mem_inter.mpr ⟨mem_nbr_of_adj (he.1.2 a (Sym2.mem_mk_left a b)),
          mem_nbr_of_adj (hwb ▸ he.1.1.symm)⟩, ?_⟩
        rw [hwb, Sym2.eq_swap]
  rw [h1, Finset.sum_comm]
  have hterm : ∀ e ∈ TriE, ∑ w ∈ G.neighborFinset t, (if w ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he.1
    rw [Finset.sum_boole]
    have heq : (G.neighborFinset t).filter (fun w => w ∈ s(a, b)) = {a, b} := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Sym2.mem_iff,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact he.2 _ (Sym2.mem_mk_left _ _)
      · exact he.2 _ (Sym2.mem_mk_right _ _)
    rw [heq, Finset.card_pair hab]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

private lemma packing_hno_deep_adj_X (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i))
    (hT_card : T.card = S.q i)
    (hX_sub_L : lowSet (S.G i) (S.q i) \ T ⊆ lightSet (S.G i) (S.q i) B.θ)
    (hX_unit : ∀ x ∈ lowSet (S.G i) (S.q i) \ T, deficiency (S.G i) (S.q i) x = 1)
    (hq_gt : 10 * B.C + 50 < S.q i) :
    ∀ t ∈ T.filter (fun t => deficiency (S.G i) (S.q i) t = 2),
      ∀ x ∈ lowSet (S.G i) (S.q i) \ T, ¬ (S.G i).Adj t x := by
  let V := Fin ((S.q i) ^ 2 + S.q i + 2)
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let L := lightSet G q B.θ
  let X := Low \ T
  let T_deep := T.filter fun t => deficiency G q t = 2
  intro t ht_Td x hx htx
  have htT : t ∈ T := (Finset.mem_filter.mp ht_Td).1
  have hft : deficiency G q t = 2 := (Finset.mem_filter.mp ht_Td).2
  have hpos_t_ub : (posPartners G q t).card ≤ q + 2 * B.C := by
    have hsub : posPartners G q t ⊆
        (posPartners G q t ∩ (regSet G q ∪ L)) ∪ highSet G q ∪ T := by
      intro w hw
      by_cases hrl : w ∈ regSet G q ∪ L
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hrl⟩))
      · by_cases hh : w ∈ highSet G q
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
        · refine Finset.mem_union_right _ ?_
          by_contra hwT
          apply hrl
          by_cases hw_low : w ∈ Low
          · dsimp only [G, q, L, Low] at hw_low ⊢
            exact Finset.mem_union_right _ (hX_sub_L (Finset.mem_sdiff.mpr ⟨hw_low, hwT⟩))
          · dsimp only [G, q, L]
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩)
            have hle0 : deficiency G q w ≤ 0 := by
              by_contra hgt; exact hw_low (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
            have hge0 : 0 ≤ deficiency G q w := by
              by_contra hlt; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
            dsimp only [G, q] at hle0 hge0
            omega
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (posPartners G q t ∩ (regSet G q ∪ L)) (highSet G q)
    have hp := B.hprop i t (hT_sub htT)
    have hh := B.hhigh_card i
    dsimp only [G, q, L] at *
    omega
  have hpos_t_lb : (q : ℤ) + 2 + cf G q t + 2 * (triCount G t : ℤ) ≤
      ((posPartners G q t).card : ℤ) := by
    have hZ0 := Z0Mat_row_sum G (S.ext i).c4free q (Fintype.card_fin _) t
    have hZ0_card : ((Finset.univ.erase t).filter (fun w => codeg G t w = 0)).card =
        (1 + 2 * (q : ℤ) + cf G q t).toNat := by
      have h1 : ∑ w : V, Z0Mat G t w =
          (((Finset.univ.erase t).filter (fun w => codeg G t w = 0)).card : ℚ) := by
        have hv0 : Z0Mat G t t = 0 := by simp [Z0Mat]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), hv0, zero_add]
        have hterm : ∀ w ∈ Finset.univ.erase t, Z0Mat G t w =
            if codeg G t w = 0 then (1 : ℚ) else 0 := fun w hw => by
          have htw : t ≠ w := (Finset.mem_erase.mp hw).1.symm
          simp [Z0Mat, htw]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have h2 : (((Finset.univ.erase t).filter (fun w => codeg G t w = 0)).card : ℚ) =
          1 + (q : ℚ) * (deficiency G q t : ℚ) + (cf G q t : ℚ) := by linarith
      rw [hft] at h2; push_cast at h2; rw [mul_comm (q : ℚ) 2] at h2
      have h2z : (((Finset.univ.erase t).filter (fun w => codeg G t w = 0)).card : ℤ) =
          1 + 2 * (q : ℤ) + cf G q t := by exact_mod_cast h2
      omega
    have hnbr_zero_and_le : ((G.neighborFinset t).filter (fun w => codeg G t w = 0)).card =
        q - 1 - 2 * triCount G t ∧ 2 * triCount G t ≤ q - 1 := by
      have hdeg_t : G.degree t = q - 1 := by unfold deficiency at hft; omega
      have hsum_cod := sum_codeg_nbr_eq_two_triCount G t
      have hpart := Finset.card_filter_add_card_filter_not
        (s := G.neighborFinset t) (fun w => codeg G t w = 0)
      have hnz : ((G.neighborFinset t).filter (fun w => ¬ codeg G t w = 0)).card =
          2 * triCount G t := by
        rw [← hsum_cod]
        have h1 : ∑ w ∈ G.neighborFinset t, codeg G t w =
            ∑ w ∈ G.neighborFinset t, if ¬ codeg G t w = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have htw : t ≠ w := G.ne_of_adj (adj_of_mem_nbr hw)
          have hle := (S.ext i).c4free t w htw
          change codeg G t w ≤ 1 at hle
          interval_cases codeg G t w <;> simp
        rw [h1, Finset.sum_boole, Nat.cast_id]
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_t, hnz] at hpart
      omega
    have hnbr_zero := hnbr_zero_and_le.1
    have h2tri_le := hnbr_zero_and_le.2
    have hsub_pos : ((Finset.univ.erase t).filter fun w => codeg G t w = 0) \
        G.neighborFinset t ⊆ posPartners G q t := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hw
      rw [posPartners, Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      rw [ZMat_offDiag G q hw.1.1.1.symm, ite_eq_right hw.2, hw.1.2]
      norm_num
    have hcard_ins := Finset.card_le_card hsub_pos
    have hsub_nbr : (G.neighborFinset t).filter (fun w => codeg G t w = 0) ⊆
        (Finset.univ.erase t).filter (fun w => codeg G t w = 0) := by
      intro w hw
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨(G.ne_of_adj hw.1).symm, Finset.mem_univ w⟩, hw.2⟩
    have hsdiff_eq : ((Finset.univ.erase t).filter fun w => codeg G t w = 0) \
        G.neighborFinset t =
        ((Finset.univ.erase t).filter fun w => codeg G t w = 0) \
        ((G.neighborFinset t).filter fun w => codeg G t w = 0) := by
      ext w; simp [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hsdiff_eq, Finset.card_sdiff_of_subset hsub_nbr, hZ0_card, hnbr_zero] at hcard_ins

    have hpos_nonneg : 0 ≤ 1 + 2 * (q : ℤ) + cf G q t := by
      have h1 : -((B.C : ℤ)) ≤ cf G q t := by
        have := cf_ge_neg_high G q (B.hmax_deg i) t
        have := B.hhigh_card i
        dsimp only [G, q] at *
        omega
      omega
    have htoNat : ((1 + 2 * (q : ℤ) + cf G q t).toNat : ℤ) = 1 + 2 * (q : ℤ) + cf G q t :=
      Int.toNat_of_nonneg hpos_nonneg
    have hle_toNat : q - 1 - 2 * triCount G t ≤ (1 + 2 * (q : ℤ) + cf G q t).toNat := by
      rw [← hZ0_card, ← hnbr_zero]
      exact Finset.card_le_card hsub_nbr
    zify [hle_toNat, h2tri_le] at hcard_ins
    rw [htoNat] at hcard_ins
    dsimp only [G, q] at *
    omega
  have hcf_ge : -((B.C : ℤ)) ≤ cf G q t := by
    have := cf_ge_neg_high G q (B.hmax_deg i) t
    have := B.hhigh_card i
    dsimp only [G, q] at *
    omega
  have hcf_ub : cf G q t ≤ 2 * (B.C : ℤ) := by omega
  have htri_ub : triCount G t ≤ 2 * B.C := by omega
  have hcfPos_ub : cfPos G q t ≤ 3 * B.C := by
    have h1 : (cf G q t) ≥ (cfPos G q t : ℤ) - ((highSet G q).card : ℤ) := by
      have hsplit := sum_sdiff_add_sum_inter (G.neighborFinset t) (highSet G q)
        (fun w => deficiency G q w)
      have hhigh_s : ∑ w ∈ G.neighborFinset t ∩ highSet G q, deficiency G q w =
          -((G.neighborFinset t ∩ highSet G q).card : ℤ) := by
        have h2 : ∀ w ∈ G.neighborFinset t ∩ highSet G q, deficiency G q w = -1 := fun w hw =>
          highSet_deficiency_eq G q (B.hmax_deg i) (Finset.mem_inter.mp hw).2
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
      have hother_s : ∑ w ∈ G.neighborFinset t \ highSet G q, deficiency G q w =
          (cfPos G q t : ℤ) := by
        have h2 : ∀ w ∈ G.neighborFinset t \ highSet G q, deficiency G q w =
            ((deficiency G q w).toNat : ℤ) := fun w hw => by
          rw [Finset.mem_sdiff, highSet, Finset.mem_filter] at hw
          have hge0 : 0 ≤ deficiency G q w := by
            by_contra hlt; exact hw.2 ⟨Finset.mem_univ w, by omega⟩
          omega
        rw [Finset.sum_congr rfl h2, ← Nat.cast_sum]
        congr 1
        have h3 := sum_sdiff_add_sum_inter (G.neighborFinset t) (highSet G q)
          (fun w => (deficiency G q w).toNat)
        have h4 : ∑ w ∈ G.neighborFinset t ∩ highSet G q, (deficiency G q w).toNat = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have := highSet_deficiency_eq G q (B.hmax_deg i) (Finset.mem_inter.mp hw).2
          omega
        rw [h4, add_zero] at h3
        exact h3
      unfold cf
      rw [← hsplit, hhigh_s, hother_s]
      have hle : (G.neighborFinset t ∩ highSet G q).card ≤ (highSet G q).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hh := B.hhigh_card i
    dsimp only [G, q] at *
    omega
  let R_t := (G.neighborFinset t ∩ regSet G q).filter fun v => codeg G t v = 0
  have hRt_lb : q - 1 - 8 * B.C ≤ R_t.card := by
    have hdeg_t : G.degree t = q - 1 := by unfold deficiency at hft; omega
    have hbad : (G.neighborFinset t \ R_t).card ≤
        cfPos G q t + (highSet G q).card + 2 * triCount G t := by
      have hsub : G.neighborFinset t \ R_t ⊆
          (G.neighborFinset t ∩ Low) ∪ (G.neighborFinset t ∩ highSet G q) ∪
          ((G.neighborFinset t).filter fun v => ¬ codeg G t v = 0) := by
        intro v hv
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hv
        by_cases hlow : v ∈ Low
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨mem_nbr_of_adj hv.1, hlow⟩))
        · by_cases hh : v ∈ highSet G q
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨mem_nbr_of_adj hv.1, hh⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨mem_nbr_of_adj hv.1, fun h0 => hv.2 ?_⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
              ⟨mem_nbr_of_adj hv.1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩,
              h0⟩
            have hle0 : deficiency G q v ≤ 0 := by
              by_contra hgt; exact hlow (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
            have hge0 : 0 ≤ deficiency G q v := by
              by_contra hlt; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
            omega
      have hlow_le : (G.neighborFinset t ∩ Low).card ≤ cfPos G q t := by
        calc (G.neighborFinset t ∩ Low).card
            = ∑ _v ∈ G.neighborFinset t ∩ Low, 1 := by simp
          _ ≤ ∑ v ∈ G.neighborFinset t ∩ Low, (deficiency G q v).toNat :=
              Finset.sum_le_sum fun v hv => by
                have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2; omega
          _ ≤ ∑ v ∈ G.neighborFinset t, (deficiency G q v).toNat :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                (fun _ _ _ => Nat.zero_le _)
      have hhigh_le : (G.neighborFinset t ∩ highSet G q).card ≤ (highSet G q).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hnz_le : ((G.neighborFinset t).filter fun v => ¬ codeg G t v = 0).card ≤
          2 * triCount G t := by
        have hsum_cod := sum_codeg_nbr_eq_two_triCount G t
        rw [← hsum_cod]
        have h1 : ∑ v ∈ G.neighborFinset t, codeg G t v =
            ∑ v ∈ G.neighborFinset t, if ¬ codeg G t v = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have htv : t ≠ v := G.ne_of_adj (adj_of_mem_nbr hv)
          have hle := (S.ext i).c4free t v htv
          change codeg G t v ≤ 1 at hle
          interval_cases codeg G t v <;> simp
        rw [h1, Finset.sum_boole, Nat.cast_id]
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le
        (G.neighborFinset t ∩ Low) (G.neighborFinset t ∩ highSet G q)
      omega
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset t) R_t
    have hRsub : R_t ⊆ G.neighborFinset t :=
      Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_left
    rw [Finset.inter_eq_right.mpr hRsub, SimpleGraph.card_neighborFinset_eq_degree,
      hdeg_t] at hpart
    have hh := B.hhigh_card i
    dsimp only [G, q] at *
    omega
  have hex_w : ∀ v ∈ R_t, ∃ w ∈ posPartners G q x, G.Adj v w := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, regSet,
      Finset.mem_filter] at hv
    have htv : G.Adj t v := hv.1.1
    have hfv : deficiency G q v = 0 := hv.1.2.2
    have hcod_tv : codeg G t v = 0 := hv.2
    have hxv_not_adj : ¬ G.Adj x v := by
      intro hxv
      have hpos : 0 < codeg G t v := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
        ⟨mem_nbr_of_adj htx, mem_nbr_of_adj hxv.symm⟩⟩
      omega
    have hxv_ne : x ≠ v := fun h => by
      subst h; have := hX_unit x hx; dsimp only [G, q] at hfv; omega
    have hcomm := congr_arg (fun M => M x v) (BMat_mul_ZMat_comm G q)
    have hBZ_ge : (-1 : ℚ) ≤ (BMat G q * ZMat G q) x v := by
      rw [Matrix.mul_apply]
      have hZ_xv : ZMat G q x v = 0 := by
        rw [ZMat_offDiag G q hxv_ne, ite_eq_right hxv_not_adj]
        have hcod_xv_ge : 1 ≤ codeg G x v := Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr
          ⟨mem_nbr_of_adj htx.symm, mem_nbr_of_adj htv.symm⟩⟩
        have hcod_xv_le : codeg G x v ≤ 1 := (S.ext i).c4free x v hxv_ne
        change codeg G x v ≤ 1 at hcod_xv_le
        have hcod_xv : codeg G x v = 1 := by omega
        rw [hcod_xv]; norm_num
      have hterm_ge : ∀ w : V, (if w = t then (-1 : ℚ) else 0) ≤ BMat G q x w * ZMat G q w v := by
        intro w
        by_cases hwt : w = t
        · rw [ite_eq_left hwt, hwt]
          have hB : BMat G q x t = 1 := by
            rw [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply,
              ite_eq_left htx.symm, ite_eq_right (G.ne_of_adj htx.symm), add_zero]
          have hZ : ZMat G q t v = -1 := by
            rw [ZMat_offDiag G q (G.ne_of_adj htv), ite_eq_left htv, hft, hfv, hcod_tv]
            norm_num
          rw [hB, hZ]; norm_num
        · rw [ite_eq_right hwt]
          by_cases hwx : w = x
          · subst hwx; rw [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
              Matrix.diagonal_apply, ite_eq_right (G.loopless.irrefl _), ite_eq_left rfl, zero_add,
              hZ_xv, mul_zero]
          · simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply,
              ite_eq_right (Ne.symm hwx), add_zero]
            by_cases hxw : G.Adj x w
            · rw [ite_eq_left hxw, one_mul]
              have hwv_ne : w ≠ v := fun h => by subst h; exact hxv_not_adj hxw
              have hwv_not_adj : ¬ G.Adj w v := by
                intro hwv
                have hcod_xv : 2 ≤ codeg G x v := Finset.one_lt_card.mpr
                  ⟨t, Finset.mem_inter.mpr ⟨mem_nbr_of_adj htx.symm,
                      mem_nbr_of_adj htv.symm⟩,
                   w, Finset.mem_inter.mpr ⟨mem_nbr_of_adj hxw,
                      mem_nbr_of_adj hwv.symm⟩,
                   Ne.symm hwt⟩
                have hle1 := (S.ext i).c4free x v hxv_ne
                change codeg G x v ≤ 1 at hle1
                omega
              rw [ZMat_offDiag G q hwv_ne, ite_eq_right hwv_not_adj]
              have hcod1 : (codeg G w v : ℚ) ≤ 1 := by
                exact_mod_cast (S.ext i).c4free w v hwv_ne
              linarith
            · rw [ite_eq_right hxw, zero_mul]
      calc (-1 : ℚ) = ∑ w : V, (if w = t then (-1 : ℚ) else 0) := by simp
        _ ≤ ∑ w : V, BMat G q x w * ZMat G q w v := Finset.sum_le_sum fun w _ => hterm_ge w
    have hZB_le : (ZMat G q * BMat G q) x v ≤
        -2 + ((G.neighborFinset v ∩ posPartners G q x).card : ℚ) := by
      rw [Matrix.mul_apply]
      have hterm_eq : ∀ w : V, ZMat G q x w * BMat G q w v =
          if G.Adj w v then ZMat G q x w else 0 := fun w => by
        simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
        by_cases hwv : w = v
        · subst hwv; simp [hfv]
        · by_cases hadj : G.Adj w v <;> simp [hwv, hadj]
      simp_rw [hterm_eq, ← Finset.sum_filter]
      have heq_f : Finset.univ.filter (fun w => G.Adj w v) = G.neighborFinset v := by
        ext w; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [heq_f]
      have ht_mem : t ∈ G.neighborFinset v := mem_nbr_of_adj htv.symm
      rw [← Finset.add_sum_erase _ _ ht_mem]
      have hZt : ZMat G q x t ≤ -2 := by
        rw [ZMat_offDiag G q (G.ne_of_adj htx.symm), ite_eq_left htx.symm, hX_unit x hx, hft]
        push_cast
        have : (0 : ℚ) ≤ (codeg G x t : ℚ) := Nat.cast_nonneg _
        linarith
      have hrest : ∑ w ∈ (G.neighborFinset v).erase t, ZMat G q x w ≤
          ((G.neighborFinset v ∩ posPartners G q x).card : ℚ) := by
        have h1 : ∑ w ∈ (G.neighborFinset v).erase t, ZMat G q x w ≤
            ∑ w ∈ G.neighborFinset v, if w ∈ posPartners G q x then (1 : ℚ) else 0 := by
          have hle_sum : ∑ w ∈ (G.neighborFinset v).erase t, ZMat G q x w ≤
              ∑ w ∈ (G.neighborFinset v).erase t,
                if w ∈ posPartners G q x then (1 : ℚ) else 0 := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwv : w ∈ G.neighborFinset v := Finset.erase_subset _ _ hw
            have hwx : x ≠ w := fun h => by
              subst h; exact hxv_not_adj (adj_of_mem_nbr hwv).symm
            by_cases hwp : w ∈ posPartners G q x
            · rw [ite_eq_left hwp]
              exact ZMat_entry_le_one G q (B.hmax_deg i) (Finset.mem_sdiff.mp hx).1 w
            · rw [ite_eq_right hwp]
              rw [posPartners, Finset.mem_filter] at hwp
              by_contra hgt; exact hwp ⟨Finset.mem_univ w, by linarith⟩
          refine le_trans hle_sum (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by split_ifs <;> norm_num))
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter] at h1
        exact h1
      linarith
    have hpos_nonempty : 0 < (G.neighborFinset v ∩ posPartners G q x).card := by
      have h1 : (1 : ℚ) ≤ ((G.neighborFinset v ∩ posPartners G q x).card : ℚ) := by linarith
      exact_mod_cast (by linarith : (0 : ℚ) < ((G.neighborFinset v ∩ posPartners G q x).card : ℚ))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_nonempty
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  choose wf hwf_mem hwf_adj using fun v (hv : v ∈ R_t) => hex_w v hv
  have hRt_le_pos : R_t.card ≤ (posPartners G q x).card := by
    refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ R_t then wf v hv else t) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      simp only [dite_eq_left hv]
      exact hwf_mem v hv
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_coe] at hv1 hv2
      simp only [dite_eq_left hv1, dite_eq_left hv2] at heq
      by_contra hne
      have ht_not_pos : t ∉ posPartners G q x := by
        intro htp
        rw [posPartners, Finset.mem_filter] at htp
        rw [ZMat_offDiag G q (G.ne_of_adj htx.symm), ite_eq_left htx.symm, hX_unit x hx, hft] at htp
        push_cast at htp
        have : (0 : ℚ) ≤ (codeg G x t : ℚ) := Nat.cast_nonneg _
        linarith [htp.2]
      have hwt : t ≠ wf v1 hv1 := fun h => ht_not_pos (h ▸ hwf_mem v1 hv1)
      have h1 : v1 ∈ G.neighborFinset t ∩ G.neighborFinset (wf v1 hv1) := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv1).1).1,
         mem_nbr_of_adj (hwf_adj v1 hv1).symm⟩
      have h2 : v2 ∈ G.neighborFinset t ∩ G.neighborFinset (wf v1 hv1) := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1,
         mem_nbr_of_adj (heq ▸ (hwf_adj v2 hv2).symm)⟩
      have hcod := (S.ext i).c4free t (wf v1 hv1) hwt
      change codeg G t (wf v1 hv1) ≤ 1 at hcod
      have h2le : 2 ≤ codeg G t (wf v1 hv1) := Finset.one_lt_card.mpr ⟨v1, h1, v2, h2, hne⟩
      omega
  have hx_pos_le := B.hlight_pos i x (hX_sub_L hx)
  dsimp only [G, q] at *
  omega

private lemma packing_tau_high_tri (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i))
    (hT_zc : IsZeroCodegSet (S.G i) T)
    (hT_card : T.card = S.q i)
    (hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ (S.G i).Adj u v)
    (hT_le2 : ∀ t ∈ T, deficiency (S.G i) (S.q i) t ≤ 2)
    (hX_unit : ∀ x ∈ lowSet (S.G i) (S.q i) \ T, deficiency (S.G i) (S.q i) x = 1)
    (hX_indep : ∀ x ∈ lowSet (S.G i) (S.q i) \ T,
      ∀ y ∈ lowSet (S.G i) (S.q i) \ T, ¬ (S.G i).Adj x y)
    (hno_deep_adj_X : ∀ t ∈ T.filter (fun t => deficiency (S.G i) (S.q i) t = 2),
      ∀ x ∈ lowSet (S.G i) (S.q i) \ T, ¬ (S.G i).Adj t x)
    (htau_eq : ∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat =
      (T.filter fun t => deficiency (S.G i) (S.q i) t = 2).card)
    (htau_cast : ((∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat : ℕ) : ℤ) =
      ∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1))
    (hkT_zero : 2 * ((S.G i).edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card = 0)
    (hFpos_val : Fpos (S.G i) (S.q i) = S.q i +
      (∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat) +
      (lowSet (S.G i) (S.q i) \ T).card)
    (hq_gt_10 : 10 * B.C + 50 < S.q i) :
    highSet (S.G i) (S.q i) = ∅ ∧
    (∀ v ∈ lowSet (S.G i) (S.q i), deficiency (S.G i) (S.q i) v = 1) ∧
    (∀ x ∈ lowSet (S.G i) (S.q i) \ T, triCount (S.G i) x = 0) := by
  let V := Fin ((S.q i) ^ 2 + S.q i + 2)
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let X := Low \ T
  let tau : ℕ := ∑ t ∈ T, (deficiency G q t - 1).toNat
  let eT : ℕ := (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card
  let kT : ℕ := 2 * eT
  have heT0 : eT = 0 := by change 2 * eT = 0 at hkT_zero; omega
  have hno_high_of_no_adj : (∀ h ∈ highSet G q, ∀ x ∈ X, ¬ G.Adj h x) →
      highSet G q = ∅ := by
    intro hno
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h hh
    have hfh : deficiency G q h = -1 := highSet_deficiency_eq G q (B.hmax_deg i) hh
    have hZ0 := Z0Mat_row_sum G (S.ext i).c4free q (Fintype.card_fin _) h
    have hZ0_nonneg : 0 ≤ ∑ w : V, Z0Mat G h w :=
      Finset.sum_nonneg fun w _ => Z0Mat_nonneg G h w
    have hcf_ge : (q : ℤ) - 1 ≤ cf G q h := by
      rw [hfh] at hZ0; push_cast at hZ0
      have hq_z : (q : ℚ) - 1 ≤ (cf G q h : ℚ) := by linarith
      exact_mod_cast hq_z
    have hcf_le_T : cf G q h ≤ 2 * ((G.neighborFinset h ∩ T).card : ℤ) := by
      unfold cf
      have h1 : ∑ w ∈ G.neighborFinset h, deficiency G q w ≤
          ∑ w ∈ G.neighborFinset h ∩ T, deficiency G q w := by
        have hsplit := sum_sdiff_add_sum_inter (G.neighborFinset h) T (deficiency G q)
        have hsdiff : ∑ w ∈ G.neighborFinset h \ T, deficiency G q w ≤ 0 := by
          refine Finset.sum_nonpos fun w hw => ?_
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
          by_contra hgt
          have hw_low : w ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
          exact hno h hh w (Finset.mem_sdiff.mpr ⟨hw_low, hw.2⟩) hw.1
        linarith
      calc ∑ w ∈ G.neighborFinset h, deficiency G q w
          ≤ ∑ w ∈ G.neighborFinset h ∩ T, deficiency G q w := h1
        _ ≤ ∑ _w ∈ G.neighborFinset h ∩ T, (2 : ℤ) :=
            Finset.sum_le_sum fun w hw => hT_le2 w (Finset.mem_inter.mp hw).2
        _ = 2 * ((G.neighborFinset h ∩ T).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hT_le1 := zero_codeg_set_inter_nbr_le_one G hT_zc h
    omega
  have htau_and_high : tau = 0 ∧ highSet G q = ∅ := by
    by_cases hX_ne : X.Nonempty
    · obtain ⟨x, hx⟩ := hX_ne
      have h8_3 := phi_replace_X (S.ext i) T hT_zc hT_card (Finset.mem_sdiff.mp hx).2 (hX_unit x hx)
      change (∑ t ∈ T, (deficiency G q t - 1)) + (triCount G x : ℤ) ≤
        cf G q x - ((G.neighborFinset x ∩ T).card : ℤ) + (eT : ℤ) at h8_3
      change (tau : ℤ) = ∑ t ∈ T, (deficiency G q t - 1) at htau_cast
      rw [← htau_cast] at h8_3
      have hcf_x : cf G q x = ((G.neighborFinset x ∩ T).card : ℤ) -
          ((G.neighborFinset x ∩ highSet G q).card : ℤ) := by
        unfold cf
        have hpart : G.neighborFinset x =
            (G.neighborFinset x ∩ T) ∪ (G.neighborFinset x ∩ highSet G q) ∪
            (G.neighborFinset x ∩ regSet G q) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hxw
            by_cases hwT : w ∈ T
            · exact Or.inl (Or.inl ⟨hxw, hwT⟩)
            · by_cases hwh : w ∈ highSet G q
              · exact Or.inl (Or.inr ⟨hxw, hwh⟩)
              · refine Or.inr ⟨hxw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
                have hle0 : deficiency G q w ≤ 0 := by
                  by_contra hgt
                  have hw_low : w ∈ Low :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ w, by dsimp only [G, q] at *; omega⟩
                  dsimp only [Low, G, q] at hw_low
                  exact hX_indep x hx w (Finset.mem_sdiff.mpr ⟨hw_low, hwT⟩) hxw
                have hge0 : 0 ≤ deficiency G q w := by
                  by_contra hlt
                  exact hwh (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ w, by dsimp only [G, q] at *; omega⟩)
                omega
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hd1 : Disjoint (G.neighborFinset x ∩ T) (G.neighborFinset x ∩ highSet G q) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have h1 := (Finset.mem_filter.mp (hT_sub (Finset.mem_inter.mp hw1).2)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
          dsimp only [G, q] at h1 h2; omega
        have hd2 : Disjoint ((G.neighborFinset x ∩ T) ∪ (G.neighborFinset x ∩ highSet G q))
            (G.neighborFinset x ∩ regSet G q) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hr := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
          rcases Finset.mem_union.mp hw1 with h | h
          · have := (Finset.mem_filter.mp (hT_sub (Finset.mem_inter.mp h).2)).2
            dsimp only [G, q] at hr this; omega
          · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2; omega
        nth_rw 1 [hpart]; rw [Finset.sum_union hd2, Finset.sum_union hd1]
        have hT_s : ∑ w ∈ G.neighborFinset x ∩ T, deficiency G q w =
            ((G.neighborFinset x ∩ T).card : ℤ) := by
          have h1 : ∀ w ∈ G.neighborFinset x ∩ T, deficiency G q w = 1 := fun w hw => by
            have hwT := (Finset.mem_inter.mp hw).2
            have hw_low : 1 ≤ deficiency (S.G i) (S.q i) w :=
              (Finset.mem_filter.mp (hT_sub hwT)).2
            by_contra hne1
            have hle2_w := hT_le2 w hwT
            change deficiency (S.G i) (S.q i) w ≠ 1 at hne1
            have h2 : deficiency G q w = 2 := by
              change deficiency (S.G i) (S.q i) w = 2; omega
            exact hno_deep_adj_X w (Finset.mem_filter.mpr ⟨hwT, h2⟩) x hx
              (adj_of_mem_nbr (Finset.mem_inter.mp hw).1).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hH_s : ∑ w ∈ G.neighborFinset x ∩ highSet G q, deficiency G q w =
            -((G.neighborFinset x ∩ highSet G q).card : ℤ) := by
          have h1 : ∀ w ∈ G.neighborFinset x ∩ highSet G q, deficiency G q w = -1 := fun w hw =>
            highSet_deficiency_eq G q (B.hmax_deg i) (Finset.mem_inter.mp hw).2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        have hR_s : ∑ w ∈ G.neighborFinset x ∩ regSet G q, deficiency G q w = 0 :=
          Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
        rw [hT_s, hH_s, hR_s, add_zero, sub_eq_add_neg]
      have htau0 : tau = 0 := by omega
      have hno_h : ∀ h ∈ highSet G q, ∀ y ∈ X, ¬ G.Adj h y := by
        intro h hh y hy hhy
        have h8_3y := phi_replace_X (S.ext i) T hT_zc hT_card (Finset.mem_sdiff.mp hy).2
          (hX_unit y hy)
        change (∑ t ∈ T, (deficiency G q t - 1)) + (triCount G y : ℤ) ≤
          cf G q y - ((G.neighborFinset y ∩ T).card : ℤ) + (eT : ℤ) at h8_3y
        rw [← htau_cast] at h8_3y
        have hcf_y : cf G q y = ((G.neighborFinset y ∩ T).card : ℤ) -
            ((G.neighborFinset y ∩ highSet G q).card : ℤ) := by
          unfold cf
          have hpart : G.neighborFinset y =
              (G.neighborFinset y ∩ T) ∪ (G.neighborFinset y ∩ highSet G q) ∪
              (G.neighborFinset y ∩ regSet G q) := by
            ext w
            simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            constructor
            · intro hyw
              by_cases hwT : w ∈ T
              · exact Or.inl (Or.inl ⟨hyw, hwT⟩)
              · by_cases hwh : w ∈ highSet G q
                · exact Or.inl (Or.inr ⟨hyw, hwh⟩)
                · refine Or.inr ⟨hyw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
                  have hle0 : deficiency G q w ≤ 0 := by
                    by_contra hgt
                    have hw_low : w ∈ Low :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ w, by dsimp only [G, q] at *; omega⟩
                    dsimp only [Low, G, q] at hw_low
                    exact hX_indep y hy w (Finset.mem_sdiff.mpr ⟨hw_low, hwT⟩) hyw
                  have hge0 : 0 ≤ deficiency G q w := by
                    by_contra hlt
                    exact hwh (Finset.mem_filter.mpr
                      ⟨Finset.mem_univ w, by dsimp only [G, q] at *; omega⟩)
                  omega
            · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) <;> exact h1
          have hd1 : Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset y ∩ highSet G q) := by
            rw [Finset.disjoint_left]; intro w hw1 hw2
            have h1 := (Finset.mem_filter.mp (hT_sub (Finset.mem_inter.mp hw1).2)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
            dsimp only [G, q] at h1 h2; omega
          have hd2 : Disjoint ((G.neighborFinset y ∩ T) ∪ (G.neighborFinset y ∩ highSet G q))
              (G.neighborFinset y ∩ regSet G q) := by
            rw [Finset.disjoint_left]; intro w hw1 hw2
            have hr := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
            rcases Finset.mem_union.mp hw1 with h1 | h1
            · have := (Finset.mem_filter.mp (hT_sub (Finset.mem_inter.mp h1).2)).2
              dsimp only [G, q] at hr this; omega
            · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; omega
          nth_rw 1 [hpart]; rw [Finset.sum_union hd2, Finset.sum_union hd1]
          have hT_s : ∑ w ∈ G.neighborFinset y ∩ T, deficiency G q w =
              ((G.neighborFinset y ∩ T).card : ℤ) := by
            have h1 : ∀ w ∈ G.neighborFinset y ∩ T, deficiency G q w = 1 := fun w hw => by
              have hwT := (Finset.mem_inter.mp hw).2
              have hw_low : 1 ≤ deficiency (S.G i) (S.q i) w :=
                (Finset.mem_filter.mp (hT_sub hwT)).2
              by_contra hne1
              have hle2_w := hT_le2 w hwT
              change deficiency (S.G i) (S.q i) w ≠ 1 at hne1
              have h2 : deficiency G q w = 2 := by
                change deficiency (S.G i) (S.q i) w = 2; omega
              exact hno_deep_adj_X w (Finset.mem_filter.mpr ⟨hwT, h2⟩) y hy
                (adj_of_mem_nbr (Finset.mem_inter.mp hw).1).symm
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hH_s : ∑ w ∈ G.neighborFinset y ∩ highSet G q, deficiency G q w =
              -((G.neighborFinset y ∩ highSet G q).card : ℤ) := by
            have h1 : ∀ w ∈ G.neighborFinset y ∩ highSet G q, deficiency G q w = -1 := fun w hw =>
              highSet_deficiency_eq G q (B.hmax_deg i) (Finset.mem_inter.mp hw).2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
          have hR_s : ∑ w ∈ G.neighborFinset y ∩ regSet G q, deficiency G q w = 0 :=
            Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
          rw [hT_s, hH_s, hR_s, add_zero, sub_eq_add_neg]
        have hin : h ∈ G.neighborFinset y ∩ highSet G q :=
          Finset.mem_inter.mpr ⟨mem_nbr_of_adj hhy.symm, hh⟩
        have hpos : 0 < (G.neighborFinset y ∩ highSet G q).card := Finset.card_pos.mpr ⟨h, hin⟩
        omega
      exact ⟨htau0, hno_high_of_no_adj hno_h⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hX_ne
      have hhigh_empty := hno_high_of_no_adj fun _ _ x hx => by rw [hX_ne] at hx; simp at hx
      have htau0 : tau = 0 := by
        by_contra hne
        have htau_pos : 0 < tau := Nat.pos_of_ne_zero hne
        obtain ⟨t, ht_Td⟩ := Finset.card_pos.mp (by rw [← htau_eq]; exact htau_pos)
        have htT : t ∈ T := (Finset.mem_filter.mp ht_Td).1
        have hft : deficiency G q t = 2 := (Finset.mem_filter.mp ht_Td).2
        have h8_4 := phi_replace_T_deep (S.ext i) T hT_zc hT_card htT hft
        change (∑ u ∈ T, (deficiency G q u - 1)) + (triCount G t : ℤ) ≤
          1 + cf G q t + (eT : ℤ) - 2 * ((G.neighborFinset t ∩ T).card : ℤ) at h8_4
        change (tau : ℤ) = ∑ t ∈ T, (deficiency G q t - 1) at htau_cast
        rw [← htau_cast] at h8_4
        have hcf_t0 : cf G q t = 0 := by
          unfold cf
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [SimpleGraph.mem_neighborFinset] at hw
          have hw_not_T : w ∉ T := fun hwT => hT_indep t htT w hwT hw
          have hw_not_X : w ∉ X := by rw [hX_ne]; simp
          have hw_not_low : w ∉ Low := fun hwl => hw_not_X (Finset.mem_sdiff.mpr ⟨hwl, hw_not_T⟩)
          have hw_not_high : w ∉ highSet G q := by rw [hhigh_empty]; simp
          have hle0 : deficiency G q w ≤ 0 := by
            by_contra hgt; exact hw_not_low (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
          have hge0 : 0 ≤ deficiency G q w := by
            by_contra hlt; exact hw_not_high (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
          omega
        have htau_eq1 : tau = 1 := by omega
        have hX0 : X.card = 0 := by rw [hX_ne]; simp
        have hq_even : 2 ∣ q := by
          have hk_pos : 1 ≤ S.k i := by have := S.k_ge i; omega
          change 2 ∣ 4 ^ S.k i
          exact dvd_pow (by norm_num : 2 ∣ 4) (by omega)
        have hFpos_even : 2 ∣ Fpos G q := by
          have hsum : (Fpos G q : ℤ) = ∑ v : V, deficiency G q v := by
            unfold Fpos; push_cast
            refine Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg ?_
            by_contra hlt
            have hv : v ∈ highSet G q := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
            rw [hhigh_empty] at hv; simp at hv
          have hdeg : (∑ v : V, deficiency G q v) =
              ((q : ℤ) ^ 2 + (q : ℤ) + 2) * ((q : ℤ) + 1) - 2 * (G.edgeFinset.card : ℤ) := by
            simp only [deficiency, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            have hV : Fintype.card V = q ^ 2 + q + 2 := Fintype.card_fin _
            have hs : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
              exact_mod_cast G.sum_degrees_eq_twice_card_edges
            rw [hs, hV]; push_cast; ring
          obtain ⟨m, hm⟩ := hq_even
          have hq2 : (2 : ℤ) ∣ ((q : ℤ) ^ 2 + (q : ℤ) + 2) :=
            ⟨2 * (m : ℤ) ^ 2 + (m : ℤ) + 1, by rw [hm]; push_cast; ring⟩
          obtain ⟨r, hr⟩ := hq2
          have hev : (Fpos G q : ℤ) = 2 * (r * ((q : ℤ) + 1) - (G.edgeFinset.card : ℤ)) := by
            rw [hsum, hdeg, hr]; ring
          omega
        dsimp only [G, q, tau, X, Low] at *
        omega
      exact ⟨htau0, hhigh_empty⟩
  rcases htau_and_high with ⟨htau0, hhigh_empty⟩
  have hLow_unit : ∀ v ∈ Low, deficiency G q v = 1 := by
    intro v hv
    by_cases hvT : v ∈ T
    · have hv_low : 1 ≤ deficiency (S.G i) (S.q i) v :=
        (Finset.mem_filter.mp (hT_sub hvT)).2
      by_contra hne1
      have hle2_v := hT_le2 v hvT
      change deficiency (S.G i) (S.q i) v ≠ 1 at hne1
      have h2 : deficiency G q v = 2 := by
        change deficiency (S.G i) (S.q i) v = 2; omega
      have hpos : 0 < tau := by
        change tau = (T.filter fun t => deficiency G q t = 2).card at htau_eq
        rw [htau_eq]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvT, h2⟩⟩
      omega
    · exact hX_unit v (Finset.mem_sdiff.mpr ⟨hv, hvT⟩)
  have hX_tri : ∀ x ∈ X, triCount G x = 0 := by
    intro x hx
    have h8_3 := phi_replace_X (S.ext i) T hT_zc hT_card (Finset.mem_sdiff.mp hx).2 (hX_unit x hx)
    change (∑ t ∈ T, (deficiency G q t - 1)) + (triCount G x : ℤ) ≤
      cf G q x - ((G.neighborFinset x ∩ T).card : ℤ) + (eT : ℤ) at h8_3
    change (tau : ℤ) = ∑ t ∈ T, (deficiency G q t - 1) at htau_cast
    rw [← htau_cast] at h8_3
    have hcf_x : cf G q x = ((G.neighborFinset x ∩ T).card : ℤ) := by
      unfold cf
      have hpart : G.neighborFinset x =
          (G.neighborFinset x ∩ T) ∪ (G.neighborFinset x ∩ regSet G q) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hxw
          by_cases hwT : w ∈ T
          · exact Or.inl ⟨hxw, hwT⟩
          · refine Or.inr ⟨hxw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
            have hle0 : deficiency G q w ≤ 0 := by
              by_contra hgt
              have hw_low : w ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
              dsimp only [Low, G, q] at hw_low
              exact hX_indep x hx w (Finset.mem_sdiff.mpr ⟨hw_low, hwT⟩) hxw
            have hge0 : 0 ≤ deficiency G q w := by
              by_contra hlt
              have hwh : w ∈ highSet G q := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
              rw [hhigh_empty] at hwh; simp at hwh
            omega
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd : Disjoint (G.neighborFinset x ∩ T) (G.neighborFinset x ∩ regSet G q) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have h1 := hLow_unit w (hT_sub (Finset.mem_inter.mp hw1).2)
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
        omega
      nth_rw 1 [hpart]; rw [Finset.sum_union hd]
      have hT_s : ∑ w ∈ G.neighborFinset x ∩ T, deficiency G q w =
          ((G.neighborFinset x ∩ T).card : ℤ) := by
        have h1 : ∀ w ∈ G.neighborFinset x ∩ T, deficiency G q w = 1 := fun w hw =>
          hLow_unit w (hT_sub (Finset.mem_inter.mp hw).2)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hR_s : ∑ w ∈ G.neighborFinset x ∩ regSet G q, deficiency G q w = 0 :=
        Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      rw [hT_s, hR_s, add_zero]
    omega
  exact ⟨hhigh_empty, hLow_unit, hX_tri⟩

private lemma packing_h8_2 (S : AssumedSeq) (i : ℕ)
    (T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)))
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i))
    (hT_zc : IsZeroCodegSet (S.G i) T)
    (hT_card : T.card = S.q i)
    (hT_le2 : ∀ t ∈ T, deficiency (S.G i) (S.q i) t ≤ 2)
    (htau_le : (∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat) ≤ (S.q i) ^ 2)
    (hkT_sum : 2 * ((S.G i).edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card =
      ∑ t ∈ T, ((S.G i).neighborFinset t ∩ T).card)
    (hdisj_NT : (T : Set (Fin ((S.q i) ^ 2 + S.q i + 2))).PairwiseDisjoint
      (fun t => (S.G i).neighborFinset t))
    (hNT_card : (T.biUnion fun t => (S.G i).neighborFinset t).card =
      (S.q i) ^ 2 - (∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat))
    (hNT_T : ((T.biUnion fun t => (S.G i).neighborFinset t) ∩ T).card =
      2 * ((S.G i).edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card) :
    ((2 * ((S.G i).edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card : ℕ) : ℤ) *
      (((S.q i : ℤ) - 4 -
        ((∑ t ∈ T, (deficiency (S.G i) (S.q i) t - 1).toNat : ℕ) : ℤ) -
        ((2 * ((S.G i).edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card : ℕ) : ℤ))) ≤
      ((lowSet (S.G i) (S.q i) \ T).card : ℤ) := by
  let V := Fin ((S.q i) ^ 2 + S.q i + 2)
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let X := Low \ T
  let tau : ℕ := ∑ t ∈ T, (deficiency G q t - 1).toNat
  let eT : ℕ := (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card
  let kT : ℕ := 2 * eT
  let NT := T.biUnion fun t => G.neighborFinset t
  let T_paired := T.filter fun t => (G.neighborFinset t ∩ T).card = 1
  have hTp_card : T_paired.card = kT := by
    change kT = ∑ t ∈ T, (G.neighborFinset t ∩ T).card at hkT_sum
    rw [hkT_sum]
    have h1 : ∀ t ∈ T, (G.neighborFinset t ∩ T).card = if t ∈ T_paired then 1 else 0 :=
      fun t ht => by
      have hle1 := zero_codeg_set_inter_nbr_le_one G hT_zc t
      by_cases h : (G.neighborFinset t ∩ T).card = 1
      · simp [T_paired, ht, h]
      · have h0 : (G.neighborFinset t ∩ T).card = 0 := by omega
        simp [T_paired, ht, h0]
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
    congr 1; ext t; simp [T_paired]
  let Ext := Finset.univ \ (T ∪ NT)
  have hExt_card : (Ext.card : ℤ) = 2 + (tau : ℤ) + (kT : ℤ) := by
    have hU := Finset.card_union_add_card_inter T NT
    have hinter : (T ∩ NT).card = kT := by rw [Finset.inter_comm]; exact hNT_T
    have hsubU : (T ∪ NT).card ≤ q ^ 2 + q + 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T ∪ NT)
    have hExt_nat : Ext.card = (q ^ 2 + q + 2) - (T ∪ NT).card := by
      have hcs := Finset.card_sdiff_add_card_inter
        (Finset.univ : Finset (Fin (q ^ 2 + q + 2))) (T ∪ NT)
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcs
      dsimp only [Ext]
      omega
    change NT.card = q ^ 2 - tau at hNT_card
    change (NT ∩ T).card = kT at hNT_T
    zify [hsubU, htau_le] at hExt_nat hU
    linarith [show (T.card : ℤ) = (q : ℤ) by exact_mod_cast hT_card,
      show (NT.card : ℤ) = (q : ℤ) ^ 2 - (tau : ℤ) by exact_mod_cast hNT_card,
      show ((T ∩ NT).card : ℤ) = (kT : ℤ) by exact_mod_cast hinter]
  have hper_t : ∀ t ∈ T_paired,
      (q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ) ≤ ((G.neighborFinset t ∩ X).card : ℤ) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have htm_card : (G.neighborFinset t ∩ T).card = 1 := (Finset.mem_filter.mp ht).2
    obtain ⟨tm, htm⟩ := Finset.card_eq_one.mp htm_card
    have htm_mem : tm ∈ G.neighborFinset t ∩ T := by rw [htm]; exact Finset.mem_singleton_self _
    have htm_adj : G.Adj t tm := adj_of_mem_nbr (Finset.mem_inter.mp htm_mem).1
    have htm_T : tm ∈ T := (Finset.mem_inter.mp htm_mem).2
    have hdt_ge : q - 1 ≤ G.degree t := by
      have hle := hT_le2 t htT; unfold deficiency at hle; dsimp only [G, q] at *; omega
    have hS_le_Ext : (G.neighborFinset t \ Low).card ≤ Ext.card := by
      have hex : ∀ v ∈ G.neighborFinset t \ Low, ∃ w ∈ Ext, G.Adj v w := by
        intro v hv
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hv
        have hdv : q + 1 ≤ G.degree v := by
          have hv2 : v ∉ Low := hv.2
          dsimp only [Low] at hv2
          rw [lowSet, Finset.mem_filter] at hv2
          dsimp only [G, q] at hv2 ⊢
          unfold deficiency at hv2
          by_contra hlt; exact hv2 ⟨Finset.mem_univ v, by omega⟩
        have hcov_le : (G.neighborFinset v ∩ (T ∪ NT)).card ≤ q := by
          have hsub : G.neighborFinset v ∩ (T ∪ NT) ⊆
              insert t ((T.erase tm).biUnion fun t' =>
                G.neighborFinset v ∩ G.neighborFinset t') := by
            intro w hw
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hw
            rcases hw.2 with hwT | hwNT
            · by_cases hwt : w = t
              · rw [hwt]; exact Finset.mem_insert_self _ _
              · exfalso
                have hcod := hT_zc t htT w hwT (Ne.symm hwt)
                have hpos : 0 < codeg G t w := Finset.card_pos.mpr
                  ⟨v, Finset.mem_inter.mpr ⟨mem_nbr_of_adj hv.1,
                    mem_nbr_of_adj hw.1.symm⟩⟩
                dsimp only [G] at hcod hpos
                omega
            · rw [Finset.mem_biUnion] at hwNT
              obtain ⟨t', ht'T, hwt'⟩ := hwNT
              by_cases ht'm : t' = tm
              · rw [ht'm] at hwt'
                have hv_ne_tm : v ≠ tm := fun h => hv.2 (h ▸ hT_sub htm_T)
                have hcod1 : codeg G v tm ≤ 1 := (S.ext i).c4free v tm hv_ne_tm
                have h1 : t ∈ G.neighborFinset v ∩ G.neighborFinset tm := Finset.mem_inter.mpr
                  ⟨mem_nbr_of_adj hv.1.symm,
                    mem_nbr_of_adj htm_adj.symm⟩
                have h2 : w ∈ G.neighborFinset v ∩ G.neighborFinset tm := Finset.mem_inter.mpr
                  ⟨mem_nbr_of_adj hw.1, hwt'⟩
                have hwt : w = t := by
                  by_contra hne
                  have h2le : 2 ≤ codeg G v tm := Finset.one_lt_card.mpr ⟨w, h2, t, h1, hne⟩
                  omega
                rw [hwt]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t',
                  Finset.mem_erase.mpr ⟨ht'm, ht'T⟩,
                  Finset.mem_inter.mpr ⟨mem_nbr_of_adj hw.1, hwt'⟩⟩)
          have hcard_rhs : (insert t ((T.erase tm).biUnion fun t' =>
              G.neighborFinset v ∩ G.neighborFinset t')).card ≤ q := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            have hbi : ((T.erase tm).biUnion fun t' =>
                G.neighborFinset v ∩ G.neighborFinset t').card ≤ q - 1 := by
              calc ((T.erase tm).biUnion fun t' =>
                    G.neighborFinset v ∩ G.neighborFinset t').card
                  ≤ ∑ t' ∈ T.erase tm, (G.neighborFinset v ∩ G.neighborFinset t').card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _t' ∈ T.erase tm, 1 := Finset.sum_le_sum fun t' ht' => by
                    have hv_ne : v ≠ t' := fun h =>
                      hv.2 (h ▸ hT_sub (Finset.erase_subset _ _ ht'))
                    exact (S.ext i).c4free v t' hv_ne
                _ = (T.erase tm).card := by simp
                _ = q - 1 := by rw [Finset.card_erase_of_mem htm_T, hT_card]
            have hq_pos : 1 ≤ q := by
              have hpos : 0 < T.card := Finset.card_pos.mpr ⟨tm, htm_T⟩
              dsimp only [q]; omega
            dsimp only [q] at *
            omega
          exact le_trans (Finset.card_le_card hsub) hcard_rhs
        have hpos_ext : 0 < (G.neighborFinset v \ (T ∪ NT)).card := by
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (T ∪ NT)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
          dsimp only [G, q] at *
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_ext
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw.2⟩, hw.1⟩
      choose wf hwf_mem hwf_adj using fun v (hv : v ∈ G.neighborFinset t \ Low) => hex v hv
      refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ G.neighborFinset t \ Low then
          wf v hv else t) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe] at hv ⊢
        simp only [dite_eq_left hv]
        exact hwf_mem v hv
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_coe] at hv1 hv2
        simp only [dite_eq_left hv1, dite_eq_left hv2] at heq
        by_contra hne
        have hw1 : v1 ∈ G.neighborFinset t ∩ G.neighborFinset (wf v1 hv1) := Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hv1).1,
            mem_nbr_of_adj (hwf_adj v1 hv1).symm⟩
        have hw2 : v2 ∈ G.neighborFinset t ∩ G.neighborFinset (wf v1 hv1) := Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hv2).1,
            mem_nbr_of_adj (heq ▸ (hwf_adj v2 hv2).symm)⟩
        have hwt : t ≠ wf v1 hv1 := fun h =>
          (Finset.mem_sdiff.mp (hwf_mem v1 hv1)).2 (Finset.mem_union_left _ (h ▸ htT))
        have hcod := (S.ext i).c4free t (wf v1 hv1) hwt
        have h2le : 2 ≤ codeg G t (wf v1 hv1) := Finset.one_lt_card.mpr ⟨v1, hw1, v2, hw2, hne⟩
        dsimp only [G] at h2le
        change codeg (S.G i) t (wf v1 hv1) ≤ 1 at hcod
        omega
    have hpart_t : (G.neighborFinset t \ Low).card + 1 + (G.neighborFinset t ∩ X).card =
        G.degree t := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset t) Low
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h2 : G.neighborFinset t ∩ Low =
          (G.neighborFinset t ∩ T) ∪ (G.neighborFinset t ∩ X) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, X]
        constructor
        · rintro ⟨hw1, hw2⟩
          by_cases hwT : w ∈ T
          · exact Or.inl ⟨hw1, hwT⟩
          · exact Or.inr ⟨hw1, hw2, hwT⟩
        · rintro (⟨hw1, hwT⟩ | ⟨hw1, hw2, _⟩)
          · exact ⟨hw1, hT_sub hwT⟩
          · exact ⟨hw1, hw2⟩
      have hdisj_t : Disjoint (G.neighborFinset t ∩ T) (G.neighborFinset t ∩ X) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (Finset.mem_inter.mp hw1).2
      rw [h2, Finset.card_union_of_disjoint hdisj_t, htm_card] at h1
      omega
    omega
  have hsum_Tp : (kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤
      ∑ t ∈ T_paired, ((G.neighborFinset t ∩ X).card : ℤ) := by
    calc (kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ))
        = ∑ _t ∈ T_paired, ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hTp_card]
      _ ≤ ∑ t ∈ T_paired, ((G.neighborFinset t ∩ X).card : ℤ) := Finset.sum_le_sum hper_t
  have hsum_X : ∑ t ∈ T_paired, (G.neighborFinset t ∩ X).card ≤ X.card := by
    have hbi : (T_paired.biUnion fun t => G.neighborFinset t ∩ X).card =
        ∑ t ∈ T_paired, (G.neighborFinset t ∩ X).card := by
      refine Finset.card_biUnion fun t1 ht1 t2 ht2 hne => ?_
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hdisj_NT (Finset.filter_subset _ _ ht1) (Finset.filter_subset _ _ ht2) hne)
    rw [← hbi]
    refine Finset.card_le_card fun w hw => ?_
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨_, _, hw⟩
    exact (Finset.mem_inter.mp hw).2
  have hsum_X_z : (∑ t ∈ T_paired, ((G.neighborFinset t ∩ X).card : ℤ)) ≤ (X.card : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_X
  linarith

lemma full_packing_structure (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ I0 : ℕ, ∀ i, I0 ≤ i →
      ∃ T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T ⊆ lowSet (S.G i) (S.q i) ∧
        T.card = S.q i ∧
        IsZeroCodegSet (S.G i) T ∧
        (∀ u ∈ T, ∀ v ∈ T, ¬ (S.G i).Adj u v) ∧
        highSet (S.G i) (S.q i) = ∅ ∧
        (∀ v ∈ lowSet (S.G i) (S.q i), deficiency (S.G i) (S.q i) v = 1) ∧
        (∀ x ∈ lowSet (S.G i) (S.q i) \ T, ∀ y ∈ lowSet (S.G i) (S.q i) \ T,
          ¬ (S.G i).Adj x y) ∧
        (∀ x ∈ lowSet (S.G i) (S.q i) \ T, triCount (S.G i) x = 0) := by
  obtain ⟨K_out, I_ps, hps⟩ := packing_size_eq_q S B
  -- From (8.2), if k_T ≥ q / 10, then q - 4 - τ - k_T ≤ 10 * (q + 2 + B.C) / q ≤ 20
  obtain ⟨H_0, I_hc, hhc⟩ := hole_count_contradiction S B 2 K_out 2
  let K_h : ℕ := H_0 + B.C + 30
  let M_k1 : ℕ := Nat.ceil ((K_h : ℚ) / (2 * S.eps)) + 2
  -- Also need q large enough for:
  -- 1) q / 5 > 11 + 5*B.C/q + q/20  (for τ < q/5)
  -- 2) (7/5)*q - 8 > q + B.C + 2  (for k_T = 0)
  -- 3) B.θ * q > 3 * B.C + K_out  (for X ∩ hubSet = ∅)
  -- 4) q - 1 - 8 * B.C > B.C  (for no t ∈ T_deep adjacent to x ∈ X)
  let M_q : ℕ := max (100 + 8 * B.C * B.K0) (max (10 * B.C + 50)
    (Nat.ceil ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ) + 2))
  refine ⟨max (max I_ps I_hc) (max M_k1 (M_q + 1)), fun i hi => ?_⟩
  let G := S.G i
  let q := S.q i
  let V := Fin (q ^ 2 + q + 2)
  let Low := lowSet G q
  let L := lightSet G q B.θ
  have hq_gt : M_q < q := by
    have hki : M_q + 1 < S.k i := by have := S.k_ge i; omega
    have hpow : S.k i < 4 ^ S.k i := Nat.lt_pow_self (by norm_num)
    change M_q < 4 ^ S.k i; omega
  obtain ⟨T, hT_nl, hT_zc, hT_card, hT_out⟩ :=
    hps i (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi))
  have hT_sub : T ⊆ Low := Finset.Subset.trans hT_nl Finset.sdiff_subset
  let X := Low \ T
  have hX_unit : ∀ x ∈ X, deficiency G q x = 1 := fun x hx => by
    have hxL := (Finset.mem_sdiff.mp hx).1
    have hxT := (Finset.mem_sdiff.mp hx).2
    have hle := replaceNbrs_card_le_deg (S.ext i) x T hxT hT_zc
    rw [hT_card] at hle
    have hle' : q ≤ G.degree x := hle
    dsimp only [Low] at hxL
    rw [lowSet, Finset.mem_filter] at hxL
    dsimp only [G, q] at hxL hle' ⊢
    unfold deficiency at hxL ⊢
    omega
  have hT_le2 : ∀ t ∈ T, deficiency G q t ≤ 2 := fun t ht => by
    have hle := replaceNbrs_card_le_deg (S.ext i) t (T.erase t) (Finset.notMem_erase t T)
      (fun u hu v hv huv => hT_zc u (Finset.erase_subset _ _ hu) v
        (Finset.erase_subset _ _ hv) huv)
    rw [Finset.card_erase_of_mem ht, hT_card] at hle
    have hle' : q - 1 ≤ G.degree t := hle
    dsimp only [G, q] at hle' ⊢
    unfold deficiency
    omega
  let tau : ℕ := ∑ t ∈ T, (deficiency G q t - 1).toNat
  let T_deep := T.filter fun t => deficiency G q t = 2
  have htau_eq : tau = T_deep.card := by
    unfold tau
    have h1 : ∀ t ∈ T, (deficiency G q t - 1).toNat = if t ∈ T_deep then 1 else 0 := fun t ht => by
      have ht_low := hT_sub ht
      dsimp only [Low] at ht_low
      rw [lowSet, Finset.mem_filter] at ht_low
      have ht_le := hT_le2 t ht
      dsimp only [G, q] at ht_low ht_le ⊢
      by_cases h2 : deficiency (S.G i) (S.q i) t = 2
      · simp [T_deep, G, q, ht, h2]
      · have h1 : deficiency (S.G i) (S.q i) t = 1 := by omega
        simp [T_deep, G, q, ht, h1]
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
    congr 1; ext t; simp [T_deep]
  let eT : ℕ := (G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ T).card
  let kT : ℕ := 2 * eT
  have hkT_sum : kT = ∑ t ∈ T, (G.neighborFinset t ∩ T).card := by
    have hsub : ∀ t ∈ T, (G.neighborFinset t ∩ T).card ≤ 1 := fun t _ =>
      zero_codeg_set_inter_nbr_le_one G hT_zc t
    -- Double count edges inside T:
    have hhand : ∑ t ∈ T, (G.neighborFinset t ∩ T).card = 2 * eT := by
      have h1 : ∑ t ∈ T, (G.neighborFinset t ∩ T).card =
          ∑ t ∈ T, ∑ u ∈ T, if G.Adj t u then 1 else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_boole]
        congr 1; ext u; simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          and_comm]
      have h2 : 2 * eT = ∑ t ∈ T, ∑ u ∈ T, if G.Adj t u then 1 else 0 := by
        -- Each edge e ∈ G.edgeFinset with endpoints in T contributes 2 to the double sum
        let H_T : SimpleGraph {t // t ∈ T} := G.induce T
        have hh := H_T.sum_degrees_eq_twice_card_edges
        have heq_e : H_T.edgeFinset.card = eT := by
          refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
          · intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with | _ a b =>
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            refine ⟨he, fun u hu => ?_⟩
            rw [Sym2.map_mk, Sym2.mem_iff] at hu
            rcases hu with rfl | rfl
            · exact a.2
            · exact b.2
          · intro e1 _ e2 _ heq
            induction e1 using Sym2.ind with | _ a1 b1 =>
            induction e2 using Sym2.ind with | _ a2 b2 =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff] at heq ⊢
            exact heq
          · intro e he
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with | _ a b =>
            refine ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩,
              ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact he.1
        have heq_deg : ∑ t : {t // t ∈ T}, H_T.degree t =
            ∑ t ∈ T, ∑ u ∈ T, if G.Adj t u then 1 else 0 := by
          have hd : ∀ t : {t // t ∈ T}, H_T.degree t = ∑ u ∈ T, if G.Adj t.1 u then 1 else 0 :=
            fun t => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
            refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
            · intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              exact Finset.mem_filter.mpr ⟨u.2, hu⟩
            · intro u1 _ u2 _ h; exact Subtype.ext h
            · intro u hu
              rw [Finset.mem_filter] at hu
              exact ⟨⟨u, hu.1⟩, mem_nbr_of_adj hu.2, rfl⟩
          simp_rw [hd]
          exact Finset.sum_coe_sort T (fun t => ∑ u ∈ T, if G.Adj t u then 1 else 0)
        rw [← heq_e, ← heq_deg, hh]
      exact h1.trans h2.symm
    exact hhand.symm
  -- Prove (8.1) and (8.2):
  let NT := T.biUnion fun t => G.neighborFinset t
  let Holes := (Finset.univ \ Low) \ NT
  let eta := (X ∩ NT).card
  have hFpos_eq := Fpos_eq_assumed S B i
  have hFpos_val : Fpos G q = q + tau + X.card := by
    have h1 : Fpos G q = ∑ v ∈ Low, (deficiency G q v).toNat := by
      unfold Fpos
      rw [← Finset.sum_subset (Finset.subset_univ Low)]
      intro v _ hv
      dsimp only [Low] at hv
      rw [lowSet, Finset.mem_filter] at hv
      have : deficiency G q v ≤ 0 := by
        by_contra hgt
        exact hv ⟨Finset.mem_univ v, lt_of_not_ge hgt⟩
      exact Int.toNat_of_nonpos this
    have hpart := sum_sdiff_add_sum_inter Low T (fun v => (deficiency G q v).toNat)
    rw [Finset.inter_eq_right.mpr hT_sub] at hpart
    dsimp only [G, q] at hpart
    have hX_s : ∑ x ∈ X, (deficiency G q x).toNat = X.card := by
      have h2 : ∀ x ∈ X, (deficiency G q x).toNat = 1 := fun x hx => by rw [hX_unit x hx]; rfl
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
    have hT_s : ∑ t ∈ T, (deficiency G q t).toNat = q + tau := by
      have h2 : ∀ t ∈ T, (deficiency G q t).toNat = 1 + (deficiency G q t - 1).toNat :=
        fun t ht => by
        have ht_low := hT_sub ht
        dsimp only [Low] at ht_low
        rw [lowSet, Finset.mem_filter] at ht_low
        dsimp only [G, q] at ht_low ⊢
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        hT_card]
    dsimp only [G, q, X] at h1 hpart hX_s hT_s ⊢
    omega
  have hdisj_NT : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 →
      Disjoint (G.neighborFinset t1) (G.neighborFinset t2) := fun t1 ht1 t2 ht2 hne => by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hcod := hT_zc t1 ht1 t2 ht2 hne
    have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
    dsimp only [G] at hcod hpos
    omega
  have hNT_card : NT.card = q ^ 2 - tau := by
    rw [Finset.card_biUnion hdisj_NT]
    have h1 : ∀ t ∈ T, G.degree t = q - (deficiency G q t - 1).toNat := fun t ht => by
      have ht_low := hT_sub ht
      dsimp only [Low] at ht_low
      rw [lowSet, Finset.mem_filter] at ht_low
      dsimp only [G, q] at ht_low ⊢
      unfold deficiency at ht_low ⊢; omega
    have hdeg_sum : ∑ t ∈ T, G.degree t + tau = q ^ 2 := by
      have h2 : ∑ t ∈ T, (G.degree t + (deficiency G q t - 1).toNat) = ∑ _t ∈ T, q :=
        Finset.sum_congr rfl fun t ht => by have := h1 t ht; have := hT_le2 t ht; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hT_card] at h2
      dsimp only [tau] at h2 ⊢
      rw [show q * q = q ^ 2 by ring] at h2
      exact h2
    have h3 : ∑ t ∈ T, (G.neighborFinset t).card = ∑ t ∈ T, G.degree t :=
      Finset.sum_congr rfl fun t _ => SimpleGraph.card_neighborFinset_eq_degree G t
    omega
  have hNT_T : (NT ∩ T).card = kT := by
    rw [hkT_sum]
    have h1 : NT ∩ T = T.biUnion (fun t => G.neighborFinset t ∩ T) := by
      ext w
      simp only [NT, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨t, ht, hwt⟩, hwT⟩; exact ⟨t, ht, hwt, hwT⟩
      · rintro ⟨t, ht, hwt, hwT⟩; exact ⟨⟨t, ht, hwt⟩, hwT⟩
    rw [h1, Finset.card_biUnion]
    intro t1 ht1 t2 ht2 hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (hdisj_NT t1 ht1 t2 ht2 hne)
  have hNT_Low : (NT ∩ Low).card = kT + eta := by
    have heq : NT ∩ Low = (NT ∩ T) ∪ (X ∩ NT) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, X]
      constructor
      · rintro ⟨hwNT, hwL⟩
        by_cases hwT : w ∈ T
        · exact Or.inl ⟨hwNT, hwT⟩
        · exact Or.inr ⟨⟨hwL, hwT⟩, hwNT⟩
      · rintro (⟨hwNT, hwT⟩ | ⟨⟨hwL, _⟩, hwNT⟩)
        · exact ⟨hwNT, hT_sub hwT⟩
        · exact ⟨hwNT, hwL⟩
    have hdisj : Disjoint (NT ∩ T) (X ∩ NT) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).2
    rw [heq, Finset.card_union_of_disjoint hdisj, hNT_T]
  have htau_le : tau ≤ q ^ 2 := by
    have h1 : tau ≤ T.card := by rw [htau_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [hT_card] at h1
    have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
    have hq_sq : q ≤ q ^ 2 := by nlinarith
    change tau ≤ q at h1
    omega
  have h8_1 : (Holes.card : ℤ) =
      2 * (S.a i : ℤ) + 2 * (tau : ℤ) + (kT : ℤ) + (eta : ℤ) - (q : ℤ) -
        ((highSet G q).card : ℤ) := by
    have hLow_card : Low.card = q + X.card := by
      have h := Finset.card_sdiff_add_card_inter Low T
      rw [Finset.inter_eq_right.mpr hT_sub, hT_card] at h
      dsimp only [X, q] at h ⊢
      omega
    have hH_eq : Holes.card = (q ^ 2 + q + 2) - Low.card - (NT.card - (NT ∩ Low).card) := by
      have hsub1 : NT \ Low ⊆ Finset.univ \ Low :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have h1 : Holes = (Finset.univ \ Low) \ (NT \ Low) := by
        ext w; simp only [Holes, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hcs1 := Finset.card_sdiff_add_card_inter (Finset.univ \ Low) (NT \ Low)
      rw [Finset.inter_eq_right.mpr hsub1, ← h1] at hcs1
      have hcs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (q ^ 2 + q + 2))) Low
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcs2
      have h2 := Finset.card_sdiff_add_card_inter NT Low
      omega
    have hsub1 : Low.card ≤ q ^ 2 + q + 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Low
    have hsub2 : NT.card - (NT ∩ Low).card ≤ (q ^ 2 + q + 2) - Low.card := by
      have h := Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Finset.subset_univ NT) (Finset.Subset.refl Low))
      have hcs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (q ^ 2 + q + 2))) Low
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcs2
      have h2 := Finset.card_sdiff_add_card_inter NT Low
      omega
    have hNT_le : (NT ∩ Low).card ≤ NT.card := Finset.card_le_card Finset.inter_subset_left
    zify [hsub1, hsub2, hNT_le, htau_le] at hH_eq
    have hFpos_eq' : (Fpos G q : ℤ) =
        2 * (q : ℤ) + 2 - 2 * (S.a i : ℤ) + ((highSet G q).card : ℤ) := hFpos_eq
    linarith [hFpos_eq',
      show (Fpos G q : ℤ) = (q : ℤ) + (tau : ℤ) + (X.card : ℤ) by exact_mod_cast hFpos_val,
      show (Low.card : ℤ) = (q : ℤ) + (X.card : ℤ) by exact_mod_cast hLow_card,
      show (NT.card : ℤ) = (q : ℤ) ^ 2 - (tau : ℤ) by exact_mod_cast hNT_card,
      show ((NT ∩ Low).card : ℤ) = (kT : ℤ) + (eta : ℤ) by exact_mod_cast hNT_Low]
  -- Prove (8.2): kT * (q - 4 - tau - kT) ≤ X.card
  have h8_2 : (kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤ (X.card : ℤ) :=
    packing_h8_2 S i T hT_sub hT_zc hT_card hT_le2 htau_le hkT_sum hdisj_NT hNT_card hNT_T
  have hX_le : X.card ≤ q + B.C := by
    have hF_le := B.hFpos_le i
    change Fpos G q ≤ 2 * q + B.C at hF_le
    omega
  have htau_cast : (tau : ℤ) = ∑ t ∈ T, (deficiency G q t - 1) := by
    unfold tau
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_low := hT_sub ht
    dsimp only [Low] at ht_low
    rw [lowSet, Finset.mem_filter] at ht_low
    dsimp only [G, q] at ht_low ⊢
    omega
  have hkT_lt : 10 * kT < q := by
    by_contra hle
    push Not at hle
    have h1 : (q : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤ 10 * ((q : ℤ) + (B.C : ℤ)) := by
      have hX_z : (X.card : ℤ) ≤ (q : ℤ) + (B.C : ℤ) := by exact_mod_cast hX_le
      by_cases hnonneg : 0 ≤ (q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)
      · calc (q : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ))
            ≤ (10 * (kT : ℤ)) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hnonneg
          _ = 10 * ((kT : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ))) := by ring
          _ ≤ 10 * (X.card : ℤ) := by linarith
          _ ≤ 10 * ((q : ℤ) + (B.C : ℤ)) := by linarith
      · have : (q : ℤ) * ((q : ℤ) - 4 - (tau : ℤ) - (kT : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) (le_of_not_ge hnonneg)
        linarith [show (0 : ℤ) ≤ 10 * ((q : ℤ) + (B.C : ℤ)) by positivity]
    have hq_diff : (q : ℤ) - (tau : ℤ) - (kT : ℤ) ≤ 24 := by
      nlinarith [show (10 : ℤ) * (B.C : ℤ) + 50 < (q : ℤ) by omega]
    have hH_ge_1 : (Holes.card : ℤ) ≥ 2 * (S.a i : ℤ) + (eta : ℤ) - (B.C : ℤ) - 24 := by
      have hhc_le : ((highSet G q).card : ℤ) ≤ (B.C : ℤ) := by exact_mod_cast B.hhigh_card i
      linarith
    have ha_ge : K_h ≤ 2 * S.a i := by
      have hk_ge : M_k1 ≤ S.k i := by
        have := S.k_ge i; omega
      exact K_h_le_two_a S i K_h (by dsimp only [M_k1] at hk_ge; omega)
    have hH_ge : H_0 ≤ Holes.card := by omega
    have heta_le : eta ≤ 2 * Holes.card := by omega
    exact hhc i (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi)) T hT_nl hT_zc
      (le_of_eq hT_card) (by omega) hT_out hH_ge heta_le
  have hq_gt_100 : 100 < q :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right 100 _) (le_max_left _ _)) hq_gt
  have hq_gt_10 : 10 * B.C + 50 < q :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq_gt
  have htau_lt : 5 * tau < q := by
    by_contra hle
    push Not at hle
    have htau_pos : 0 < tau := by omega
    have hTd_ne : T_deep.Nonempty := Finset.card_pos.mp (by rw [← htau_eq]; exact htau_pos)
    have hsum_cf : ∑ t ∈ T_deep, cfPos G q t ≤ 2 * q + B.C := by
      have h1 : ∀ t ∈ T_deep, cfPos G q t =
          ∑ w ∈ G.neighborFinset t, (deficiency G q w).toNat := fun t _ => rfl
      rw [Finset.sum_congr rfl h1]
      have hdisj_Td : (T_deep : Set V).PairwiseDisjoint (fun t => G.neighborFinset t) := by
        intro t1 ht1 t2 ht2 hne
        exact hdisj_NT t1 (Finset.filter_subset _ _ ht1) t2 (Finset.filter_subset _ _ ht2) hne
      rw [← Finset.sum_biUnion hdisj_Td]
      calc ∑ w ∈ T_deep.biUnion (fun t => G.neighborFinset t), (deficiency G q w).toNat
          ≤ ∑ w : V, (deficiency G q w).toNat :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = Fpos G q := rfl
        _ ≤ 2 * q + B.C := B.hFpos_le i
    have hex_t : ∃ t ∈ T_deep, tau * cfPos G q t ≤ 2 * q + B.C := by
      by_contra hno
      push Not at hno
      have h1 : ∑ _t ∈ T_deep, (2 * q + B.C) < ∑ t ∈ T_deep, tau * cfPos G q t :=
        Finset.sum_lt_sum_of_nonempty hTd_ne fun t ht => hno t ht
      rw [Finset.sum_const, nsmul_eq_mul, ← htau_eq, ← Finset.mul_sum] at h1
      have h2 := Nat.mul_le_mul_left tau hsum_cf
      exact lt_irrefl _ (lt_of_lt_of_le h1 h2)
    obtain ⟨t, ht_Td, ht_cf⟩ := hex_t
    have htT : t ∈ T := (Finset.mem_filter.mp ht_Td).1
    have hft : deficiency G q t = 2 := (Finset.mem_filter.mp ht_Td).2
    have h8_4 := phi_replace_T_deep (S.ext i) T hT_zc hT_card htT hft
    have hcf_le : cf G q t ≤ (cfPos G q t : ℤ) := pk_cf_le_cfPos G q t
    have htau_ineq : (tau : ℤ) ≤ 1 + (cfPos G q t : ℤ) + (eT : ℤ) := by
      have h0 : 0 ≤ ((G.neighborFinset t ∩ T).card : ℤ) := Int.natCast_nonneg _
      have h1 : 0 ≤ (triCount G t : ℤ) := Int.natCast_nonneg _
      linarith only [h8_4, htau_cast, hcf_le, h0, h1]
    exact tau_lt_contradiction tau q B.C kT eT (cfPos G q t)
      hle hq_gt_100 hq_gt_10 hkT_lt rfl ht_cf htau_ineq
  have hkT_zero : kT = 0 := by
    by_contra hne
    have hkT_ge2 : 2 ≤ kT := by unfold kT at hne ⊢; omega
    exact kT_zero_contradiction tau q B.C kT X.card hkT_ge2 htau_lt hkT_lt hq_gt_10 h8_2 hX_le
  have hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v := by
    intro u hu v hv huv
    have heT0 : eT = 0 := by omega
    have hin : s(u, v) ∈ G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ T := by
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨huv, fun w hw => ?_⟩
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    have hpos : 0 < eT := Finset.card_pos.mpr ⟨s(u, v), hin⟩
    omega
  have hX_sub_L : X ⊆ L := by
    have heT0 : eT = 0 := by
      have : 2 * eT = kT := rfl
      rw [hkT_zero] at this
      exact (Nat.mul_eq_zero.mp this).resolve_left (by norm_num)
    have hq_100 : 100 + 8 * B.C * B.K0 < q :=
      lt_of_le_of_lt (le_max_left _ _) hq_gt
    have hq_big : (3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ < (q : ℚ) := by
      have h1 : Nat.ceil ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ) + 2 ≤ M_q :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hceil_lt_q : Nat.ceil ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ) < q :=
        lt_of_le_of_lt (le_trans (Nat.le_add_right _ 2) h1) hq_gt
      have h2 : ((Nat.ceil ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ) : ℕ) : ℚ) < (q : ℚ) :=
        Nat.cast_lt.mpr hceil_lt_q
      have h3 := Nat.le_ceil ((3 * (B.C : ℚ) + (K_out : ℚ) + 1) / B.θ)
      exact lt_of_le_of_lt h3 h2
    exact packing_hX_sub_L S B i K_out T hT_card hT_zc hT_out hX_unit heT0 htau_cast hq_100 hq_big
  have hX_indep : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y := fun x hx y hy hxy =>
    B.hlight_indep i (hX_sub_L hx) (hX_sub_L hy) (G.ne_of_adj hxy) hxy
  have hno_deep_adj_X : ∀ t ∈ T_deep, ∀ x ∈ X, ¬ G.Adj t x :=
    packing_hno_deep_adj_X S B i T hT_sub hT_card hX_sub_L hX_unit hq_gt_10
  obtain ⟨hhigh_empty, hLow_unit, hX_tri⟩ := packing_tau_high_tri S B i T hT_sub hT_zc
    hT_card hT_indep hT_le2 hX_unit hX_indep hno_deep_adj_X htau_eq htau_cast hkT_zero
    hFpos_val hq_gt_10
  exact ⟨T, hT_sub, hT_card, hT_zc, hT_indep, hhigh_empty, hLow_unit, hX_indep, hX_tri⟩

/-- Proposition 8.1 (matrix completion): for all sufficiently large `i`, the extremizer graph
admits a symmetric binary matrix `C` of order `q² + q + 3` with row sum `q + 1`, off-diagonal
entries of `C²` at most `1`, and `tr C = q + 3 - 2a`. -/
theorem exists_matrix_completion (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ I0 : ℕ, ∀ i, I0 ≤ i → Nonempty (MatrixCompletionData (S.q i) (S.a i)) := by
  obtain ⟨I0, hfull⟩ := full_packing_structure S B
  refine ⟨I0, fun i hi => ?_⟩
  obtain ⟨T, hT_sub, hT_card, hT_zc, hT_indep, hhigh_empty, hLow_unit, hX_indep, hX_tri⟩ :=
    hfull i hi
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let X := Low \ T
  let N := q ^ 2 + q + 2
  have hN_eq : q ^ 2 + q + 3 = N + 1 := rfl
  let C : Matrix (Fin (q ^ 2 + q + 3)) (Fin (q ^ 2 + q + 3)) ℚ := Matrix.of fun u v =>
    if hu : u.val < N then
      if hv : v.val < N then
        let u' : Fin N := ⟨u.val, hu⟩
        let v' : Fin N := ⟨v.val, hv⟩
        if G.Adj u' v' ∨ (u' = v' ∧ u' ∈ X) then 1 else 0
      else if ⟨u.val, hu⟩ ∈ T then 1 else 0
    else
      if hv : v.val < N then
        if ⟨v.val, hv⟩ ∈ T then 1 else 0
      else 1
  have hsymm : Cᵀ = C := by
    ext u v
    simp only [Matrix.transpose_apply, C, Matrix.of_apply]
    by_cases hu : u.val < N <;> by_cases hv : v.val < N
    · simp only [hu, hv, ↓reduceDIte]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2
        rcases h1 with hadj | ⟨heq, hx⟩
        · exact Or.inl hadj.symm
        · exact Or.inr ⟨heq.symm, heq ▸ hx⟩
      · exfalso; apply h1
        rcases h2 with hadj | ⟨heq, hx⟩
        · exact Or.inl hadj.symm
        · exact Or.inr ⟨heq.symm, heq ▸ hx⟩
      · rfl
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  have hbinary : ∀ u v, C u v = 0 ∨ C u v = 1 := fun u v => by
    simp only [C, Matrix.of_apply]
    split_ifs <;> simp
  have hrow_sum : ∀ u, ∑ v, C u v = (q : ℚ) + 1 := fun u => by
    rw [Fin.sum_univ_castSucc]
    by_cases hu : u.val < N
    · let u' : Fin N := ⟨u.val, hu⟩
      have hu_eq : u = u'.castSucc := Fin.ext rfl
      have hmain : ∑ v : Fin N, C u v.castSucc =
          (G.degree u' : ℚ) + (if u' ∈ X then 1 else 0) := by
        have hterm : ∀ v : Fin N, C u v.castSucc =
            (if G.Adj u' v then (1 : ℚ) else 0) +
            (if v = u' ∧ u' ∈ X then (1 : ℚ) else 0) := fun v => by
          have hv_lt : v.castSucc.val < N := v.isLt
          have hv' : (⟨v.castSucc.val, hv_lt⟩ : Fin N) = v := Fin.ext rfl
          simp only [C, Matrix.of_apply, hu, hv_lt, ↓reduceDIte, hv']
          change (if G.Adj u' v ∨ u' = v ∧ u' ∈ X then (1 : ℚ) else 0) = _
          have hne : ∀ (a b : Fin N), G.Adj a b → ¬ (a = b ∧ a ∈ X) := fun a b hab ⟨heq, _⟩ =>
            G.loopless.irrefl a (heq ▸ hab)
          by_cases hadj : G.Adj u' v
          · have hnot : ¬ (v = u' ∧ u' ∈ X) := fun ⟨h, _⟩ => G.loopless.irrefl u' (h ▸ hadj)
            rw [ite_eq_left (Or.inl hadj), ite_eq_left hadj, ite_eq_right hnot, add_zero]
          · by_cases hx : u' = v ∧ u' ∈ X
            · have hx' : v = u' ∧ u' ∈ X := ⟨hx.1.symm, hx.2⟩
              rw [ite_eq_left (Or.inr hx), ite_eq_right hadj, ite_eq_left hx', zero_add]
            · have hx' : ¬ (v = u' ∧ u' ∈ X) := fun ⟨h1, h2⟩ => hx ⟨h1.symm, h2⟩
              rw [ite_eq_right (by tauto), ite_eq_right hadj, ite_eq_right hx', add_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hdeg : (∑ v : Fin N, if G.Adj u' v then (1 : ℚ) else 0) = (G.degree u' : ℚ) := by
          rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_inj]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
        have hdiag : (∑ v : Fin N, if v = u' ∧ u' ∈ X then (1 : ℚ) else 0) =
            (if u' ∈ X then 1 else 0) := by
          by_cases hx : u' ∈ X
          · simp [hx]
          · simp [hx]
        rw [hdeg, hdiag]
      have hlast : C u (Fin.last N) = if u' ∈ T then 1 else 0 := by
        have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
        simp [C, hu, u']
      rw [hmain, hlast]
      by_cases hu_low : u' ∈ Low
      · have hdu : G.degree u' = q := by
          have := hLow_unit u' hu_low; dsimp only [G, q] at this ⊢; unfold deficiency at this; omega
        rw [hdu]
        by_cases huT : u' ∈ T
        · have huX : u' ∉ X := fun h => (Finset.mem_sdiff.mp h).2 huT
          simp [huT, huX]
        · have huX : u' ∈ X := Finset.mem_sdiff.mpr ⟨hu_low, huT⟩
          simp [huT, huX]
      · have hu_reg : deficiency G q u' = 0 := by
          have hle0 : deficiency G q u' ≤ 0 := by
            by_contra hgt; exact hu_low (Finset.mem_filter.mpr ⟨Finset.mem_univ u', by omega⟩)
          have hge0 : 0 ≤ deficiency G q u' := by
            by_contra hlt
            have huh : u' ∈ highSet G q := Finset.mem_filter.mpr ⟨Finset.mem_univ u', by omega⟩
            rw [hhigh_empty] at huh; simp at huh
          omega
        have hdu : G.degree u' = q + 1 := by unfold deficiency at hu_reg; omega
        have huT : u' ∉ T := fun h => hu_low (hT_sub h)
        have huX : u' ∉ X := fun h => hu_low (Finset.mem_sdiff.mp h).1
        rw [hdu, ite_eq_right huX, ite_eq_right huT]
        push_cast; ring
    · have hu_eq : u = Fin.last N := Fin.ext (by
          have hu_lt := u.isLt; rw [Fin.val_last]; dsimp only [N] at hu hu_lt ⊢; omega)
      have hmain : ∑ v : Fin N, C u v.castSucc = (T.card : ℚ) := by
        have hterm : ∀ v : Fin N, C u v.castSucc = if v ∈ T then (1 : ℚ) else 0 := fun v => by
          have hv_lt : v.castSucc.val < N := v.isLt
          have hv' : (⟨v.castSucc.val, hv_lt⟩ : Fin N) = v := Fin.ext rfl
          simp [C, hu]
        simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
        congr 1; ext v; simp
      have hlast : C u (Fin.last N) = 1 := by
        have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
        simp [C, hu]
      rw [hmain, hlast, hT_card]
  have hoff_diag_sq : ∀ u v, u ≠ v → (C * C) u v ≤ 1 := fun u v huv => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hu : u.val < N <;> by_cases hv : v.val < N
    · let u' : Fin N := ⟨u.val, hu⟩
      let v' : Fin N := ⟨v.val, hv⟩
      have huv' : u' ≠ v' := fun h => huv (Fin.ext (congr_arg Fin.val h : u'.val = v'.val))
      have hmain : ∑ k : Fin N, C u k.castSucc * C k.castSucc v =
          (codeg G u' v' : ℚ) +
          (if u' ∈ X ∧ G.Adj u' v' then 1 else 0) +
          (if v' ∈ X ∧ G.Adj u' v' then 1 else 0) := by
        have hterm : ∀ k : Fin N, C u k.castSucc * C k.castSucc v =
            (if G.Adj u' k ∧ G.Adj k v' then (1 : ℚ) else 0) +
            (if k = u' ∧ u' ∈ X ∧ G.Adj u' v' then 1 else 0) +
            (if k = v' ∧ v' ∈ X ∧ G.Adj u' v' then 1 else 0) := fun k => by
          have hk_lt : k.castSucc.val < N := k.isLt
          have hk' : (⟨k.castSucc.val, hk_lt⟩ : Fin N) = k := Fin.ext rfl
          simp only [C, Matrix.of_apply, hu, hv, hk_lt, ↓reduceDIte, hk']
          change (if G.Adj u' k ∨ u' = k ∧ u' ∈ X then 1 else 0) *
              (if G.Adj k v' ∨ k = v' ∧ k ∈ X then 1 else 0) = _
          by_cases hku : k = u'
          · rw [hku]
            have hkv_ne : u' ≠ v' := huv'
            simp only [G.loopless.irrefl, false_or, true_and, hkv_ne, false_and, or_false]
            by_cases hx : u' ∈ X <;> by_cases hadj : G.Adj u' v' <;> simp [hx, hadj]
          · by_cases hkv : k = v'
            · rw [hkv]
              have hku_ne : u' ≠ v' := huv'
              simp only [G.loopless.irrefl, false_or, hku_ne, false_and, or_false, true_and,
                Ne.symm huv']
              by_cases hx : v' ∈ X <;> by_cases hadj : G.Adj u' v' <;>
                simp [hx, hadj]
            · have hku' : u' ≠ k := Ne.symm hku
              simp only [hku', false_and, or_false, hkv, hku]
              by_cases ha1 : G.Adj u' k <;> by_cases ha2 : G.Adj k v' <;> simp [ha1, ha2]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hcod : (∑ k : Fin N, if G.Adj u' k ∧ G.Adj k v' then (1 : ℚ) else 0) =
            (codeg G u' v' : ℚ) := by
          rw [Finset.sum_boole, Nat.cast_inj]
          unfold codeg; congr 1; ext k; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        have hx1 : (∑ k : Fin N, if k = u' ∧ u' ∈ X ∧ G.Adj u' v' then (1 : ℚ) else 0) =
            if u' ∈ X ∧ G.Adj u' v' then 1 else 0 := by
          by_cases h : u' ∈ X ∧ G.Adj u' v' <;> simp [h]
        have hx2 : (∑ k : Fin N, if k = v' ∧ v' ∈ X ∧ G.Adj u' v' then (1 : ℚ) else 0) =
            if v' ∈ X ∧ G.Adj u' v' then 1 else 0 := by
          by_cases h : v' ∈ X ∧ G.Adj u' v' <;> simp [h]
        rw [hcod, hx1, hx2]
      have hlast : C u (Fin.last N) * C (Fin.last N) v =
          if u' ∈ T ∧ v' ∈ T then 1 else 0 := by
        have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
        simp only [C, Matrix.of_apply, hu, hv, hnot, ↓reduceDIte]
        change (if u' ∈ T then (1 : ℚ) else 0) * (if v' ∈ T then 1 else 0) = _
        by_cases huT : u' ∈ T <;> by_cases hvT : v' ∈ T <;> simp [huT, hvT]
      rw [hmain, hlast]
      by_cases hT2 : u' ∈ T ∧ v' ∈ T
      · have hcod0 : codeg G u' v' = 0 := hT_zc u' hT2.1 v' hT2.2 huv'
        have hnadj : ¬ G.Adj u' v' := hT_indep u' hT2.1 v' hT2.2
        simp [hT2, hcod0, hnadj]
      · rw [ite_eq_right hT2, add_zero]
        by_cases hadj : G.Adj u' v'
        · by_cases huX : u' ∈ X
          · have hvX : v' ∉ X := fun hvX => hX_indep u' huX v' hvX hadj
            have hcod0 : codeg G u' v' = 0 := by
              by_contra hne0
              have hpos : 0 < codeg G u' v' := Nat.pos_of_ne_zero hne0
              obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                SimpleGraph.mem_neighborFinset] at hw
              have hin : s(v', w) ∈ G.edgeFinset.filter fun e => ∀ z ∈ e, G.Adj u' z := by
                rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
                refine ⟨hw.2, fun z hz => ?_⟩
                rw [Sym2.mem_iff] at hz
                rcases hz with rfl | rfl
                · exact hadj
                · exact hw.1
              have htri_pos : 0 < triCount G u' := by
                unfold triCount; convert Finset.card_pos.mpr ⟨s(v', w), hin⟩
              have htri0 : triCount G u' = 0 := hX_tri u' huX
              omega
            simp [hadj, huX, hvX, hcod0]
          · by_cases hvX : v' ∈ X
            · have hcod0 : codeg G u' v' = 0 := by
                by_contra hne0
                have hpos : 0 < codeg G u' v' := Nat.pos_of_ne_zero hne0
                obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                  SimpleGraph.mem_neighborFinset] at hw
                have hin : s(u', w) ∈ G.edgeFinset.filter fun e => ∀ z ∈ e, G.Adj v' z := by
                  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
                  refine ⟨hw.1, fun z hz => ?_⟩
                  rw [Sym2.mem_iff] at hz
                  rcases hz with rfl | rfl
                  · exact hadj.symm
                  · exact hw.2
                have htri_pos : 0 < triCount G v' := by
                  unfold triCount; convert Finset.card_pos.mpr ⟨s(u', w), hin⟩
                have htri0 : triCount G v' = 0 := hX_tri v' hvX
                omega
              simp [hadj, huX, hvX, hcod0]
            · simp only [hadj, huX, hvX, false_and, ite_false, add_zero]
              exact_mod_cast (S.ext i).c4free u' v' huv'
        · simp only [hadj, and_false, ite_false, add_zero]
          exact_mod_cast (S.ext i).c4free u' v' huv'
    · let u' : Fin N := ⟨u.val, hu⟩
      have hmain : ∑ k : Fin N, C u k.castSucc * C k.castSucc v =
          ((G.neighborFinset u' ∩ T).card : ℚ) := by
        have hterm : ∀ k : Fin N, C u k.castSucc * C k.castSucc v =
            if k ∈ G.neighborFinset u' ∩ T then (1 : ℚ) else 0 := fun k => by
          have hk_lt : k.castSucc.val < N := k.isLt
          have hk' : (⟨k.castSucc.val, hk_lt⟩ : Fin N) = k := Fin.ext rfl
          simp only [C, Matrix.of_apply, hu, hv, hk_lt, ↓reduceDIte, hk']
          change (if G.Adj u' k ∨ u' = k ∧ u' ∈ X then (1 : ℚ) else 0) *
              (if k ∈ T then 1 else 0) = _
          by_cases hkT : k ∈ T
          · have hkX : ¬ (u' = k ∧ u' ∈ X) := fun ⟨h, hx⟩ =>
              (Finset.mem_sdiff.mp hx).2 (h ▸ hkT)
            by_cases hadj : G.Adj u' k
            · simp [hkT, hadj, SimpleGraph.mem_neighborFinset]
            · simp [hkT, hadj, hkX, SimpleGraph.mem_neighborFinset]
          · simp [hkT]
        simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
        congr 1; ext k; simp
      have hlast : C u (Fin.last N) * C (Fin.last N) v = if u' ∈ T then 1 else 0 := by
        have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
        simp only [C, Matrix.of_apply, hu, hv, hnot, ↓reduceDIte]
        change (if u' ∈ T then (1 : ℚ) else 0) * 1 = _
        by_cases huT : u' ∈ T <;> simp [huT]
      rw [hmain, hlast]
      by_cases huT : u' ∈ T
      · have hempty : G.neighborFinset u' ∩ T = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hk
          exact hT_indep u' huT k hk.2 hk.1
        simp [huT, hempty]
      · simp only [huT, ite_false, add_zero]
        exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc u'
    · let v' : Fin N := ⟨v.val, hv⟩
      have hmain : ∑ k : Fin N, C u k.castSucc * C k.castSucc v =
          ((G.neighborFinset v' ∩ T).card : ℚ) := by
        have hterm : ∀ k : Fin N, C u k.castSucc * C k.castSucc v =
            if k ∈ G.neighborFinset v' ∩ T then (1 : ℚ) else 0 := fun k => by
          have hk_lt : k.castSucc.val < N := k.isLt
          have hk' : (⟨k.castSucc.val, hk_lt⟩ : Fin N) = k := Fin.ext rfl
          simp only [C, Matrix.of_apply, hu, hv, hk_lt, ↓reduceDIte, hk']
          change (if k ∈ T then (1 : ℚ) else 0) *
              (if G.Adj k v' ∨ k = v' ∧ k ∈ X then 1 else 0) = _
          by_cases hkT : k ∈ T
          · have hkX : ¬ (k = v' ∧ k ∈ X) := fun ⟨_, hx⟩ => (Finset.mem_sdiff.mp hx).2 hkT
            by_cases hadj : G.Adj k v'
            · simp [hkT, hadj, SimpleGraph.mem_neighborFinset, hadj.symm]
            · have hadj' : ¬ G.Adj v' k := fun h => hadj h.symm
              simp [hkT, hadj, hkX, SimpleGraph.mem_neighborFinset, hadj']
          · simp [hkT]
        simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
        congr 1; ext k; simp
      have hlast : C u (Fin.last N) * C (Fin.last N) v = if v' ∈ T then 1 else 0 := by
        have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
        simp only [C, Matrix.of_apply, hu, hv, hnot, ↓reduceDIte]
        change 1 * (if v' ∈ T then (1 : ℚ) else 0) = _
        by_cases hvT : v' ∈ T <;> simp [hvT]
      rw [hmain, hlast]
      by_cases hvT : v' ∈ T
      · have hempty : G.neighborFinset v' ∩ T = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hk
          exact hT_indep v' hvT k hk.2 hk.1
        simp [hvT, hempty]
      · simp only [hvT, ite_false, add_zero]
        exact_mod_cast zero_codeg_set_inter_nbr_le_one G hT_zc v'
    · exfalso; exact huv (Fin.ext (by
        have := u.isLt; have := v.isLt; dsimp only [N] at hu hv this ⊢; omega))
  have htrace_eq : Matrix.trace C = (q : ℚ) + 3 - 2 * (S.a i : ℚ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fin.sum_univ_castSucc]
    have hmain : ∑ u : Fin N, C u.castSucc u.castSucc = (X.card : ℚ) := by
      have hterm : ∀ u : Fin N, C u.castSucc u.castSucc = if u ∈ X then (1 : ℚ) else 0 :=
        fun u => by
        have hu_lt : u.castSucc.val < N := u.isLt
        have hu' : (⟨u.castSucc.val, hu_lt⟩ : Fin N) = u := Fin.ext rfl
        simp only [C, Matrix.of_apply, hu_lt, ↓reduceDIte, hu', G.loopless.irrefl, false_or,
          true_and]
      simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
      congr 1; ext u; simp
    have hlast : C (Fin.last N) (Fin.last N) = 1 := by
      have hnot : ¬ (Fin.last N).val < N := Nat.lt_irrefl N
      simp [C]
    have hFpos_eq := Fpos_eq_assumed S B i
    have hFpos_low : Fpos G q = Low.card := by
      unfold Fpos
      rw [← Finset.sum_subset (Finset.subset_univ Low)]
      · have h1 : ∀ v ∈ Low, (deficiency G q v).toNat = 1 := fun v hv => by
          rw [hLow_unit v hv]; rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      · intro v _ hv
        dsimp only [Low] at hv; unfold lowSet at hv; rw [Finset.mem_filter] at hv
        have : deficiency G q v ≤ 0 := by by_contra hgt; exact hv ⟨Finset.mem_univ v, by omega⟩
        omega
    have hX_card : X.card = Low.card - q := by
      have hsub := Finset.card_sdiff_add_card_inter Low T
      rw [Finset.inter_eq_right.mpr hT_sub] at hsub
      have hTc : T.card = q := hT_card
      change (Low \ T).card = Low.card - q
      omega
    rw [hhigh_empty, Finset.card_empty, Nat.cast_zero, add_zero] at hFpos_eq
    have hq_le : q ≤ Low.card := by simpa [hT_card] using Finset.card_le_card hT_sub
    have hFpos_low_z : (Fpos (S.G i) (S.q i) : ℤ) = (Low.card : ℤ) := by
      exact_mod_cast hFpos_low
    have hX_z : (X.card : ℤ) = (q : ℤ) + 2 - 2 * (S.a i : ℤ) := by omega
    have hX_q : (X.card : ℚ) = (q : ℚ) + 2 - 2 * (S.a i : ℚ) := by exact_mod_cast hX_z
    rw [hmain, hlast, hX_q]
    ring
  exact ⟨⟨C, hsymm, hbinary, hrow_sum, hoff_diag_sq, htrace_eq⟩⟩

end Proposition8_1

end Erdos60Ws45
