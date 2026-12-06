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

/-- Matrix completion of an extremizer `G` at order `q` and excess `a`. -/
structure MatrixCompletionData (q a : ℕ) where
  C : Matrix (Fin (q ^ 2 + q + 3)) (Fin (q ^ 2 + q + 3)) ℚ
  symm : Cᵀ = C
  binary : ∀ i j, C i j = 0 ∨ C i j = 1
  row_sum : ∀ i, ∑ j, C i j = (q : ℚ) + 1
  off_diag_sq : ∀ i j, i ≠ j → (C * C) i j ≤ 1
  trace_eq : Matrix.trace C = (q : ℚ) + 3 - 2 * (a : ℚ)

section BasicPackingHelpers

lemma sum_sdiff_add_sum_inter {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s t : Finset α) (f : α → M) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  have h := Finset.sum_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s) (f := f)
  have heq : s \ (s ∩ t) = s \ t := by ext x; simp [Finset.mem_sdiff]
  rwa [heq] at h

lemma adj_of_mem_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (h : w ∈ G.neighborFinset v) :
    G.Adj v w := by
  rwa [SimpleGraph.mem_neighborFinset] at h

lemma mem_nbr_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (h : G.Adj v w) :
    w ∈ G.neighborFinset v := by
  rwa [SimpleGraph.mem_neighborFinset]

lemma pk_deficiency_ge_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) {v : V}
    (hdeg : G.degree v ≤ q + 2) : (-1 : ℤ) ≤ deficiency G q v := by
  unfold deficiency
  omega

lemma highSet_deficiency_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hmax : ∀ v : V, G.degree v ≤ q + 2) {v : V} (hv : v ∈ highSet G q) :
    deficiency G q v = -1 := by
  rw [highSet, Finset.mem_filter] at hv
  have hge := pk_deficiency_ge_neg_one G q (hmax v)
  omega

lemma sum_deficiency_eq {k : ℕ} (E : ExtremizerAt k) :
    ∑ v : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2), deficiency E.G (4 ^ k) v =
      2 * (4 ^ k : ℤ) + 2 - 2 * (E.a : ℤ) := by
  have hhand : ∑ v : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2), E.G.degree v =
      2 * E.G.edgeFinset.card := E.G.sum_degrees_eq_twice_card_edges
  have heq := E.eq_Eq_add_a
  have hpow : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have heven : Even (4 ^ k) := by
    rw [hpow]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by have := E.hk; omega))
  have h2eq : 2 * EqNum (4 ^ k) = 4 ^ k * (4 ^ k + 1) ^ 2 := two_mul_EqNum heven
  have hsum_deg : (∑ v : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2), (E.G.degree v : ℤ)) =
      (4 ^ k : ℤ) * ((4 ^ k : ℤ) + 1) ^ 2 + 2 * (E.a : ℤ) := by
    rw [← Nat.cast_sum, hhand, heq, mul_add, h2eq]
    push_cast
    ring
  simp only [deficiency, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsum_deg]
  push_cast
  ring

lemma Fpos_eq_sum_deficiency_add_high {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hmax : ∀ v : V, G.degree v ≤ q + 2) :
    (Fpos G q : ℤ) = (∑ v : V, deficiency G q v) + (highSet G q).card := by
  unfold Fpos
  rw [Nat.cast_sum]
  have hterm : ∀ v : V, ((deficiency G q v).toNat : ℤ) =
      deficiency G q v + if v ∈ highSet G q then 1 else 0 := fun v => by
    by_cases hv : v ∈ highSet G q
    · have hf := highSet_deficiency_eq G q hmax hv
      rw [hf, ite_eq_left hv]
      simp
    · rw [ite_eq_right hv]
      rw [highSet, Finset.mem_filter] at hv
      have hge : 0 ≤ deficiency G q v := by
        by_contra hlt
        exact hv ⟨Finset.mem_univ v, by omega⟩
      simp [Int.toNat_of_nonneg hge]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole]
  simp

lemma Fpos_eq_assumed (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ) :
    (Fpos (S.G i) (S.q i) : ℤ) =
      2 * (S.q i : ℤ) + 2 - 2 * (S.a i : ℤ) + (highSet (S.G i) (S.q i)).card := by
  rw [Fpos_eq_sum_deficiency_add_high (S.G i) (S.q i) (B.hmax_deg i)]
  exact congrArg (· + ((highSet (S.G i) (S.q i)).card : ℤ)) (sum_deficiency_eq (S.ext i))

lemma pk_lowSet_card_le_Fpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (lowSet G q).card ≤ Fpos G q := by
  unfold Fpos
  calc (lowSet G q).card
      = ∑ _v ∈ lowSet G q, 1 := by simp
    _ ≤ ∑ v ∈ lowSet G q, (deficiency G q v).toNat := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [lowSet, Finset.mem_filter] at hv
        omega
    _ ≤ ∑ v : V, (deficiency G q v).toNat :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma pk_cf_le_cfPos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) :
    cf G q v ≤ (cfPos G q v : ℤ) := by
  unfold cf cfPos
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  omega

lemma cf_ge_neg_high {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hmax : ∀ v : V, G.degree v ≤ q + 2) (v : V) :
    -((highSet G q).card : ℤ) ≤ cf G q v := by
  unfold cf
  have h1 : ∑ w ∈ G.neighborFinset v, deficiency G q w ≥
      ∑ w ∈ G.neighborFinset v, if w ∈ highSet G q then (-1 : ℤ) else 0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ highSet G q
    · rw [ite_eq_left hw, highSet_deficiency_eq G q hmax hw]
    · rw [ite_eq_right hw]
      rw [highSet, Finset.mem_filter] at hw
      by_contra hlt
      exact hw ⟨Finset.mem_univ w, by omega⟩
  have h2 : (∑ w ∈ G.neighborFinset v, if w ∈ highSet G q then (-1 : ℤ) else 0) =
      -((G.neighborFinset v ∩ highSet G q).card : ℤ) := by
    have hneg : ∀ w ∈ G.neighborFinset v,
        (if w ∈ highSet G q then (-1 : ℤ) else 0) = -(if w ∈ highSet G q then (1 : ℤ) else 0) :=
      fun w _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, Finset.sum_boole]
    simp [Finset.filter_mem_eq_inter]
  have h3 : (G.neighborFinset v ∩ highSet G q).card ≤ (highSet G q).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

lemma cf_le_light_add (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ) (v : _) :
    cf (S.G i) (S.q i) v ≤
      ((S.G i).neighborFinset v ∩ lightSet (S.G i) (S.q i) B.θ).card +
        (B.C : ℤ) * (B.K0 : ℤ) := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  let NL := lowSet G q \ L
  unfold cf
  have hle_low : ∑ w ∈ G.neighborFinset v, deficiency G q w ≤
      ∑ w ∈ G.neighborFinset v ∩ lowSet G q, deficiency G q w := by
    have hsplit := sum_sdiff_add_sum_inter (G.neighborFinset v) (lowSet G q)
      (fun w => deficiency G q w)
    have hsdiff : ∑ w ∈ G.neighborFinset v \ lowSet G q, deficiency G q w ≤ 0 := by
      refine Finset.sum_nonpos fun w hw => ?_
      rw [Finset.mem_sdiff, lowSet, Finset.mem_filter] at hw
      by_contra hgt
      exact hw.2 ⟨Finset.mem_univ w, by omega⟩
    linarith
  have hL_sub : L ⊆ lowSet G q := Finset.filter_subset _ _
  have hpart : G.neighborFinset v ∩ lowSet G q =
      (G.neighborFinset v ∩ L) ∪ (G.neighborFinset v ∩ NL) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, NL]
    constructor
    · rintro ⟨hw1, hw2⟩
      by_cases hwL : w ∈ L
      · exact Or.inl ⟨hw1, hwL⟩
      · exact Or.inr ⟨hw1, hw2, hwL⟩
    · rintro (⟨hw1, hwL⟩ | ⟨hw1, hw2, _⟩)
      · exact ⟨hw1, hL_sub hwL⟩
      · exact ⟨hw1, hw2⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ L) (G.neighborFinset v ∩ NL) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_inter, Finset.mem_sdiff, NL] at hw1 hw2
    exact hw2.2.2 hw1.2
  rw [hpart, Finset.sum_union hdisj] at hle_low
  have hsumL : ∑ w ∈ G.neighborFinset v ∩ L, deficiency G q w =
      ((G.neighborFinset v ∩ L).card : ℤ) := by
    have h1 : ∀ w ∈ G.neighborFinset v ∩ L, deficiency G q w = 1 := fun w hw => by
      have hwL : w ∈ lightSet G q B.θ := (Finset.mem_inter.mp hw).2
      rw [lightSet, Finset.mem_filter] at hwL
      exact hwL.2.2.1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumNL : ∑ w ∈ G.neighborFinset v ∩ NL, deficiency G q w ≤
      (B.C : ℤ) * (B.K0 : ℤ) := by
    calc ∑ w ∈ G.neighborFinset v ∩ NL, deficiency G q w
        ≤ ∑ _w ∈ G.neighborFinset v ∩ NL, (B.K0 : ℤ) :=
          Finset.sum_le_sum fun w _ => B.hK0 i w
      _ = ((G.neighborFinset v ∩ NL).card : ℤ) * (B.K0 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B.C : ℤ) * (B.K0 : ℤ) := by
          gcongr
          exact B.hnonlight_deg i v
  linarith

lemma Z0Mat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Z0Mat G)ᵀ = Z0Mat G := by
  ext u v
  simp only [Matrix.transpose_apply, Z0Mat, Matrix.of_apply, ne_comm, codeg_comm]

lemma Z0Mat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ Z0Mat G u v := by
  simp only [Z0Mat, Matrix.of_apply]
  split_ifs <;> norm_num

lemma ZMat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (ZMat G q)ᵀ = ZMat G q := by
  ext u v
  simp only [Matrix.transpose_apply, ZMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, eq_comm]
  have hB : (BMat G q * BMat G q) v u = (BMat G q * BMat G q) u v := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : BMat G q v w = BMat G q w v := by
      by_cases h : v = w <;> simp [BMat, adj_comm, h, Ne.symm]
    have h2 : BMat G q w u = BMat G q u w := by
      by_cases h : u = w <;> simp [BMat, adj_comm, h, Ne.symm]
    rw [h1, h2, mul_comm]
  rw [hB]

lemma ZMat_entry_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hmax : ∀ w : V, G.degree w ≤ q + 2) {u : V} (hu : u ∈ lowSet G q) (v : V) :
    ZMat G q u v ≤ 1 := by
  rw [lowSet, Finset.mem_filter] at hu
  have hfu : 1 ≤ deficiency G q u := by omega
  by_cases huv : u = v
  · subst huv
    rw [ZMat_diag]
    have hq : (deficiency G q u : ℚ) - (deficiency G q u : ℚ) ^ 2 ≤ 0 := by
      have h1 : (1 : ℚ) ≤ (deficiency G q u : ℚ) := by exact_mod_cast hfu
      nlinarith
    linarith
  · rw [ZMat_offDiag G q huv]
    have hfv : (-1 : ℤ) ≤ deficiency G q v := pk_deficiency_ge_neg_one G q (hmax v)
    have hsum : (0 : ℚ) ≤ (deficiency G q u : ℚ) + (deficiency G q v : ℚ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ deficiency G q u + deficiency G q v)
    have hcodeg : (0 : ℚ) ≤ (codeg G u v : ℚ) := Nat.cast_nonneg _
    split_ifs <;> linarith

lemma ZMat_posPartner_of_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    {u v : V} (hu : u ∈ lowSet G q) (hv : v ∈ lowSet G q) (hmem : v ∈ posPartners G q u) :
    u ≠ v ∧ ¬ G.Adj u v ∧ codeg G u v = 0 := by
  rw [lowSet, Finset.mem_filter] at hu hv
  rw [posPartners, Finset.mem_filter] at hmem
  have huv : u ≠ v := by
    rintro rfl
    rw [ZMat_diag] at hmem
    have h1 : (1 : ℚ) ≤ (deficiency G q u : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ deficiency G q u)
    nlinarith
  refine ⟨huv, ?_, ?_⟩
  · intro hadj
    rw [ZMat_offDiag G q huv, ite_eq_left hadj] at hmem
    have hsum : (2 : ℚ) ≤ (deficiency G q u : ℚ) + (deficiency G q v : ℚ) := by
      exact_mod_cast (by omega : (2 : ℤ) ≤ deficiency G q u + deficiency G q v)
    have hcodeg : (0 : ℚ) ≤ (codeg G u v : ℚ) := Nat.cast_nonneg _
    linarith
  · have hnad : ¬ G.Adj u v := by
      intro hadj
      rw [ZMat_offDiag G q huv, ite_eq_left hadj] at hmem
      have hsum : (2 : ℚ) ≤ (deficiency G q u : ℚ) + (deficiency G q v : ℚ) := by
        exact_mod_cast (by omega : (2 : ℤ) ≤ deficiency G q u + deficiency G q v)
      have hcodeg : (0 : ℚ) ≤ (codeg G u v : ℚ) := Nat.cast_nonneg _
      linarith
    rw [ZMat_offDiag G q huv, ite_eq_right hnad] at hmem
    have hlt : (codeg G u v : ℚ) < 1 := by linarith
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)

end BasicPackingHelpers

section CommonMNeighborBound

lemma adjMatrix_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G) (q : ℕ) :
    G.adjMatrix ℚ * G.adjMatrix ℚ =
      (q : ℚ) • (1 : Matrix V V ℚ) + Matrix.of (fun _ _ => (1 : ℚ)) -
        (Z0Mat G + Matrix.diagonal (fun u => (deficiency G q u : ℚ))) := by
  ext u v
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hmul : ∀ w : V,
      (if G.Adj u w then (1 : ℚ) else 0) * (if G.Adj w v then (1 : ℚ) else 0) =
        if G.Adj u w ∧ G.Adj w v then 1 else 0 := fun w => by
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj w v <;> simp [h1, h2]
  simp_rw [hmul, Finset.sum_boole]
  by_cases huv : u = v
  · subst huv
    have hdeg : (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj w u)).card = G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [adj_comm]
    rw [hdeg]
    simp only [Matrix.one_apply_eq, mul_one, Z0Mat, Matrix.of_apply, ne_eq, not_true_eq_false,
      false_and, ↓reduceIte, ↓reduceIte, deficiency]
    push_cast
    ring
  · have hcod : (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card = codeg G u v := by
      unfold codeg
      congr 1; ext w; simp [adj_comm]
    rw [hcod]
    simp only [Matrix.one_apply_ne huv, mul_zero, zero_add, Z0Mat, Matrix.of_apply, ne_eq, huv,
      not_false_eq_true, true_and]
    have hle : codeg G u v ≤ 1 := hfree u v huv
    interval_cases h : codeg G u v <;> norm_num

lemma eq_3_3_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G) (q : ℕ)
    (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ w : V, G.degree w ≤ q + 2)
    {v t : V} (hvt : v ≠ t) (hcod : 0 < codeg G v t) :
    (Z0Mat G * Z0Mat G) v t + (G.adjMatrix ℚ * Z0Mat G * G.adjMatrix ℚ) v t ≤
      2 + (deficiency G q v : ℚ) * (deficiency G q t : ℚ) +
        (cf G q v : ℚ) + (cf G q t : ℚ) := by
  let A := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let D : Matrix V V ℚ := Matrix.diagonal fun u => (deficiency G q u : ℚ)
  let Y : Matrix V V ℚ := Z0Mat G + D
  have hA2 : A * A = (q : ℚ) • 1 + J - Y := adjMatrix_sq_eq G hfree q
  have hsq_eq : (A * A) * (A * A) = A * (A * A) * A := by
    simp only [Matrix.mul_assoc]
  have hLHS : ((A * A) * (A * A)) v t =
      (q : ℚ) ^ 2 + 3 * (q : ℚ) -
        ((q : ℚ) + 1) * ((deficiency G q v : ℚ) + (deficiency G q t : ℚ)) -
        (cf G q v : ℚ) - (cf G q t : ℚ) + (Y * Y) v t := by
    rw [hA2]
    have hJ2 : (J * J) v t = (q : ℚ) ^ 2 + (q : ℚ) + 2 := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
        hcard, nsmul_eq_mul]
      push_cast; ring
    have hY_vt : Y v t = 0 := by
      have hne0 : codeg G v t ≠ 0 := by omega
      simp [Y, Z0Mat, D, hvt, hne0]
    have hJY : (J * Y) v t = 1 + ((q : ℚ) + 1) * (deficiency G q t : ℚ) + (cf G q t : ℚ) := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Y, Matrix.add_apply, D,
        Matrix.diagonal_apply]
      rw [Finset.sum_add_distrib]
      have hz0 : ∑ w : V, Z0Mat G w t = 1 + (q : ℚ) * (deficiency G q t : ℚ) + (cf G q t : ℚ) := by
        have hsym : ∀ w : V, Z0Mat G w t = Z0Mat G t w := fun w => by
          have := congrFun (congrFun (Z0Mat_symm G) t) w
          simpa using this
        simp_rw [hsym]
        exact Z0Mat_row_sum G hfree q hcard t
      rw [hz0]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hYJ : (Y * J) v t = 1 + ((q : ℚ) + 1) * (deficiency G q v : ℚ) + (cf G q v : ℚ) := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Y, Matrix.add_apply, D,
        Matrix.diagonal_apply]
      rw [Finset.sum_add_distrib, Z0Mat_row_sum G hfree q hcard v]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_ne hvt, smul_eq_mul, mul_zero, zero_add]
    rw [hJ2, hJY, hYJ, hY_vt]
    simp only [J, Matrix.of_apply]
    ring
  have hRHS : (A * (A * A) * A) v t =
      (q : ℚ) + ((q : ℚ) + 1 - (deficiency G q v : ℚ)) *
          ((q : ℚ) + 1 - (deficiency G q t : ℚ)) -
        (A * Z0Mat G * A) v t - (A * D * A) v t := by
    conv_lhs => rw [hA2]
    have hA2_vt : (A * A) v t = 1 := by
      have h1 : (A * A) v t = (codeg G v t : ℚ) := by
        simp only [A, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
        have hm : ∀ w, (if G.Adj v w then (1 : ℚ) else 0) *
            (if G.Adj w t then (1 : ℚ) else 0) = if G.Adj v w ∧ G.Adj w t then 1 else 0 :=
          fun w => by by_cases h1 : G.Adj v w <;> by_cases h2 : G.Adj w t <;> simp [h1, h2]
        simp_rw [hm, Finset.sum_boole]
        unfold codeg
        congr 2; ext w; simp [adj_comm]
      have hcod1 : codeg G v t = 1 := by
        have hle : codeg G v t ≤ 1 := hfree v t hvt
        omega
      rw [h1, hcod1, Nat.cast_one]
    have hAJA : (A * J * A) v t =
        ((q : ℚ) + 1 - (deficiency G q v : ℚ)) * ((q : ℚ) + 1 - (deficiency G q t : ℚ)) := by
      have hdeg : ∀ u : V, (G.degree u : ℚ) = (q : ℚ) + 1 - (deficiency G q u : ℚ) := fun u => by
        simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      have hAJ : ∀ u : V, (A * J) u t = (G.degree u : ℚ) := fun u => by
        simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, mul_one,
          Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext w; simp
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hsum : ∑ w : V, A v w * (J * A) w t =
          (∑ w : V, A v w) * (G.degree t : ℚ) := by
        have hJA : ∀ w : V, (J * A) w t = (G.degree t : ℚ) := fun w => by
          simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, one_mul,
            Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 2; ext u; simp [G.adj_comm]
        simp_rw [hJA, ← Finset.sum_mul]
      rw [hsum]
      have hAv : ∑ w : V, A v w = (G.degree v : ℚ) := by
        simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext w; simp
      rw [hAv, hdeg v, hdeg t]
    have hA_mul_A2 : A * ((q : ℚ) • 1 + J - Y) * A =
        (q : ℚ) • (A * A) + A * J * A - A * Z0Mat G * A - A * D * A := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
      abel
    rw [hA_mul_A2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA2_vt, mul_one,
      hAJA]
  have hY2 : (Y * Y) v t = (Z0Mat G * Z0Mat G) v t := by
    simp only [Y, Matrix.mul_apply, Matrix.add_apply, D, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw
      have hz0 : Z0Mat G v v = 0 := by simp [Z0Mat]
      have hz0' : Z0Mat G v t = 0 := by
        have hne0 : codeg G v t ≠ 0 := by omega
        simp [Z0Mat, hvt, hne0]
      simp [hz0, hz0', hvt]
    · by_cases hwt : w = t
      · subst hwt
        have hz0 : Z0Mat G w w = 0 := by simp [Z0Mat]
        have hz0' : Z0Mat G v w = 0 := by
          have hne0 : codeg G v w ≠ 0 := by omega
          simp [Z0Mat, hvt, hne0]
        simp [hz0, hz0', hvw]
      · simp [hvw, hwt]
  have hADA : (-1 : ℚ) ≤ (A * D * A) v t := by
    have hne : (G.neighborFinset v ∩ G.neighborFinset t).Nonempty :=
      Finset.card_pos.mp hcod
    obtain ⟨w0, hw0⟩ := hne
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw0
    have huniq : ∀ w : V, G.Adj v w → G.Adj w t → w = w0 := fun w hw1 hw2 => by
      have hcard1 : (G.neighborFinset v ∩ G.neighborFinset t).card = 1 := by
        have hle := hfree v t hvt
        unfold codeg at hcod
        omega
      have hw_mem : w ∈ G.neighborFinset v ∩ G.neighborFinset t := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨hw1, hw2.symm⟩
      have hw0_mem : w0 ∈ G.neighborFinset v ∩ G.neighborFinset t := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact hw0
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      rw [ha, Finset.mem_singleton] at hw_mem hw0_mem
      rw [hw_mem, hw0_mem]
    have hsum_eq : (A * D * A) v t = (deficiency G q w0 : ℚ) := by
      rw [Matrix.mul_assoc]
      simp only [A, D, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      have hterm : ∀ w : V,
          (if G.Adj v w then (1 : ℚ) else 0) *
            ∑ x : V, (if w = x then (deficiency G q w : ℚ) else 0) *
              (if G.Adj x t then 1 else 0) =
            if w = w0 then (deficiency G q w0 : ℚ) else 0 := fun w => by
        simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hww0 : w = w0
        · subst hww0; simp [hw0.1, hw0.2.symm]
        · rw [ite_eq_right hww0]
          by_cases hvw : G.Adj v w
          · by_cases hwt : G.Adj w t
            · exfalso; exact hww0 (huniq w hvw hwt)
            · simp [hwt]
          · simp [hvw]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eq]
    exact_mod_cast pk_deficiency_ge_neg_one G q (hmax w0)
  have heq := congrFun (congrFun hsq_eq v) t
  rw [hLHS, hRHS, hY2] at heq
  linarith

lemma triangular_light_neighbors_le (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v : Fin ((S.q i) ^ 2 + S.q i + 2)} (_hv : v ∈ lowSet (S.G i) (S.q i)) :
    (((S.G i).neighborFinset v ∩ lightSet (S.G i) (S.q i) B.θ).filter
      fun x => 0 < codeg (S.G i) v x).card ≤ 3 * B.C := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  let BadZ := (G.neighborFinset v ∩ (lowSet G q \ L)) ∪ highSet G q ∪ JStar G q B.θ
  have hBadZ_card : BadZ.card ≤ 3 * B.C := by
    calc BadZ.card
        ≤ (G.neighborFinset v ∩ (lowSet G q \ L)).card +
            (highSet G q).card + (JStar G q B.θ).card := by
          exact le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ B.C + B.C + B.C := by
          gcongr
          · exact B.hnonlight_deg i v
          · exact B.hhigh_card i
          · exact B.hJStar_card i
      _ = 3 * B.C := by ring
  let T := (G.neighborFinset v ∩ L).filter fun x => 0 < codeg G v x
  have hmap : ∀ x ∈ T, ∃ z ∈ BadZ, G.Adj v z ∧ G.Adj x z := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
    rcases hx with ⟨⟨hvx, hxL⟩, hcod⟩
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcod
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
    refine ⟨z, ?_, hz.1, hz.2⟩
    have hz_not_L : z ∉ L := fun hzL => B.hlight_indep i hxL hzL (G.ne_of_adj hz.2) hz.2
    simp only [BadZ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
    by_cases hz_low : z ∈ lowSet G q
    · exact Or.inl (Or.inl ⟨hz.1, hz_low, hz_not_L⟩)
    · by_cases hz_high : z ∈ highSet G q
      · exact Or.inl (Or.inr hz_high)
      · refine Or.inr ?_
        simp only [JStar, Finset.mem_filter]
        have hz_reg : z ∈ regSet G q := by
          rw [lowSet, Finset.mem_filter] at hz_low
          rw [highSet, Finset.mem_filter] at hz_high
          rw [regSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ z, ?_⟩
          have hle0 : deficiency G q z ≤ 0 := by
            by_contra hgt; exact hz_low ⟨Finset.mem_univ z, by omega⟩
          have hge0 : 0 ≤ deficiency G q z := by
            by_contra hlt; exact hz_high ⟨Finset.mem_univ z, by omega⟩
          omega
        exact ⟨hz_reg, x, hxL, hz.2.symm, v, hz.1.symm, hvx.symm⟩
  choose f hf_mem hf_vz hf_xz using fun x (hx : x ∈ T) => hmap x hx
  have hinj : ∀ x1 (hx1 : x1 ∈ T) x2 (hx2 : x2 ∈ T), f x1 hx1 = f x2 hx2 → x1 = x2 := by
    intro x1 hx1 x2 hx2 heq
    have h1 := Finset.mem_filter.mp hx1
    have h2 := Finset.mem_filter.mp hx2
    have hvx1 : G.Adj v x1 := (adj_of_mem_nbr (Finset.mem_inter.mp h1.1).1)
    have hvx2 : G.Adj v x2 := (adj_of_mem_nbr (Finset.mem_inter.mp h2.1).1)
    let z := f x1 hx1
    have hzv : v ≠ z := G.ne_of_adj (hf_vz x1 hx1)
    have hcod1 : (G.neighborFinset v ∩ G.neighborFinset z).card ≤ 1 :=
      (S.ext i).c4free v z hzv
    have hx1_mem : x1 ∈ G.neighborFinset v ∩ G.neighborFinset z := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨hvx1, (hf_xz x1 hx1).symm⟩
    have hx2_mem : x2 ∈ G.neighborFinset v ∩ G.neighborFinset z := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨hvx2, ?_⟩
      dsimp only [z]
      rw [heq]
      exact (hf_xz x2 hx2).symm
    have hcard1 : (G.neighborFinset v ∩ G.neighborFinset z).card = 1 :=
      le_antisymm hcod1 (Finset.card_pos.mpr ⟨x1, hx1_mem⟩)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    rw [ha, Finset.mem_singleton] at hx1_mem hx2_mem
    rw [hx1_mem, hx2_mem]
  have hle : T.card ≤ BadZ.card := by
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ T then f x hx else v) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx
      simp only [dite_eq_left hx, Finset.mem_coe]
      exact hf_mem x hx
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe] at hx1 hx2
      simp only [dite_eq_left hx1, dite_eq_left hx2] at heq
      exact hinj x1 hx1 x2 hx2 heq
  exact le_trans hle hBadZ_card

lemma A_Z0_A_lower_bound_half (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v t : Fin ((S.q i) ^ 2 + S.q i + 2)}
    (hv : v ∈ lowSet (S.G i) (S.q i)) (ht : t ∈ lowSet (S.G i) (S.q i))
    (hvt : v ≠ t) :
    ∃ P : Finset (Fin ((S.q i) ^ 2 + S.q i + 2) × Fin ((S.q i) ^ 2 + S.q i + 2)),
      ((S.G i).neighborFinset v ∩ lightSet (S.G i) (S.q i) B.θ).card ≤
        P.card + (7 * B.C + 2) ∧
      ∀ p ∈ P, (S.G i).Adj v p.1 ∧ (S.G i).Adj t p.2 ∧
        p.1 ∈ lightSet (S.G i) (S.q i) B.θ ∧ p.2 ∉ lightSet (S.G i) (S.q i) B.θ ∧
        p.1 ≠ p.2 ∧ codeg (S.G i) p.1 p.2 = 0 := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  let A_set := G.neighborFinset v ∩ L
  let E1 := ({t} : Finset _) ∪ (G.neighborFinset v ∩ G.neighborFinset t) ∪
    (posPartners G q t ∩ (regSet G q ∪ L)) ∪
    ((G.neighborFinset v ∩ L).filter fun x => 0 < codeg G v x)
  have hE1_card : E1.card ≤ 4 * B.C + 2 := by
    have hc1 : ({t} : Finset _).card = 1 := Finset.card_singleton t
    have hc2 : (G.neighborFinset v ∩ G.neighborFinset t).card ≤ 1 := (S.ext i).c4free v t hvt
    have hc3 : (posPartners G q t ∩ (regSet G q ∪ L)).card ≤ B.C := B.hprop i t ht
    have hc4 : ((G.neighborFinset v ∩ L).filter fun x => 0 < codeg G v x).card ≤ 3 * B.C :=
      triangular_light_neighbors_le S B i hv
    calc E1.card
        ≤ ({t} ∪ (G.neighborFinset v ∩ G.neighborFinset t) ∪
            (posPartners G q t ∩ (regSet G q ∪ L))).card +
            ((G.neighborFinset v ∩ L).filter fun x => 0 < codeg G v x).card :=
          Finset.card_union_le _ _
      _ ≤ ({t} ∪ (G.neighborFinset v ∩ G.neighborFinset t)).card +
            (posPartners G q t ∩ (regSet G q ∪ L)).card + 3 * B.C := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ ({t} : Finset _).card + (G.neighborFinset v ∩ G.neighborFinset t).card +
            B.C + 3 * B.C := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 1 + B.C + 3 * B.C := by rw [Finset.card_singleton]; gcongr
      _ = 4 * B.C + 2 := by ring
  let Rem := A_set \ E1
  have hRem_prop : ∀ x ∈ Rem, ∃ y, G.Adj x y ∧ G.Adj t y ∧ y ∉ L := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases hx with ⟨hxA, hxE1⟩
    have hx_nv : x ∈ G.neighborFinset v := (Finset.mem_inter.mp hxA).1
    have hxL : x ∈ L := (Finset.mem_inter.mp hxA).2
    have hxt : x ≠ t := by
      intro h; apply hxE1
      simp [E1, h]
    have hnad_xt : ¬ G.Adj x t := by
      intro hadj; apply hxE1
      simp only [E1, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact Or.inl (Or.inl (Or.inr ⟨adj_of_mem_nbr hx_nv, hadj.symm⟩))
    have hx_not_pt : x ∉ posPartners G q t := by
      intro hpt; apply hxE1
      simp only [E1, Finset.mem_union, Finset.mem_inter]
      exact Or.inl (Or.inr ⟨hpt, Or.inr hxL⟩)
    have hx_low : x ∈ lowSet G q := Finset.filter_subset _ _ hxL
    have hZ_le : ZMat G q t x ≤ 0 := by
      rw [posPartners, Finset.mem_filter] at hx_not_pt
      by_contra hgt
      exact hx_not_pt ⟨Finset.mem_univ x, by linarith⟩
    rw [ZMat_offDiag G q hxt.symm, ite_eq_right (fun h => hnad_xt h.symm)] at hZ_le
    have hcod_pos : 0 < codeg G x t := by
      have hcod_ge : (1 : ℚ) ≤ (codeg G t x : ℚ) := by linarith
      rw [codeg_comm] at hcod_ge
      exact_mod_cast hcod_ge
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcod_pos
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨y, hy.1, hy.2, ?_⟩
    intro hyL
    exact B.hlight_indep i hxL hyL (G.ne_of_adj hy.1) hy.1
  choose yf hyf_x hyf_t hyf_notL using fun x (hx : x ∈ Rem) => hRem_prop x hx
  let BadY := (G.neighborFinset t ∩ (lowSet G q \ L)) ∪ highSet G q ∪ JStar G q B.θ
  have hBadY_card : BadY.card ≤ 3 * B.C := by
    calc BadY.card
        ≤ (G.neighborFinset t ∩ (lowSet G q \ L)).card +
            (highSet G q).card + (JStar G q B.θ).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ B.C + B.C + B.C := by
          gcongr
          · exact B.hnonlight_deg i t
          · exact B.hhigh_card i
          · exact B.hJStar_card i
      _ = 3 * B.C := by ring
  let Rem2 := Rem.attach.filter fun x => 0 < codeg G x.1 (yf x.1 x.2)
  have hRem2_card : Rem2.card ≤ BadY.card := by
    have hinj : ∀ x1 ∈ Rem2, ∀ x2 ∈ Rem2,
        yf x1.1 x1.2 = yf x2.1 x2.2 → x1 = x2 := by
      intro x1 hx1 x2 hx2 heq
      have hx1_rem := x1.2
      have hx2_rem := x2.2
      have hx1_A := (Finset.mem_sdiff.mp hx1_rem).1
      have hx2_A := (Finset.mem_sdiff.mp hx2_rem).1
      have hvx1 : G.Adj v x1.1 := adj_of_mem_nbr (Finset.mem_inter.mp hx1_A).1
      have hvx2 : G.Adj v x2.1 := adj_of_mem_nbr (Finset.mem_inter.mp hx2_A).1
      let y := yf x1.1 x1.2
      have hyv : y ≠ v := by
        intro hyv_eq
        have hx1E := (Finset.mem_sdiff.mp hx1_rem).2
        apply hx1E
        simp only [E1, Finset.mem_union, Finset.mem_filter]
        refine Or.inr ⟨hx1_A, ?_⟩
        rw [Finset.mem_filter] at hx1
        have hcod1 : 0 < codeg G x1.1 y := hx1.2
        rw [hyv_eq, codeg_comm] at hcod1
        exact hcod1
      have hcod_vy : (G.neighborFinset v ∩ G.neighborFinset y).card ≤ 1 :=
        (S.ext i).c4free v y hyv.symm
      have hx1_mem : x1.1 ∈ G.neighborFinset v ∩ G.neighborFinset y := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨hvx1, (hyf_x x1.1 x1.2).symm⟩
      have hx2_mem : x2.1 ∈ G.neighborFinset v ∩ G.neighborFinset y := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        refine ⟨hvx2, ?_⟩
        dsimp only [y]
        rw [heq]
        exact (hyf_x x2.1 x2.2).symm
      have hcard1 : (G.neighborFinset v ∩ G.neighborFinset y).card = 1 :=
        le_antisymm hcod_vy (Finset.card_pos.mpr ⟨x1.1, hx1_mem⟩)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      rw [ha, Finset.mem_singleton] at hx1_mem hx2_mem
      exact Subtype.ext (hx1_mem.trans hx2_mem.symm)
    refine Finset.card_le_card_of_injOn (fun x => yf x.1 x.2) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      let y := yf x.1 x.2
      have hy_not_L : y ∉ L := hyf_notL x.1 x.2
      have hty : G.Adj t y := hyf_t x.1 x.2
      have hxy : G.Adj x.1 y := hyf_x x.1 x.2
      have hxL : x.1 ∈ L := (Finset.mem_inter.mp (Finset.mem_sdiff.mp x.2).1).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hx.2
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
      simp only [Finset.mem_coe, BadY, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      by_cases hy_low : y ∈ lowSet G q
      · exact Or.inl (Or.inl ⟨hty, hy_low, hy_not_L⟩)
      · by_cases hy_high : y ∈ highSet G q
        · exact Or.inl (Or.inr hy_high)
        · refine Or.inr ?_
          simp only [JStar, Finset.mem_filter]
          have hy_reg : y ∈ regSet G q := by
            rw [lowSet, Finset.mem_filter] at hy_low
            rw [highSet, Finset.mem_filter] at hy_high
            rw [regSet, Finset.mem_filter]
            refine ⟨Finset.mem_univ y, ?_⟩
            have hle0 : deficiency G q y ≤ 0 := by
              by_contra hgt; exact hy_low ⟨Finset.mem_univ y, by omega⟩
            have hge0 : 0 ≤ deficiency G q y := by
              by_contra hlt; exact hy_high ⟨Finset.mem_univ y, by omega⟩
            omega
          exact ⟨hy_reg, x.1, hxL, hxy.symm, z, hz.2, hz.1⟩
    · intro x1 hx1 x2 hx2 heq
      exact hinj x1 hx1 x2 hx2 heq
  let RemGood := Rem.attach \ Rem2
  refine ⟨RemGood.image (fun x => (x.1, yf x.1 x.2)), ?_, ?_⟩
  · have hinj_pair : Function.Injective (fun x : {x // x ∈ Rem} => (x.1, yf x.1 x.2)) := by
      intro x1 x2 heq
      exact Subtype.ext (congrArg Prod.fst heq)
    rw [Finset.card_image_of_injective _ hinj_pair]
    have hsub : Rem.attach.card ≤ RemGood.card + Rem2.card := by
      have h := Finset.card_sdiff_add_card_inter Rem.attach Rem2
      have hinter : Rem.attach ∩ Rem2 = Rem2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hinter] at h
      change RemGood.card + Rem2.card = Rem.attach.card at h
      omega
    rw [Finset.card_attach] at hsub
    have hrem : A_set.card ≤ Rem.card + E1.card := by
      have h := sum_sdiff_add_sum_inter A_set E1 (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      change Rem.card + (A_set ∩ E1).card = A_set.card at h
      have hinter : (A_set ∩ E1).card ≤ E1.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hA_eq : A_set.card = ((S.G i).neighborFinset v ∩ lightSet (S.G i) (S.q i) B.θ).card := rfl
    rw [← hA_eq]
    omega
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx
    have hxA := (Finset.mem_sdiff.mp x.2).1
    have hvx : G.Adj v x.1 := adj_of_mem_nbr (Finset.mem_inter.mp hxA).1
    have hxL : x.1 ∈ L := (Finset.mem_inter.mp hxA).2
    have hcod0 : codeg G x.1 (yf x.1 x.2) = 0 := by
      by_contra hne0
      exact hx.2 ⟨Finset.mem_attach _ _, Nat.pos_of_ne_zero hne0⟩
    exact ⟨hvx, hyf_t x.1 x.2, hxL, hyf_notL x.1 x.2, G.ne_of_adj (hyf_x x.1 x.2), hcod0⟩

lemma A_Z0_A_lower_bound (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v t : Fin ((S.q i) ^ 2 + S.q i + 2)}
    (hv : v ∈ lowSet (S.G i) (S.q i)) (ht : t ∈ lowSet (S.G i) (S.q i))
    (hvt : v ≠ t) :
    (((S.G i).neighborFinset v ∩ lightSet (S.G i) (S.q i) B.θ).card : ℚ) +
      (((S.G i).neighborFinset t ∩ lightSet (S.G i) (S.q i) B.θ).card : ℚ) ≤
      ((S.G i).adjMatrix ℚ * Z0Mat (S.G i) * (S.G i).adjMatrix ℚ) v t +
        (14 * (B.C : ℚ) + 4) := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  obtain ⟨P1, hP1_card, hP1_prop⟩ := A_Z0_A_lower_bound_half S B i hv ht hvt
  obtain ⟨P2', hP2_card, hP2_prop⟩ := A_Z0_A_lower_bound_half S B i ht hv hvt.symm
  let P2 := P2'.image Prod.swap
  have hP2_card_eq : P2.card = P2'.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    obtain ⟨q0, hq0, rfl⟩ := hp2
    exact (hP2_prop q0 hq0).2.2.2.1 (hP1_prop (q0.2, q0.1) hp1).2.2.1
  let V := Fin (q ^ 2 + q + 2)
  have hAZA_ge : ((P1 ∪ P2).card : ℚ) ≤ (G.adjMatrix ℚ * Z0Mat G * G.adjMatrix ℚ) v t := by
    have heq : (G.adjMatrix ℚ * Z0Mat G * G.adjMatrix ℚ) v t =
        ∑ p : V × V, if G.Adj v p.1 ∧ G.Adj t p.2 then Z0Mat G p.1 p.2 else 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      by_cases hvx : G.Adj v x <;> by_cases hty : G.Adj t y
      · simp [hvx, hty, hty.symm]
      · simp [hvx, hty, adj_comm]
      · simp [hvx, hty]
      · simp [hvx, hty]
    rw [heq]
    calc ((P1 ∪ P2).card : ℚ)
        = ∑ _p ∈ P1 ∪ P2, (1 : ℚ) := by simp
      _ ≤ ∑ p ∈ P1 ∪ P2, if G.Adj v p.1 ∧ G.Adj t p.2 then Z0Mat G p.1 p.2 else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_union] at hp
          rcases hp with hp1 | hp2
          · obtain ⟨hvx, hty, _, _, hne, hcod⟩ := hP1_prop p hp1
            rw [ite_eq_left ⟨hvx, hty⟩]
            simp only [Z0Mat, Matrix.of_apply, ne_eq, hne, not_false_eq_true, true_and]
            rw [ite_eq_left hcod]
          · rw [Finset.mem_image] at hp2
            obtain ⟨q0, hq0, rfl⟩ := hp2
            obtain ⟨htq1, hvq2, _, _, hne, hcod⟩ := hP2_prop q0 hq0
            rw [ite_eq_left ⟨hvq2, htq1⟩]
            have hcod' : codeg G q0.2 q0.1 = 0 := by rw [codeg_comm]; exact hcod
            simp only [Z0Mat, Matrix.of_apply, ne_eq, Prod.fst_swap, Prod.snd_swap,
              hne.symm, not_false_eq_true, true_and]
            rw [ite_eq_left hcod']
      _ ≤ ∑ p : V × V, if G.Adj v p.1 ∧ G.Adj t p.2 then Z0Mat G p.1 p.2 else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
          split_ifs
          · exact Z0Mat_nonneg G p.1 p.2
          · exact le_rfl
  rw [Finset.card_union_of_disjoint hdisj, hP2_card_eq] at hAZA_ge
  have hnat : (G.neighborFinset v ∩ L).card + (G.neighborFinset t ∩ L).card ≤
      P1.card + P2'.card + (14 * B.C + 4) := by
    dsimp only [G, q, L] at *
    omega
  have hq : ((G.neighborFinset v ∩ L).card : ℚ) + ((G.neighborFinset t ∩ L).card : ℚ) ≤
      ((P1.card + P2'.card : ℕ) : ℚ) + (14 * (B.C : ℚ) + 4) := by exact_mod_cast hnat
  linarith

lemma common_M_neighbors_le (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v t : Fin ((S.q i) ^ 2 + S.q i + 2)}
    (hv : v ∈ lowSet (S.G i) (S.q i)) (ht : t ∈ lowSet (S.G i) (S.q i))
    (hvt : v ≠ t) (hcod : 0 < codeg (S.G i) v t) :
    ((lowSet (S.G i) (S.q i)).filter fun w =>
      w ≠ v ∧ w ≠ t ∧ codeg (S.G i) v w = 0 ∧ codeg (S.G i) t w = 0).card ≤
      B.K0 ^ 2 + 2 * B.C * B.K0 + 14 * B.C + 6 := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  let W := (lowSet G q).filter fun w =>
    w ≠ v ∧ w ≠ t ∧ codeg G v w = 0 ∧ codeg G t w = 0
  have hW_le_Z02 : (W.card : ℚ) ≤ (Z0Mat G * Z0Mat G) v t := by
    rw [Matrix.mul_apply]
    calc (W.card : ℚ)
        = ∑ _w ∈ W, (1 : ℚ) := by simp
      _ ≤ ∑ w ∈ W, Z0Mat G v w * Z0Mat G w t := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [Finset.mem_filter] at hw
          rcases hw with ⟨_, hwv, hwt, hcvw, hctw⟩
          simp [Z0Mat, hwv.symm, hwt, hcvw, codeg_comm, hctw]
      _ ≤ ∑ w : _, Z0Mat G v w * Z0Mat G w t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => ?_
          exact mul_nonneg (Z0Mat_nonneg G v w) (Z0Mat_nonneg G w t)
  have h33 := eq_3_3_bound G (S.ext i).c4free q (Fintype.card_fin _) (B.hmax_deg i) hvt hcod
  have hAZA := A_Z0_A_lower_bound S B i hv ht hvt
  have hcfv : (cf G q v : ℚ) ≤ ((G.neighborFinset v ∩ L).card : ℚ) + (B.C : ℚ) * (B.K0 : ℚ) := by
    exact_mod_cast cf_le_light_add S B i v
  have hcft : (cf G q t : ℚ) ≤ ((G.neighborFinset t ∩ L).card : ℚ) + (B.C : ℚ) * (B.K0 : ℚ) := by
    exact_mod_cast cf_le_light_add S B i t
  have hfv : (deficiency G q v : ℚ) ≤ (B.K0 : ℚ) := by exact_mod_cast B.hK0 i v
  have hft : (deficiency G q t : ℚ) ≤ (B.K0 : ℚ) := by exact_mod_cast B.hK0 i t
  have hfv_pos : (0 : ℚ) ≤ (deficiency G q v : ℚ) := by
    rw [lowSet, Finset.mem_filter] at hv
    have h1 : 1 ≤ deficiency G q v := hv.2
    exact_mod_cast (by omega : (0 : ℤ) ≤ deficiency G q v)
  have hft_pos : (0 : ℚ) ≤ (deficiency G q t : ℚ) := by
    rw [lowSet, Finset.mem_filter] at ht
    have h1 : 1 ≤ deficiency G q t := ht.2
    exact_mod_cast (by omega : (0 : ℤ) ≤ deficiency G q t)
  have hprod : (deficiency G q v : ℚ) * (deficiency G q t : ℚ) ≤ (B.K0 : ℚ) ^ 2 := by
    nlinarith
  have hW_rat : (W.card : ℚ) ≤
      (B.K0 : ℚ) ^ 2 + 2 * (B.C : ℚ) * (B.K0 : ℚ) + 14 * (B.C : ℚ) + 6 := by
    change ((G.neighborFinset v ∩ L).card : ℚ) + ((G.neighborFinset t ∩ L).card : ℚ) ≤
      (G.adjMatrix ℚ * Z0Mat G * G.adjMatrix ℚ) v t + (14 * (B.C : ℚ) + 4) at hAZA
    linarith
  exact_mod_cast hW_rat

end CommonMNeighborBound

section Lemma7_1

lemma not_rat_sq_of_between {n m : ℕ} (h1 : m ^ 2 < n) (h2 : n < (m + 1) ^ 2) :
    ∀ r : ℚ, r * r ≠ (n : ℚ) := by
  intro r hr
  have hnum : (r.num.natAbs) ^ 2 = n * (r.den) ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) * ((r.num : ℚ) / (r.den : ℚ)) = (n : ℚ) := by
      have hr' := hr
      rwa [← Rat.num_div_den r] at hr'
    have hden_pos : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hZ : (r.num : ℤ) ^ 2 = (n : ℤ) * (r.den : ℤ) ^ 2 := by
      exact_mod_cast (by field_simp at hq; linarith : ((r.num : ℚ)) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2)
    have hN : (r.num.natAbs : ℤ) ^ 2 = (r.num : ℤ) ^ 2 := Int.natAbs_sq r.num
    exact_mod_cast (hN.trans hZ)
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hdvd : r.den ^ 2 ∣ (r.num.natAbs) ^ 2 := ⟨n, by linarith⟩
  have hcop2 : Nat.Coprime (r.num.natAbs ^ 2) (r.den ^ 2) := hcop.pow 2 2
  have hden_eq : r.den ^ 2 = 1 := by
    have hdvd1 : r.den ^ 2 ∣ 1 * r.num.natAbs ^ 2 := by simpa using hdvd
    exact Nat.eq_one_of_dvd_one (hcop2.symm.dvd_of_dvd_mul_right hdvd1)
  have hden1 : r.den = 1 := by nlinarith
  rw [hden1, one_pow, mul_one] at hnum
  have hlt1 : m < r.num.natAbs := by
    by_contra h
    push Not at h
    have : r.num.natAbs ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hlt2 : r.num.natAbs < m + 1 := by
    by_contra h
    push Not at h
    have : (m + 1) ^ 2 ≤ r.num.natAbs ^ 2 := Nat.pow_le_pow_left h 2
    omega
  omega

lemma not_rat_sq_four_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℚ, r * r ≠ ((4 ^ k - 1 : ℕ) : ℚ) := by
  have h4 : 4 ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2k : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at this; exact this
  refine not_rat_sq_of_between (m := 2 ^ k - 1) ?_ ?_
  · rw [h4]
    have h1 : (2 ^ k - 1) ^ 2 + 2 ≤ (2 ^ k) ^ 2 := by
      zify [show 1 ≤ 2 ^ k by omega]
      nlinarith
    omega
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), h4]
    have hsq : 1 ≤ (2 ^ k) ^ 2 := by nlinarith
    omega

lemma not_rat_sq_four_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∀ r : ℚ, r * r ≠ ((4 ^ k + 1 : ℕ) : ℚ) := by
  have h4 : 4 ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at this; exact this
  refine not_rat_sq_of_between (m := 2 ^ k) ?_ ?_
  · rw [h4]; omega
  · rw [h4]; nlinarith

lemma lemma_7_1_high_case (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hsub : lowSet (S.G i) (S.q i) ⊆ lightSet (S.G i) (S.q i) B.θ)
    (hhigh : (highSet (S.G i) (S.q i)).Nonempty) :
    S.q i ≤ 7 := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  obtain ⟨v, hv⟩ := hhigh
  have hfv : deficiency G q v = -1 := highSet_deficiency_eq G q (B.hmax_deg i) hv
  have hdeg_v : G.degree v = q + 2 := by
    unfold deficiency at hfv
    omega
  have hZ_vv : ZMat G q v v = -2 := by
    rw [ZMat_diag, hfv]
    norm_num
  have hZ_row : ∑ w : _, ZMat G q v w = 1 := ZMat_row_sum G q (Fintype.card_fin _) v
  have hZ_erase : ∑ w ∈ Finset.univ.erase v, ZMat G q v w = 3 := by
    have h := Finset.add_sum_erase Finset.univ (fun w => ZMat G q v w) (Finset.mem_univ v)
    linarith
  have hZ_nonneg : ∀ w ∈ Finset.univ.erase v, 0 ≤ ZMat G q v w := by
    intro w hw
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    rw [ZMat_offDiag G q hvw]
    have hcod_le : (codeg G v w : ℚ) ≤ 1 := by
      exact_mod_cast (S.ext i).c4free v w hvw
    by_cases hadj : G.Adj v w
    · rw [ite_eq_left hadj]
      have hfw : deficiency G q w ≤ 1 := by
        by_cases hw_low : w ∈ lowSet G q
        · have hwL := hsub hw_low
          rw [lightSet, Finset.mem_filter] at hwL
          exact le_of_eq hwL.2.2.1
        · rw [lowSet, Finset.mem_filter] at hw_low
          by_contra hgt
          exact hw_low ⟨Finset.mem_univ w, by omega⟩
      have hfwq : (deficiency G q w : ℚ) ≤ 1 := by exact_mod_cast hfw
      have hfvq : (deficiency G q v : ℚ) = -1 := by exact_mod_cast hfv
      linarith
    · rw [ite_eq_right hadj]
      linarith
  have hnonlow_le : (G.neighborFinset v \ lowSet G q).card ≤ 3 := by
    have hsub_er : G.neighborFinset v \ lowSet G q ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, Finset.mem_univ w⟩
    have h1 : ((G.neighborFinset v \ lowSet G q).card : ℚ) ≤
        ∑ w ∈ G.neighborFinset v \ lowSet G q, ZMat G q v w := by
      have hcard : ((G.neighborFinset v \ lowSet G q).card : ℚ) =
          ∑ _w ∈ G.neighborFinset v \ lowSet G q, (1 : ℚ) := by simp
      rw [hcard]
      refine Finset.sum_le_sum fun w hw => ?_
      have hw' := Finset.mem_sdiff.mp hw
      have hvw : v ≠ w := (G.ne_of_adj (adj_of_mem_nbr hw'.1))
      rw [ZMat_offDiag G q hvw, ite_eq_left (adj_of_mem_nbr hw'.1)]
      have hcod_le : (codeg G v w : ℚ) ≤ 1 := by
        exact_mod_cast (S.ext i).c4free v w hvw
      have hfw : deficiency G q w ≤ 0 := by
        rw [lowSet, Finset.mem_filter] at hw'
        by_contra hgt
        exact hw'.2 ⟨Finset.mem_univ w, by omega⟩
      have hfwq : (deficiency G q w : ℚ) ≤ 0 := by exact_mod_cast hfw
      have hfvq : (deficiency G q v : ℚ) = -1 := by exact_mod_cast hfv
      linarith
    have h2 : ∑ w ∈ G.neighborFinset v \ lowSet G q, ZMat G q v w ≤
        ∑ w ∈ Finset.univ.erase v, ZMat G q v w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun w hw _ => hZ_nonneg w hw
    have h3 : ((G.neighborFinset v \ lowSet G q).card : ℚ) ≤ 3 := by linarith
    exact_mod_cast h3
  have hlow_ge : q - 1 ≤ (G.neighborFinset v ∩ lowSet G q).card := by
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (lowSet G q)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_v] at hpart
    omega
  have hsum_low : ∑ w ∈ G.neighborFinset v ∩ lowSet G q, ZMat G q v w ≤ 3 := by
    have hsub_er : G.neighborFinset v ∩ lowSet G q ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, Finset.mem_univ w⟩
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun w hw _ => hZ_nonneg w hw
    linarith
  have hsum_low_eq : ∑ w ∈ G.neighborFinset v ∩ lowSet G q, ZMat G q v w =
      ((G.neighborFinset v ∩ lowSet G q).card : ℚ) -
        ∑ w ∈ G.neighborFinset v ∩ lowSet G q, (codeg G v w : ℚ) := by
    have hcard : ((G.neighborFinset v ∩ lowSet G q).card : ℚ) =
        ∑ _w ∈ G.neighborFinset v ∩ lowSet G q, (1 : ℚ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    have hvw : v ≠ w := G.ne_of_adj hw.1
    have hwL := hsub hw.2
    rw [lightSet, Finset.mem_filter] at hwL
    rw [ZMat_offDiag G q hvw, ite_eq_left hw.1, hfv, hwL.2.2.1]
    norm_num
  have hsum_cod_le : ∑ w ∈ G.neighborFinset v ∩ lowSet G q, codeg G v w ≤
      (G.neighborFinset v \ lowSet G q).card := by
    have hterm : ∀ w ∈ G.neighborFinset v ∩ lowSet G q,
        codeg G v w = ∑ u ∈ G.neighborFinset v \ lowSet G q, if G.Adj w u then 1 else 0 := by
      intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      have hwL := hsub hw.2
      unfold codeg
      have hfilt : (G.neighborFinset v \ lowSet G q).filter (G.Adj w) =
          G.neighborFinset v ∩ G.neighborFinset w := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hvu, _⟩, hwu⟩; exact ⟨hvu, hwu⟩
        · rintro ⟨hvu, hwu⟩
          refine ⟨⟨hvu, fun hu_low => ?_⟩, hwu⟩
          exact B.hlight_indep i hwL (hsub hu_low) (G.ne_of_adj hwu) hwu
      rw [← hfilt, Finset.card_filter]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    calc ∑ u ∈ G.neighborFinset v \ lowSet G q,
          ∑ w ∈ G.neighborFinset v ∩ lowSet G q, (if G.Adj w u then 1 else 0)
        ≤ ∑ u ∈ G.neighborFinset v \ lowSet G q, 1 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.sum_boole]
          have hu_nv : G.Adj v u := adj_of_mem_nbr (Finset.mem_sdiff.mp hu).1
          have hvu : v ≠ u := G.ne_of_adj hu_nv
          have hle1 := (S.ext i).c4free v u hvu
          have hsub_u : (G.neighborFinset v ∩ lowSet G q).filter (fun w => G.Adj w u) ⊆
              G.neighborFinset v ∩ G.neighborFinset u := by
            intro w hw
            rw [Finset.mem_filter, Finset.mem_inter] at hw
            rw [Finset.mem_inter]
            exact ⟨hw.1.1, mem_nbr_of_adj hw.2.symm⟩
          exact le_trans (Finset.card_le_card hsub_u) hle1
      _ = (G.neighborFinset v \ lowSet G q).card := by simp
  have hsum_cod_q : ∑ w ∈ G.neighborFinset v ∩ lowSet G q, (codeg G v w : ℚ) ≤ 3 := by
    have hle : ∑ w ∈ G.neighborFinset v ∩ lowSet G q, codeg G v w ≤ 3 :=
      le_trans hsum_cod_le hnonlow_le
    exact_mod_cast hle
  rw [hsum_low_eq] at hsum_low
  have hlow_q : ((G.neighborFinset v ∩ lowSet G q).card : ℚ) ≤ 6 := by linarith
  have hlow_nat : (G.neighborFinset v ∩ lowSet G q).card ≤ 6 := by exact_mod_cast hlow_q
  omega

lemma lemma_7_1_no_high_case (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hk2 : 2 ≤ S.k i)
    (hsub : lowSet (S.G i) (S.q i) ⊆ lightSet (S.G i) (S.q i) B.θ)
    (hnohigh : highSet (S.G i) (S.q i) = ∅) :
    S.q i ≤ (2 * B.C ^ 2 + 2 * B.C ^ 3) + (2 * B.C ^ 2 + 2 * B.C ^ 3) ^ 2 := by
  let G := S.G i
  let q := S.q i
  let V := Fin (q ^ 2 + q + 2)
  let L := lightSet G q B.θ
  have hf01 : ∀ v : V, deficiency G q v = 0 ∨ deficiency G q v = 1 := by
    intro v
    by_cases hv : v ∈ lowSet G q
    · right
      have hvL := hsub hv
      rw [lightSet, Finset.mem_filter] at hvL
      exact hvL.2.2.1
    · left
      have hv_not_high : v ∉ highSet G q := by rw [hnohigh]; simp
      have hv_ge : 0 ≤ deficiency G q v := by
        rw [highSet, Finset.mem_filter] at hv_not_high
        by_contra hlt
        exact hv_not_high ⟨Finset.mem_univ v, by omega⟩
      have hv_le : deficiency G q v ≤ 0 := by
        rw [lowSet, Finset.mem_filter] at hv
        by_contra hgt
        exact hv ⟨Finset.mem_univ v, lt_of_not_ge hgt⟩
      omega
  have hZ_diag0 : ∀ v : V, ZMat G q v v = 0 := by
    intro v
    rw [ZMat_diag]
    rcases hf01 v with h | h <;> simp [h]
  have hZ_int : ∀ u v : V, ∃ z : ℤ, ZMat G q u v = (z : ℚ) := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact ⟨0, hZ_diag0 u⟩
    · rw [ZMat_offDiag G q huv]
      rcases hf01 u with hu | hu <;> rcases hf01 v with hv | hv <;> split_ifs
      · exact ⟨1 - codeg G u v - (0 + 0), by simp [hu, hv]⟩
      · exact ⟨1 - codeg G u v, by push_cast; ring⟩
      · exact ⟨1 - codeg G u v - (0 + 1), by simp [hu, hv]⟩
      · exact ⟨1 - codeg G u v, by push_cast; ring⟩
      · exact ⟨1 - codeg G u v - (1 + 0), by simp [hu, hv]⟩
      · exact ⟨1 - codeg G u v, by push_cast; ring⟩
      · exact ⟨1 - codeg G u v - (1 + 1), by simp [hu, hv]; ring⟩
      · exact ⟨1 - codeg G u v, by push_cast; ring⟩
  let Bad0 : Finset V := @Finset.filter V (fun v => ∃ u : V, ZMat G q v u < 0)
    (Classical.decPred _) Finset.univ
  have hBad0_card : Bad0.card ≤ 2 * B.C ^ 2 := by
    have hmap : ∀ v ∈ Bad0, ∃ r1 ∈ JStar G q B.θ, ∃ r2 ∈ JStar G q B.θ,
        r1 ≠ r2 ∧ G.Adj r1 r2 ∧ (v = r1 ∨ (v ∈ L ∧ G.Adj v r1 ∧ G.Adj v r2)) := by
      intro v hv
      simp only [Bad0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨u, hvu⟩ := hv
      have hne : v ≠ u := by
        rintro rfl
        linarith [hZ_diag0 v]
      rw [ZMat_offDiag G q hne] at hvu
      have hadj : G.Adj v u := by
        by_contra hnad
        rw [ite_eq_right hnad] at hvu
        have hcod : (codeg G v u : ℚ) ≤ 1 := by exact_mod_cast (S.ext i).c4free v u hne
        linarith
      rw [ite_eq_left hadj] at hvu
      have hcod1 : codeg G v u = 1 := by
        rcases hf01 v with hfv | hfv <;> rcases hf01 u with hfu | hfu
        · rw [hfv, hfu] at hvu
          have hcod : codeg G v u ≤ 1 := (S.ext i).c4free v u hne
          norm_num at hvu; omega
        · rw [hfv, hfu] at hvu; norm_num at hvu
          exact le_antisymm ((S.ext i).c4free v u hne) hvu
        · rw [hfv, hfu] at hvu; norm_num at hvu
          exact le_antisymm ((S.ext i).c4free v u hne) hvu
        · have hvL : v ∈ L :=
            hsub (by rw [lowSet, Finset.mem_filter]
                     exact ⟨Finset.mem_univ v, by change 0 < deficiency G q v; omega⟩)
          have huL : u ∈ L :=
            hsub (by rw [lowSet, Finset.mem_filter]
                     exact ⟨Finset.mem_univ u, by change 0 < deficiency G q u; omega⟩)
          exfalso; exact B.hlight_indep i hvL huL hne hadj
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < codeg G v u)
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      rcases hf01 v with hfv | hfv
      · have hfu : deficiency G q u = 1 := by
          rcases hf01 u with h | h
          · rw [hfv, h, hcod1] at hvu; norm_num at hvu
          · exact h
        have huL : u ∈ L :=
          hsub (by rw [lowSet, Finset.mem_filter]
                   exact ⟨Finset.mem_univ u, by change 0 < deficiency G q u; omega⟩)
        have hv_reg : v ∈ regSet G q := by
          rw [regSet, Finset.mem_filter]; exact ⟨Finset.mem_univ v, hfv⟩
        have hw_reg : w ∈ regSet G q := by
          rw [regSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          rcases hf01 w with hw0 | hw1
          · exact hw0
          · have hwL : w ∈ L :=
              hsub (by rw [lowSet, Finset.mem_filter]
                       exact ⟨Finset.mem_univ w, by change 0 < deficiency G q w; omega⟩)
            exfalso; exact B.hlight_indep i huL hwL (G.ne_of_adj hw.2) hw.2
        have hvJ : v ∈ JStar G q B.θ := by
          simp only [JStar, Finset.mem_filter]
          exact ⟨hv_reg, u, huL, hadj, w, hw.1, hw.2⟩
        have hwJ : w ∈ JStar G q B.θ := by
          simp only [JStar, Finset.mem_filter]
          exact ⟨hw_reg, u, huL, hw.2.symm, v, hw.1.symm, hadj.symm⟩
        exact ⟨v, hvJ, w, hwJ, G.ne_of_adj hw.1, hw.1, Or.inl rfl⟩
      · have hvL : v ∈ L :=
          hsub (by rw [lowSet, Finset.mem_filter]
                   exact ⟨Finset.mem_univ v, by change 0 < deficiency G q v; omega⟩)
        have hfu : deficiency G q u = 0 := by
          rcases hf01 u with h | h
          · exact h
          · have huL : u ∈ L :=
              hsub (by rw [lowSet, Finset.mem_filter]
                       exact ⟨Finset.mem_univ u, by change 0 < deficiency G q u; omega⟩)
            exfalso; exact B.hlight_indep i hvL huL hne hadj
        have hu_reg : u ∈ regSet G q := by
          rw [regSet, Finset.mem_filter]; exact ⟨Finset.mem_univ u, hfu⟩
        have hw_reg : w ∈ regSet G q := by
          rw [regSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          rcases hf01 w with hw0 | hw1
          · exact hw0
          · have hwL : w ∈ L :=
              hsub (by rw [lowSet, Finset.mem_filter]
                       exact ⟨Finset.mem_univ w, by change 0 < deficiency G q w; omega⟩)
            exfalso; exact B.hlight_indep i hvL hwL (G.ne_of_adj hw.1) hw.1
        have huJ : u ∈ JStar G q B.θ := by
          simp only [JStar, Finset.mem_filter]
          exact ⟨hu_reg, v, hvL, hadj.symm, w, hw.2, hw.1⟩
        have hwJ : w ∈ JStar G q B.θ := by
          simp only [JStar, Finset.mem_filter]
          exact ⟨hw_reg, v, hvL, hw.1.symm, u, hw.2.symm, hadj⟩
        exact ⟨u, huJ, w, hwJ, G.ne_of_adj hw.2, hw.2, Or.inr ⟨hvL, hadj, hw.1⟩⟩
    choose r1 hr1 r2 hr2 hne hr12 hcase using fun v (hv : v ∈ Bad0) => hmap v hv
    let Target := (JStar G q B.θ ×ˢ JStar G q B.θ) ×ˢ (Finset.univ : Finset Bool)
    have hTarget : Target.card ≤ 2 * B.C ^ 2 := by
      simp only [Target, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have hJ := B.hJStar_card i
      nlinarith
    have hinj : ∀ v1 (hv1 : v1 ∈ Bad0) v2 (hv2 : v2 ∈ Bad0),
        ((r1 v1 hv1, r2 v1 hv1), decide (v1 ∈ L)) =
          ((r1 v2 hv2, r2 v2 hv2), decide (v2 ∈ L)) → v1 = v2 := by
      intro v1 hv1 v2 hv2 heq
      have hr1_eq : r1 v1 hv1 = r1 v2 hv2 := congrArg (fun x => x.1.1) heq
      have hr2_eq : r2 v1 hv1 = r2 v2 hv2 := congrArg (fun x => x.1.2) heq
      have hL_eq : decide (v1 ∈ L) = decide (v2 ∈ L) := congrArg Prod.snd heq
      rcases hcase v1 hv1 with hv1_eq | ⟨hv1L, h11, h12⟩
      · rcases hcase v2 hv2 with hv2_eq | ⟨hv2L, _, _⟩
        · exact hv1_eq.trans (hr1_eq.trans hv2_eq.symm)
        · exfalso
          have hr1_not_L : r1 v1 hv1 ∉ L := by
            have hr1J := hr1 v1 hv1
            simp only [JStar, Finset.mem_filter, regSet] at hr1J
            have hlow : r1 v1 hv1 ∉ lowSet G q := by
              rw [lowSet, Finset.mem_filter]
              intro h; have := hr1J.1.2; omega
            exact fun hL => hlow (by
              dsimp only [L] at hL; rw [lightSet, Finset.mem_filter] at hL; exact hL.1)
          rw [← hv1_eq] at hr1_not_L
          simp [hr1_not_L, hv2L] at hL_eq
      · rcases hcase v2 hv2 with hv2_eq | ⟨hv2L, h21, h22⟩
        · exfalso
          have hr1_not_L : r1 v2 hv2 ∉ L := by
            have hr1J := hr1 v2 hv2
            simp only [JStar, Finset.mem_filter, regSet] at hr1J
            have hlow : r1 v2 hv2 ∉ lowSet G q := by
              rw [lowSet, Finset.mem_filter]
              intro h; have := hr1J.1.2; omega
            exact fun hL => hlow (by
              dsimp only [L] at hL; rw [lightSet, Finset.mem_filter] at hL; exact hL.1)
          rw [← hv2_eq] at hr1_not_L
          simp [hv1L, hr1_not_L] at hL_eq
        · have hcod1 : (G.neighborFinset (r1 v1 hv1) ∩ G.neighborFinset (r2 v1 hv1)).card ≤ 1 :=
            (S.ext i).c4free _ _ (hne v1 hv1)
          have hm1 : v1 ∈ G.neighborFinset (r1 v1 hv1) ∩ G.neighborFinset (r2 v1 hv1) := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨h11.symm, h12.symm⟩
          have hm2 : v2 ∈ G.neighborFinset (r1 v1 hv1) ∩ G.neighborFinset (r2 v1 hv1) := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
              hr1_eq, hr2_eq]
            exact ⟨h21.symm, h22.symm⟩
          have hcard1 : (G.neighborFinset (r1 v1 hv1) ∩ G.neighborFinset (r2 v1 hv1)).card = 1 :=
            le_antisymm hcod1 (Finset.card_pos.mpr ⟨v1, hm1⟩)
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          rw [ha, Finset.mem_singleton] at hm1 hm2
          rw [hm1, hm2]
    have hle : Bad0.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v ∈ Bad0 then ((r1 v hv, r2 v hv), decide (v ∈ L))
          else ((v, v), false)) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe] at hv
        simp only [dite_eq_left hv, Target, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
          and_true]
        exact ⟨hr1 v hv, hr2 v hv⟩
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_coe] at hv1 hv2
        simp only [dite_eq_left hv1, dite_eq_left hv2] at heq
        exact hinj v1 hv1 v2 hv2 heq
    exact le_trans hle hTarget
  let Bad : Finset V := Bad0 ∪ Bad0.biUnion (fun w => posPartners G q w)
  have hBad_card : Bad.card ≤ 2 * B.C ^ 2 + 2 * B.C ^ 3 := by
    have hpos_le : ∀ w : V, (posPartners G q w).card ≤ B.C := by
      intro w
      rcases hf01 w with hw0 | hw1
      · exact B.hreg_pos i w (by rw [regSet, Finset.mem_filter]; exact ⟨Finset.mem_univ w, hw0⟩)
      · exact B.hlight_pos i w (hsub (by rw [lowSet, Finset.mem_filter]; exact ⟨Finset.mem_univ w,
        by change 0 < deficiency G q w; omega⟩))
    calc Bad.card
        ≤ Bad0.card + (Bad0.biUnion (fun w => posPartners G q w)).card := Finset.card_union_le _ _
      _ ≤ Bad0.card + ∑ w ∈ Bad0, (posPartners G q w).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ Bad0.card + ∑ _w ∈ Bad0, B.C := by
          gcongr with w _; exact hpos_le w
      _ = Bad0.card + Bad0.card * B.C := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * B.C ^ 2 + (2 * B.C ^ 2) * B.C := by gcongr
      _ = 2 * B.C ^ 2 + 2 * B.C ^ 3 := by ring
  have hGood_Z2 : ∀ v ∉ Bad, ∀ u : V, (ZMat G q * ZMat G q) v u = if v = u then 1 else 0 := by
    intro v hv u
    have hv0 : v ∉ Bad0 := fun h => hv (Finset.mem_union_left _ h)
    have hv_nn : ∀ w : V, 0 ≤ ZMat G q v w := fun w => by
      by_contra hlt
      exact hv0 (by
        simp only [Bad0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, by linarith⟩)
    have hZ_row := ZMat_row_sum G q (Fintype.card_fin _) v
    have h1_exists : ∃ σ : V, ZMat G q v σ = 1 ∧ ∀ w ≠ σ, ZMat G q v w = 0 := by
      have hpos : ∃ σ : V, 0 < ZMat G q v σ := by
        by_contra hno
        have h0 : ∀ w, ZMat G q v w = 0 := fun w =>
          le_antisymm (by by_contra hgt; exact hno ⟨w, by linarith⟩) (hv_nn w)
        simp [h0] at hZ_row
      obtain ⟨σ, hσ_pos⟩ := hpos
      obtain ⟨z, hz⟩ := hZ_int v σ
      have hz1 : 1 ≤ z := by
        have : (0 : ℚ) < (z : ℚ) := hz ▸ hσ_pos
        exact_mod_cast this
      have hσ_eq : ZMat G q v σ = 1 := by
        have hle : ZMat G q v σ ≤ ∑ w : V, ZMat G q v w :=
          Finset.single_le_sum (fun w _ => hv_nn w) (Finset.mem_univ σ)
        rw [hZ_row] at hle
        have hz_le : z ≤ 1 := by exact_mod_cast (hz ▸ hle : (z : ℚ) ≤ 1)
        have : z = 1 := by omega
        rw [hz, this, Int.cast_one]
      refine ⟨σ, hσ_eq, fun w hw => ?_⟩
      have hsum_er := Finset.add_sum_erase Finset.univ (fun x => ZMat G q v x) (Finset.mem_univ σ)
      rw [hσ_eq, hZ_row] at hsum_er
      have hsum0 : ∑ x ∈ Finset.univ.erase σ, ZMat G q v x = 0 := by linarith
      have hw_mem : w ∈ Finset.univ.erase σ := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
      exact le_antisymm
        (by rw [← hsum0]; exact Finset.single_le_sum (fun x _ => hv_nn x) hw_mem)
        (hv_nn w)
    obtain ⟨σ, hσ1, hσ0⟩ := h1_exists
    have hσ_not_Bad0 : σ ∉ Bad0 := by
      intro hσ_bad
      apply hv
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσ_bad, ?_⟩)
      rw [posPartners, Finset.mem_filter]
      have hsym : ZMat G q σ v = ZMat G q v σ := by
        have := congrFun (congrFun (ZMat_symm G q) v) σ
        simpa using this
      rw [hsym, hσ1]
      exact ⟨Finset.mem_univ v, by norm_num⟩
    have hσ_nn : ∀ w : V, 0 ≤ ZMat G q σ w := fun w => by
      by_contra hlt
      exact hσ_not_Bad0 (by
        simp only [Bad0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, by linarith⟩)
    have hσ_row := ZMat_row_sum G q (Fintype.card_fin _) σ
    have hσv : ZMat G q σ v = 1 := by
      have hsym := congrFun (congrFun (ZMat_symm G q) v) σ
      simpa [hσ1] using hsym
    have hσ_other : ∀ w ≠ v, ZMat G q σ w = 0 := fun w hw => by
      have hsum_er := Finset.add_sum_erase Finset.univ (fun x => ZMat G q σ x) (Finset.mem_univ v)
      rw [hσv, hσ_row] at hsum_er
      have hsum0 : ∑ x ∈ Finset.univ.erase v, ZMat G q σ x = 0 := by linarith
      have hw_mem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
      exact le_antisymm
        (by rw [← hsum0]; exact Finset.single_le_sum (fun x _ => hσ_nn x) hw_mem)
        (hσ_nn w)
    rw [Matrix.mul_apply]
    have hterm : ∀ w : V, ZMat G q v w * ZMat G q w u =
        if w = σ then ZMat G q σ u else 0 := fun w => by
      by_cases hwσ : w = σ
      · subst hwσ; simp [hσ1]
      · simp [hwσ, hσ0 w hwσ]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hvu : v = u
    · subst hvu; simp [hσv]
    · simp [hvu, hσ_other u (Ne.symm hvu)]
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let B := BMat G q
  let Z := ZMat G q
  let ones : V → ℚ := fun _ => 1
  let V1perp : Submodule ℚ (V → ℚ) :=
    { carrier := {x | ∑ v : V, x v = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change ∑ v, (x v + y v) = 0
        rw [Finset.sum_add_distrib, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by
        change ∑ v, (c * x v) = 0
        rw [← Finset.mul_sum, hx, mul_zero] }
  let Z_lin : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' Z
  let B_lin : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' B
  let Z2mI : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Z_lin ∘ₗ Z_lin - LinearMap.id
  let U : Submodule ℚ (V → ℚ) := LinearMap.range (Z2mI.comp V1perp.subtype)
  have hZ_pres_perp : ∀ x ∈ V1perp, Z_lin x ∈ V1perp := fun x hx => by
    change ∑ v : V, (Z *ᵥ x) v = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ u : V, ∑ v : V, Z v u * x u = x u := fun u => by
      rw [← Finset.sum_mul]
      have hsym : ∀ v, Z v u = Z u v := fun v => by
        have := congrFun (congrFun (ZMat_symm G q) u) v
        simpa using this
      simp_rw [hsym]
      rw [ZMat_row_sum G q (Fintype.card_fin _) u, one_mul]
    simp_rw [hcol]
    exact hx
  have hB_pres_perp : ∀ x ∈ V1perp, B_lin x ∈ V1perp := fun x hx => by
    change ∑ v : V, (B *ᵥ x) v = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ u : V, ∑ v : V, B v u * x u = ((q : ℚ) + 1) * x u := fun u => by
      rw [← Finset.sum_mul]
      have hsym : ∀ v, B v u = B u v := fun v => by
        by_cases h : v = u <;> simp [B, BMat, adj_comm, h, Ne.symm]
      simp_rw [hsym]
      rw [BMat_row_sum G q u]
    simp_rw [hcol, ← Finset.mul_sum]
    rw [hx, mul_zero]
  have hU_le_perp : U ≤ V1perp := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact V1perp.sub_mem (hZ_pres_perp _ (hZ_pres_perp x hx)) hx
  have hBZ_comm : B_lin ∘ₗ Z_lin = Z_lin ∘ₗ B_lin := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, BMat_mul_ZMat_comm]
  have hB_pres_U : ∀ x ∈ U, B_lin x ∈ U := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine ⟨⟨B_lin x, hB_pres_perp x hx⟩, ?_⟩
    have hcomm : B_lin (Z2mI x) = Z2mI (B_lin x) := by
      simp only [Z2mI, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
      have h1 : B_lin (Z_lin (Z_lin x)) = Z_lin (Z_lin (B_lin x)) := by
        have hc := congrArg (fun f => f x) hBZ_comm
        dsimp only [LinearMap.comp_apply] at hc
        have hc2 := congrArg (fun f => f (Z_lin x)) hBZ_comm
        dsimp only [LinearMap.comp_apply] at hc2
        rw [hc2, hc]
      rw [h1]
    exact hcomm.symm
  let U_perp : Submodule ℚ (V → ℚ) :=
    { carrier := {y | ∀ x ∈ U, dotProduct x y = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {y1 y2} hy1 hy2 x hx => by
        rw [dotProduct_add, hy1 x hx, hy2 x hx, add_zero]
      smul_mem' := fun c {y} hy x hx => by
        rw [dotProduct_smul, hy x hx, smul_zero] }
  have hcompl : IsCompl U U_perp := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxU hxP
      have hdot : dotProduct x x = 0 := hxP x hxU
      ext v
      have hsq : ∀ w : V, 0 ≤ x w * x w := fun w => mul_self_nonneg (x w)
      have hv0 : x v * x v = 0 := by
        have hle : x v * x v ≤ dotProduct x x :=
          Finset.single_le_sum (fun w _ => hsq w) (Finset.mem_univ v)
        linarith [hsq v]
      exact mul_self_eq_zero.mp hv0
    · rw [codisjoint_iff]
      -- Use linear map `x ↦ (u ↦ dotProduct u x)` from `(V → ℚ)` to `Module.Dual ℚ U`
      -- Its kernel is `U_perp`, so `finrank (V → ℚ) ≤ finrank U_perp + finrank U`
      let phi : (V → ℚ) →ₗ[ℚ] (U →ₗ[ℚ] ℚ) :=
        { toFun := fun y =>
            { toFun := fun u => dotProduct u.1 y
              map_add' := fun u1 u2 => add_dotProduct u1.1 u2.1 y
              map_smul' := fun c u => smul_dotProduct c u.1 y }
          map_add' := fun y1 y2 => by ext u; exact dotProduct_add u.1 y1 y2
          map_smul' := fun c y => by ext u; exact dotProduct_smul c u.1 y }
      have hker : LinearMap.ker phi = U_perp := by
        ext y
        simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, phi,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall, U_perp, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      have hrk := LinearMap.finrank_range_add_finrank_ker phi
      rw [hker] at hrk
      have hdual : Module.finrank ℚ (LinearMap.range phi) ≤ Module.finrank ℚ (U →ₗ[ℚ] ℚ) :=
        Submodule.finrank_le _
      have hdual_eq : Module.finrank ℚ (U →ₗ[ℚ] ℚ) = Module.finrank ℚ U :=
        Subspace.dual_finrank_eq
      have hdisj : Disjoint U U_perp := by
        rw [Submodule.disjoint_def]
        intro x hxU hxP
        have hdot : dotProduct x x = 0 := hxP x hxU
        ext v
        have hsq : ∀ w : V, 0 ≤ x w * x w := fun w => mul_self_nonneg (x w)
        have hv0 : x v * x v = 0 := by
          have hle : x v * x v ≤ dotProduct x x :=
            Finset.single_le_sum (fun w _ => hsq w) (Finset.mem_univ v)
          linarith [hsq v]
        exact mul_self_eq_zero.mp hv0
      have hfin : Module.finrank ℚ (U ⊔ U_perp : Submodule ℚ (V → ℚ)) =
          Module.finrank ℚ U + Module.finrank ℚ U_perp :=
        Submodule.finrank_sup_add_finrank_inf_eq U U_perp ▸ by
          rw [hdisj.eq_bot, finrank_bot, add_zero]
      have htop : Module.finrank ℚ (V → ℚ) ≤ Module.finrank ℚ (U ⊔ U_perp : Submodule ℚ (V →
        ℚ)) := by
        omega
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) htop)
  let e := Submodule.prodEquivOfIsCompl U U_perp hcompl
  let P_lin : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    (U.subtype.comp (LinearMap.fst ℚ U U_perp)).comp e.symm.toLinearMap
  have hP_mem : ∀ x, P_lin x ∈ U := fun x => Submodule.coe_mem _
  have hP_split : ∀ x, ∃ w ∈ U_perp, x = P_lin x + w := fun x => by
    refine ⟨(e.symm x).2.1, Submodule.coe_mem _, ?_⟩
    exact (e.apply_symm_apply x).symm
  have hP_of_U : ∀ u ∈ U, P_lin u = u := fun u hu => by
    have h : e (⟨u, hu⟩, 0) = u := by simp [e]
    have hs : e.symm u = (⟨u, hu⟩, 0) := e.symm_apply_eq.mpr h.symm
    simp [P_lin, hs]
  have hP_of_Up : ∀ w ∈ U_perp, P_lin w = 0 := fun w hw => by
    have h : e (0, ⟨w, hw⟩) = w := by simp [e]
    have hs : e.symm w = (0, ⟨w, hw⟩) := e.symm_apply_eq.mpr h.symm
    simp [P_lin, hs]
  let P : Matrix V V ℚ := LinearMap.toMatrix' P_lin
  have hB_selfadj : ∀ x y : V → ℚ, dotProduct (B_lin x) y = dotProduct x (B_lin y) := by
    intro x y
    simp only [B_lin, Matrix.toLin'_apply, dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hBs : B v u = B u v := by
      by_cases h : v = u <;> simp [B, BMat, adj_comm, h, Ne.symm]
    rw [hBs]; ring
  have hB_pres_U_perp : ∀ y ∈ U_perp, B_lin y ∈ U_perp := fun y hy x hx => by
    rw [← hB_selfadj]
    exact hy (B_lin x) (hB_pres_U x hx)
  have hBP_lin : B_lin ∘ₗ P_lin = P_lin ∘ₗ B_lin := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, hw, hx⟩ := hP_split x
    have hu : P_lin x ∈ U := hP_mem x
    have hsplit : B_lin x = B_lin (P_lin x) + B_lin w := by
      conv_lhs => rw [hx]
      rw [map_add]
    change B_lin (P_lin x) = P_lin (B_lin x)
    rw [hsplit, map_add, hP_of_U _ (hB_pres_U _ hu), hP_of_Up _ (hB_pres_U_perp w hw), add_zero]
  have hBP : B * P = P * B := by
    rw [← LinearMap.toMatrix'_toLin' B]
    change LinearMap.toMatrix' B_lin * LinearMap.toMatrix' P_lin =
      LinearMap.toMatrix' P_lin * LinearMap.toMatrix' B_lin
    rw [← LinearMap.toMatrix'_comp, hBP_lin, LinearMap.toMatrix'_comp]
  have hP_symm : Pᵀ = P := by
    ext u v
    have h1 : P v u = dotProduct (Pi.single v (1 : ℚ)) (P_lin (Pi.single u (1 : ℚ))) := by
      simp [P, LinearMap.toMatrix'_apply, dotProduct, Pi.single_apply]
    have h2 : P u v = dotProduct (Pi.single u (1 : ℚ)) (P_lin (Pi.single v (1 : ℚ))) := by
      simp [P, LinearMap.toMatrix'_apply, dotProduct, Pi.single_apply]
    have hself : ∀ x y : V → ℚ, dotProduct (P_lin x) y = dotProduct x (P_lin y) := by
      intro x y
      obtain ⟨wx, hwx, hx⟩ := hP_split x
      obtain ⟨wy, hwy, hy⟩ := hP_split y
      have hux : P_lin x ∈ U := hP_mem x
      have huy : P_lin y ∈ U := hP_mem y
      have hxy1 : dotProduct (P_lin x) y = dotProduct (P_lin x) (P_lin y) := by
        calc dotProduct (P_lin x) y = dotProduct (P_lin x) (P_lin y + wy) := by
              conv_lhs => rw [hy]
          _ = dotProduct (P_lin x) (P_lin y) + dotProduct (P_lin x) wy := dotProduct_add _ _ _
          _ = dotProduct (P_lin x) (P_lin y) := by rw [hwy _ hux, add_zero]
      have hxy2 : dotProduct x (P_lin y) = dotProduct (P_lin x) (P_lin y) := by
        calc dotProduct x (P_lin y) = dotProduct (P_lin x + wx) (P_lin y) := by
              conv_lhs => rw [hx]
          _ = dotProduct (P_lin x) (P_lin y) + dotProduct wx (P_lin y) := add_dotProduct _ _ _
          _ = dotProduct (P_lin x) (P_lin y) := by
              rw [dotProduct_comm wx (P_lin y), hwx _ huy, add_zero]
      rw [hxy1, hxy2]
    rw [Matrix.transpose_apply, h1, h2, dotProduct_comm (Pi.single v 1), hself,
      dotProduct_comm]
  have hP_idem : P * P = P := by
    change LinearMap.toMatrix' P_lin * LinearMap.toMatrix' P_lin = LinearMap.toMatrix' P_lin
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    exact hP_of_U _ (hP_mem x)
  have hP_neq_zero : P ≠ 0 := by
    intro hP0
    have hP_lin0 : P_lin = 0 := by
      have h := congrArg Matrix.toLin' hP0
      simpa [P, Matrix.toLin'_toMatrix'] using h
    have hU_bot : U = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h1 : P_lin x = x := hP_of_U x hx
      rw [hP_lin0, LinearMap.zero_apply] at h1
      exact h1.symm
    have hZ2_on_perp : ∀ x ∈ V1perp, Z_lin (Z_lin x) = x := fun x hx => by
      have hm : Z2mI x ∈ U := ⟨⟨x, hx⟩, rfl⟩
      rw [hU_bot, Submodule.mem_bot] at hm
      exact sub_eq_zero.mp hm
    let U1 : Submodule ℚ (V → ℚ) := V1perp ⊓ LinearMap.ker (Z_lin - LinearMap.id)
    let Uneg1 : Submodule ℚ (V → ℚ) := V1perp ⊓ LinearMap.ker (Z_lin + LinearMap.id)
    have hB_U1 : ∀ x ∈ U1, B_lin x ∈ U1 := fun x hx => by
      refine ⟨hB_pres_perp x hx.1, ?_⟩
      change B_lin x ∈ LinearMap.ker (Z_lin - LinearMap.id)
      have hx1 : x ∈ LinearMap.ker (Z_lin - LinearMap.id) := hx.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx1 ⊢
      have hc := congrArg (fun f => f x) hBZ_comm
      dsimp only [LinearMap.comp_apply] at hc
      rw [← hc, hx1]
    have hB_Uneg1 : ∀ x ∈ Uneg1, B_lin x ∈ Uneg1 := fun x hx => by
      refine ⟨hB_pres_perp x hx.1, ?_⟩
      change B_lin x ∈ LinearMap.ker (Z_lin + LinearMap.id)
      have hx2 : x ∈ LinearMap.ker (Z_lin + LinearMap.id) := hx.2
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hx2 ⊢
      have hc := congrArg (fun f => f x) hBZ_comm
      dsimp only [LinearMap.comp_apply] at hc
      rw [← hc, hx2, map_neg]
    have htr_U1 : LinearMap.trace ℚ U1 (B_lin.restrict hB_U1) = 0 := by
      refine trace_eq_zero_of_sq_eq_smul (B_lin.restrict hB_U1) ((q - 1 : ℕ) : ℚ)
        (not_rat_sq_four_pow_sub_one hk2) ?_
      refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      have hx1 : x ∈ LinearMap.ker (Z_lin - LinearMap.id) := hx.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx1
      have hJx : J *ᵥ x = 0 := by
        ext v
        simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul]
        exact hx.1
      have hB2x : B_lin (B_lin x) = ((q : ℚ) - 1) • x := by
        change B *ᵥ (B *ᵥ x) = ((q : ℚ) - 1) • x
        rw [Matrix.mulVec_mulVec]
        have hB2 : B * B = (q : ℚ) • 1 + J - Z := by
          simp only [Z, ZMat]
          abel
        rw [hB2, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJx,
          add_zero]
        change (q : ℚ) • x - Z_lin x = ((q : ℚ) - 1) • x
        rw [hx1, sub_smul, one_smul]
      have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        have hq_ge : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hq_ge, Nat.cast_one]
      change B_lin (B_lin x) = ((q - 1 : ℕ) : ℚ) • x
      rw [hq1]
      exact hB2x
    have htr_Uneg1 : LinearMap.trace ℚ Uneg1 (B_lin.restrict hB_Uneg1) = 0 := by
      refine trace_eq_zero_of_sq_eq_smul (B_lin.restrict hB_Uneg1) ((q + 1 : ℕ) : ℚ)
        (not_rat_sq_four_pow_add_one (S.hk_pos i)) ?_
      refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      have hx2 : x ∈ LinearMap.ker (Z_lin + LinearMap.id) := hx.2
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hx2
      have hJx : J *ᵥ x = 0 := by
        ext v
        simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul]
        exact hx.1
      have hB2x : B_lin (B_lin x) = ((q : ℚ) + 1) • x := by
        change B *ᵥ (B *ᵥ x) = ((q : ℚ) + 1) • x
        rw [Matrix.mulVec_mulVec]
        have hB2 : B * B = (q : ℚ) • 1 + J - Z := by
          simp only [Z, ZMat]
          abel
        rw [hB2, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJx,
          add_zero]
        change (q : ℚ) • x - Z_lin x = ((q : ℚ) + 1) • x
        rw [hx2, sub_neg_eq_add, add_smul, one_smul]
      have hq1 : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
      change B_lin (B_lin x) = ((q + 1 : ℕ) : ℚ) • x
      rw [hq1]
      exact hB2x
    let e12 : (U1 × Uneg1) ≃ₗ[ℚ] V1perp :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, V1perp.add_mem p.1.2.1 p.2.2.1⟩
        map_add' := fun p1 p2 => Subtype.ext (by simp; abel)
        map_smul' := fun c p => Subtype.ext (by simp [smul_add])
        invFun := fun x =>
          (⟨(1 / 2 : ℚ) • (x.1 + Z_lin x.1),
              V1perp.smul_mem _ (V1perp.add_mem x.2 (hZ_pres_perp x.1 x.2)),
              by
                change (1 / 2 : ℚ) • (x.1 + Z_lin x.1) ∈ LinearMap.ker (Z_lin - LinearMap.id)
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
                  map_add, hZ2_on_perp x.1 x.2]
                module⟩,
           ⟨(1 / 2 : ℚ) • (x.1 - Z_lin x.1),
              V1perp.smul_mem _ (V1perp.sub_mem x.2 (hZ_pres_perp x.1 x.2)),
              by
                change (1 / 2 : ℚ) • (x.1 - Z_lin x.1) ∈ LinearMap.ker (Z_lin + LinearMap.id)
                rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul,
                  map_sub, hZ2_on_perp x.1 x.2]
                module⟩)
        left_inv := fun ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ => by
          have hx1z : Z_lin x1 = x1 := by
            have h : x1 ∈ LinearMap.ker (Z_lin - LinearMap.id) := hx1.2
            rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
          have hx2z : Z_lin x2 = -x2 := by
            have h : x2 ∈ LinearMap.ker (Z_lin + LinearMap.id) := hx2.2
            rwa [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
              add_eq_zero_iff_eq_neg] at h
          exact Prod.ext
            (Subtype.ext (by dsimp; rw [map_add, hx1z, hx2z]; module))
            (Subtype.ext (by dsimp; rw [map_add, hx1z, hx2z]; module))
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (by dsimp; module) }
    let BV : V1perp →ₗ[ℚ] V1perp := B_lin.restrict hB_pres_perp
    have htr_BV : LinearMap.trace ℚ V1perp BV = 0 := by
      let b1 := Module.finBasis ℚ U1
      let b2 := Module.finBasis ℚ Uneg1
      let bAll := (b1.prod b2).map e12
      rw [LinearMap.trace_eq_matrix_trace ℚ bAll BV]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      have hl : ∀ j, LinearMap.toMatrix bAll bAll BV (Sum.inl j) (Sum.inl j) =
          LinearMap.toMatrix b1 b1 (B_lin.restrict hB_U1) j j := fun j => by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hbj : bAll (Sum.inl j) = e12 (b1 j, 0) := by
          simp [bAll, Module.Basis.prod_apply]
        have hBbj : BV (bAll (Sum.inl j)) = e12 ((B_lin.restrict hB_U1) (b1 j), 0) := by
          rw [hbj]
          exact Subtype.ext (by simp [e12, BV])
        rw [hBbj]
        simp [bAll, Module.Basis.map_repr, Module.Basis.prod_repr_inl]
      have hr : ∀ j, LinearMap.toMatrix bAll bAll BV (Sum.inr j) (Sum.inr j) =
          LinearMap.toMatrix b2 b2 (B_lin.restrict hB_Uneg1) j j := fun j => by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hbj : bAll (Sum.inr j) = e12 (0, b2 j) := by
          simp [bAll, Module.Basis.prod_apply]
        have hBbj : BV (bAll (Sum.inr j)) = e12 (0, (B_lin.restrict hB_Uneg1) (b2 j)) := by
          rw [hbj]
          exact Subtype.ext (by simp [e12, BV])
        rw [hBbj]
        simp [bAll, Module.Basis.map_repr, Module.Basis.prod_repr_inr]
      simp_rw [hl, hr]
      change (LinearMap.toMatrix b1 b1 (B_lin.restrict hB_U1)).trace +
        (LinearMap.toMatrix b2 b2 (B_lin.restrict hB_Uneg1)).trace = 0
      rw [← LinearMap.trace_eq_matrix_trace ℚ b1 (B_lin.restrict hB_U1),
        ← LinearMap.trace_eq_matrix_trace ℚ b2 (B_lin.restrict hB_Uneg1)]
      rw [htr_U1, htr_Uneg1, add_zero]
    let S1 : Submodule ℚ (V → ℚ) := Submodule.span ℚ {ones}
    have hS1_compl : IsCompl V1perp S1 := by
      have hn : (Fintype.card V : ℚ) ≠ 0 := by
        rw [Fintype.card_fin]
        positivity
      rw [isCompl_iff]
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hx1 hx2
        rw [Submodule.mem_span_singleton] at hx2
        obtain ⟨c, rfl⟩ := hx2
        have hsum : ∑ _v : V, c * ones _v = 0 := hx1
        simp only [ones, mul_one, Finset.sum_const, nsmul_eq_mul] at hsum
        have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left hn
        simp [hc0]
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        let c : ℚ := (∑ v : V, x v) / (Fintype.card V : ℚ)
        have hx : x = (x - c • ones) + c • ones := by abel
        rw [hx]
        refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        change ∑ v : V, (x v - c * ones v) = 0
        simp only [ones, mul_one]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [c]
        field_simp
        ring
    have hB_S1 : ∀ x ∈ S1, B_lin x ∈ S1 := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hBones : B_lin ones = ((q : ℚ) + 1) • ones := by
        ext v
        change (B *ᵥ ones) v = ((q : ℚ) + 1) * ones v
        simp only [Matrix.mulVec, dotProduct, ones, mul_one]
        exact BMat_row_sum G q v
      rw [hBones]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have htr_S1 : LinearMap.trace ℚ S1 (B_lin.restrict hB_S1) = (q : ℚ) + 1 := by
      have hones_ne : ones ≠ 0 := by
        intro h
        have := congrFun h ⟨0, by omega⟩
        simp [ones] at this
      have hB_id : B_lin.restrict hB_S1 = ((q : ℚ) + 1) • LinearMap.id := by
        refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        ext v
        change (B *ᵥ (c • ones)) v = ((q : ℚ) + 1) * (c * ones v)
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : (B *ᵥ ones) v = (q : ℚ) + 1 := by
          simp only [Matrix.mulVec, dotProduct, ones, mul_one]
          exact BMat_row_sum G q v
        rw [h1]; simp only [ones]; ring
      rw [hB_id, map_smul, LinearMap.trace_id, finrank_span_singleton hones_ne]
      simp
    have htr_all : LinearMap.trace ℚ (V → ℚ) B_lin = (q : ℚ) + 1 := by
      let e := Submodule.prodEquivOfIsCompl V1perp S1 hS1_compl
      let b1 := Module.finBasis ℚ V1perp
      let b2 := Module.finBasis ℚ S1
      let bAll := (b1.prod b2).map e
      rw [LinearMap.trace_eq_matrix_trace ℚ bAll B_lin]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      have he_apply : ∀ z : V1perp × S1, e z = (z.1 : V → ℚ) + (z.2 : V → ℚ) := fun _ => rfl
      have hl : ∀ j, LinearMap.toMatrix bAll bAll B_lin (Sum.inl j) (Sum.inl j) =
          LinearMap.toMatrix b1 b1 BV j j := fun j => by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hbj : bAll (Sum.inl j) = (b1 j : V → ℚ) := by
          simp [bAll, Module.Basis.prod_apply]; rw [he_apply]; simp
        have hBbj : B_lin (bAll (Sum.inl j)) = e (BV (b1 j), 0) := by
          rw [hbj, he_apply]; simp [BV]
        rw [hBbj]
        simp [bAll, Module.Basis.map_repr, Module.Basis.prod_repr_inl]
      have hr : ∀ j, LinearMap.toMatrix bAll bAll B_lin (Sum.inr j) (Sum.inr j) =
          LinearMap.toMatrix b2 b2 (B_lin.restrict hB_S1) j j := fun j => by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hbj : bAll (Sum.inr j) = (b2 j : V → ℚ) := by
          simp [bAll, Module.Basis.prod_apply]; rw [he_apply]; simp
        have hBbj : B_lin (bAll (Sum.inr j)) = e (0, (B_lin.restrict hB_S1) (b2 j)) := by
          rw [hbj, he_apply]; simp
        rw [hBbj]
        simp [bAll, Module.Basis.map_repr, Module.Basis.prod_repr_inr]
      simp_rw [hl, hr]
      change (LinearMap.toMatrix b1 b1 BV).trace +
        (LinearMap.toMatrix b2 b2 (B_lin.restrict hB_S1)).trace = (q : ℚ) + 1
      rw [← LinearMap.trace_eq_matrix_trace ℚ b1 BV,
        ← LinearMap.trace_eq_matrix_trace ℚ b2 (B_lin.restrict hB_S1)]
      rw [htr_BV, htr_S1, zero_add]
    have htr_B : LinearMap.trace ℚ (V → ℚ) B_lin = 2 * (q : ℚ) + 2 - 2 * (S.a i : ℚ) := by
      rw [Matrix.trace_toLin'_eq]
      simp only [Matrix.trace, Matrix.diag, B, BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
        SimpleGraph.irrefl, ↓reduceIte, zero_add, Matrix.diagonal_apply]
      have hsum := sum_deficiency_eq (S.ext i)
      exact_mod_cast hsum
    rw [htr_B] at htr_all
    have heq_int : (2 * (q : ℤ) + 2 - 2 * (S.a i : ℤ)) = (q : ℤ) + 1 := by
      exact_mod_cast htr_all
    have hq_even := S.q_even i
    obtain ⟨m, hm⟩ := hq_even
    omega
  have hP_zero_outside : ∀ v ∉ Bad, ∀ u : V, P v u = 0 := by
    intro v hv u
    have hcol : P_lin (Pi.single u (1 : ℚ)) ∈ U := Submodule.coe_mem _
    obtain ⟨⟨y, _⟩, hy⟩ := hcol
    have hZ2_v : (Z2mI y) v = 0 := by
      change (Z_lin (Z_lin y) - y) v = 0
      change (Z *ᵥ (Z *ᵥ y)) v - y v = 0
      rw [Matrix.mulVec_mulVec]
      simp only [Z, Matrix.mulVec, dotProduct, hGood_Z2 v hv, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    have hev : (P_lin (Pi.single u (1 : ℚ))) v = 0 := by rw [← hy]; exact hZ2_v
    simpa [P, LinearMap.toMatrix'_apply] using hev
  let Supp : Finset V := Bad.filter fun v => P v v ≠ 0
  have hSupp_ne : Supp.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hdiag0 : ∀ v : V, P v v = 0 := by
      intro v
      by_cases hv : v ∈ Bad
      · by_contra hne
        have : v ∈ Supp := Finset.mem_filter.mpr ⟨hv, hne⟩
        rw [hEmp] at this
        simp at this
      · exact hP_zero_outside v hv v
    have hP0 : P = 0 := by
      ext u v
      have hvv : (P * P) v v = 0 := by rw [hP_idem]; exact hdiag0 v
      rw [Matrix.mul_apply] at hvv
      have hsq : ∀ w : V, P v w * P w v = P w v ^ 2 := fun w => by
        have hsym := congrFun (congrFun hP_symm w) v
        rw [Matrix.transpose_apply] at hsym
        rw [hsym, sq]
      simp_rw [hsq] at hvv
      have hle : P u v ^ 2 ≤ ∑ w : V, P w v ^ 2 :=
        Finset.single_le_sum (fun w _ => sq_nonneg (P w v)) (Finset.mem_univ u)
      have h0 : P u v ^ 2 = 0 := le_antisymm (hvv ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    exact hP_neq_zero hP0
  obtain ⟨y0, hy0⟩ := hSupp_ne
  have hy0_deg : q ≤ G.degree y0 := by
    rcases hf01 y0 with h | h <;> unfold deficiency at h <;> omega
  have houtside_ge2 : ∀ x ∉ Supp, G.Adj y0 x → ∃ y1 ∈ Supp, y1 ≠ y0 ∧ G.Adj y1 x := by
    intro x hx hxy0
    have hx_col0 : ∀ u : V, P u x = 0 := by
      intro u
      have hxx : P x x = 0 := by
        by_cases hxBad : x ∈ Bad
        · by_contra hne; exact hx (Finset.mem_filter.mpr ⟨hxBad, hne⟩)
        · exact hP_zero_outside x hxBad x
      have hxx' : (P * P) x x = 0 := by rw [hP_idem, hxx]
      rw [Matrix.mul_apply] at hxx'
      have hsq : ∀ w : V, P x w * P w x = P w x ^ 2 := fun w => by
        have hsym := congrFun (congrFun hP_symm w) x
        rw [Matrix.transpose_apply] at hsym
        rw [hsym, sq]
      simp_rw [hsq] at hxx'
      have hle : P u x ^ 2 ≤ ∑ w : V, P w x ^ 2 :=
        Finset.single_le_sum (fun w _ => sq_nonneg (P w x)) (Finset.mem_univ u)
      have h0 : P u x ^ 2 = 0 := le_antisymm (hxx' ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hPB0 : (P * B) y0 x = 0 := by
      rw [← hBP, Matrix.mul_apply]
      simp [hx_col0]
    rw [Matrix.mul_apply] at hPB0
    have hsum_supp : ∑ z ∈ Supp ∩ G.neighborFinset x, P y0 z = 0 := by
      rw [← hPB0]
      have hterm : ∀ z : V, P y0 z * B z x =
          if z ∈ Supp ∩ G.neighborFinset x then P y0 z else 0 := fun z => by
        by_cases hzS : z ∈ Supp
        · have hzx : z ≠ x := fun h => hx (h ▸ hzS)
          have hBzx : B z x = if G.Adj z x then 1 else 0 := by
            simp [B, BMat, hzx]
          rw [hBzx]
          by_cases hadj : G.Adj z x
          · rw [ite_eq_left hadj, ite_eq_left (Finset.mem_inter.mpr ⟨hzS,
            mem_nbr_of_adj hadj.symm⟩),
              mul_one]
          · rw [ite_eq_right hadj,
            ite_eq_right (fun h =>
              hadj (adj_of_mem_nbr (Finset.mem_inter.mp h).2).symm),
              mul_zero]
        · have hz_bad : z ∉ Bad ∨ P z z = 0 := by
            by_cases h : z ∈ Bad
            · right; by_contra hne; exact hzS (Finset.mem_filter.mpr ⟨h, hne⟩)
            · left; exact h
          have hPzy : P y0 z = 0 := by
            rcases hz_bad with hnb | hz0
            · have hsym := congrFun (congrFun hP_symm y0) z
              rw [Matrix.transpose_apply] at hsym
              rw [← hsym, hP_zero_outside z hnb y0]
            · have hzz' : (P * P) z z = 0 := by rw [hP_idem, hz0]
              rw [Matrix.mul_apply] at hzz'
              have hsq : ∀ w : V, P z w * P w z = P w z ^ 2 := fun w => by
                have hsym := congrFun (congrFun hP_symm w) z
                rw [Matrix.transpose_apply] at hsym
                rw [hsym, sq]
              simp_rw [hsq] at hzz'
              have hle : P y0 z ^ 2 ≤ ∑ w : V, P w z ^ 2 :=
                Finset.single_le_sum (fun w _ => sq_nonneg (P w z)) (Finset.mem_univ y0)
              have h0 : P y0 z ^ 2 = 0 := le_antisymm (hzz' ▸ hle) (sq_nonneg _)
              exact sq_eq_zero_iff.mp h0
          rw [hPzy, zero_mul, ite_eq_right (fun h => hzS (Finset.mem_inter.mp h).1)]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    by_contra hno
    push Not at hno
    have huniq : Supp ∩ G.neighborFinset x = {y0} := by
      ext z
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hxz⟩
        by_contra hzy0
        exact hno z hzS hzy0 hxz.symm
      · rintro rfl
        exact ⟨hy0, hxy0.symm⟩
    rw [huniq, Finset.sum_singleton] at hsum_supp
    have hy0_ne := (Finset.mem_filter.mp hy0).2
    exact hy0_ne hsum_supp
  have hdiff_le : (G.neighborFinset y0 \ Supp).card ≤ Supp.card := by
    choose g hgS hgne hgadj using fun x (hx : x ∈ G.neighborFinset y0 \ Supp) =>
      houtside_ge2 x (Finset.mem_sdiff.mp hx).2
        (adj_of_mem_nbr (Finset.mem_sdiff.mp hx).1)
    refine Finset.card_le_card_of_injOn
      (fun x => if hx : x ∈ G.neighborFinset y0 \ Supp then g x hx else y0) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      simp only [dite_eq_left hx]
      exact hgS x hx
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe] at hx1 hx2
      simp only [dite_eq_left hx1, dite_eq_left hx2] at heq
      let y1 := g x1 hx1
      have hy1_ne : y0 ≠ y1 := (hgne x1 hx1).symm
      have hcod1 : (G.neighborFinset y0 ∩ G.neighborFinset y1).card ≤ 1 :=
        (S.ext i).c4free y0 y1 hy1_ne
      have hm1 : x1 ∈ G.neighborFinset y0 ∩ G.neighborFinset y1 := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨adj_of_mem_nbr (Finset.mem_sdiff.mp hx1).1, hgadj x1 hx1⟩
      have hm2 : x2 ∈ G.neighborFinset y0 ∩ G.neighborFinset y1 := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        refine ⟨adj_of_mem_nbr (Finset.mem_sdiff.mp hx2).1, ?_⟩
        dsimp only [y1]
        rw [heq]
        exact hgadj x2 hx2
      have hcard1 : (G.neighborFinset y0 ∩ G.neighborFinset y1).card = 1 :=
        le_antisymm hcod1 (Finset.card_pos.mpr ⟨x1, hm1⟩)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      rw [ha, Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
  have hinter_le : (G.neighborFinset y0 ∩ Supp).card ≤ Supp.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset y0) Supp
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
  have hSupp_le_Bad : Supp.card ≤ Bad.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBad_sq : 2 * Bad.card ≤ Bad.card + Bad.card ^ 2 := by
    have h1 : 1 ≤ Bad.card := by
      have : 1 ≤ Supp.card := Finset.card_pos.mpr ⟨y0, hy0⟩
      omega
    nlinarith
  have hq_le : S.q i ≤ 2 * Bad.card := by change q ≤ 2 * Bad.card; omega
  nlinarith

lemma exists_nonlight_low (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ I0 : ℕ, ∀ i, I0 ≤ i → (lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ).Nonempty := by
  let M := max 7 ((2 * B.C ^ 2 + 2 * B.C ^ 3) + (2 * B.C ^ 2 + 2 * B.C ^ 3) ^ 2)
  refine ⟨M + 2, fun i hi => ?_⟩
  have hk2 : 2 ≤ S.k i := by have := S.k_ge i; omega
  have hq_gt : M < S.q i := by
    have hki : M + 2 < S.k i := by have := S.k_ge i; omega
    have hpow : S.k i < 4 ^ S.k i := Nat.lt_pow_self (by norm_num)
    change M < 4 ^ S.k i
    omega
  by_contra hEmp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
  by_cases hhigh : (highSet (S.G i) (S.q i)).Nonempty
  · have hle := lemma_7_1_high_case S B i hEmp hhigh
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hhigh
    have hle := lemma_7_1_no_high_case S B i hk2 hEmp hhigh
    omega

end Lemma7_1

section Lemma7_2

def IsZeroCodegSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → codeg G u v = 0

lemma zero_codeg_set_inter_nbr_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} (hT : IsZeroCodegSet G T)
    (v : V) : (G.neighborFinset v ∩ T).card ≤ 1 := by
  by_contra hgt
  have h2 : 1 < (G.neighborFinset v ∩ T).card := by omega
  obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht1 ht2
  have hcod := hT t1 ht1.2 t2 ht2.2 hne
  have hv_mem : v ∈ G.neighborFinset t1 ∩ G.neighborFinset t2 := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨ht1.1.symm, ht2.1.symm⟩
  have hpos : 0 < codeg G t1 t2 := Finset.card_pos.mpr ⟨v, hv_mem⟩
  omega

lemma nonlight_low_posPartners_ge (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v : Fin ((S.q i) ^ 2 + S.q i + 2)}
    (hv : v ∈ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ) :
    min B.θ (1 / 2 : ℚ) * (S.q i : ℚ) - (B.C : ℚ) ≤
      ((posPartners (S.G i) (S.q i) v).card : ℚ) := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  rw [Finset.mem_sdiff] at hv
  rcases hv with ⟨hv_low, hv_nL⟩
  have hfv_pos : 1 ≤ deficiency G q v := by
    rw [lowSet, Finset.mem_filter] at hv_low
    exact hv_low.2
  have hZ_row : ∑ w : _, ZMat G q v w = 1 := ZMat_row_sum G q (Fintype.card_fin _) v
  have hpos_sum : (1 : ℚ) - ∑ w ∈ Finset.univ.filter (fun w => ZMat G q v w ≤ 0),
      ZMat G q v w ≤ ((posPartners G q v).card : ℚ) := by
    have h1 : ∑ w ∈ posPartners G q v, ZMat G q v w ≤ ((posPartners G q v).card : ℚ) := by
      calc ∑ w ∈ posPartners G q v, ZMat G q v w
          ≤ ∑ _w ∈ posPartners G q v, (1 : ℚ) :=
            Finset.sum_le_sum fun w _ => ZMat_entry_le_one G q (B.hmax_deg i) hv_low w
        _ = ((posPartners G q v).card : ℚ) := by simp
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w => 0 < ZMat G q v w) (fun w => ZMat G q v w)
    have hnot : Finset.univ.filter (fun w => ¬ (0 < ZMat G q v w)) =
        Finset.univ.filter (fun w => ZMat G q v w ≤ 0) := by
      ext w; simp [not_lt]
    rw [hnot] at hpart
    change (∑ w ∈ posPartners G q v, ZMat G q v w) +
      (∑ w ∈ Finset.univ.filter (fun w => ZMat G q v w ≤ 0), ZMat G q v w) =
      ∑ w : _, ZMat G q v w at hpart
    rw [hZ_row] at hpart
    linarith
  have hneg_sub : ∀ T : Finset _, (∀ w ∈ T, ZMat G q v w ≤ 0) →
      -(∑ w ∈ T, ZMat G q v w) ≤
        -(∑ w ∈ Finset.univ.filter (fun w => ZMat G q v w ≤ 0), ZMat G q v w) := by
    intro T hT
    have hsub : T ⊆ Finset.univ.filter (fun w => ZMat G q v w ≤ 0) := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hT w hw⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => -ZMat G q v w) hsub
      fun w hw _ => neg_nonneg.mpr (Finset.mem_filter.mp hw).2
    simp only [Finset.sum_neg_distrib] at hle
    exact hle
  by_cases hv_hub : v ∈ hubSet G q B.θ
  · rw [hubSet, Finset.mem_filter] at hv_hub
    let T := G.neighborFinset v ∩ lowSet G q
    have hT_le : ∀ w ∈ T, ZMat G q v w ≤ -1 := fun w hw => by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, lowSet, Finset.mem_filter] at hw
      have hvw : v ≠ w := G.ne_of_adj hw.1
      rw [ZMat_offDiag G q hvw, ite_eq_left hw.1]
      have hcod : (0 : ℚ) ≤ (codeg G v w : ℚ) := Nat.cast_nonneg _
      have hsum : (2 : ℚ) ≤ (deficiency G q v : ℚ) + (deficiency G q w : ℚ) := by
        exact_mod_cast (by omega : (2 : ℤ) ≤ deficiency G q v + deficiency G q w)
      linarith
    have hT_sum : ∑ w ∈ T, ZMat G q v w ≤ -(T.card : ℚ) := by
      calc ∑ w ∈ T, ZMat G q v w
          ≤ ∑ _w ∈ T, (-1 : ℚ) := Finset.sum_le_sum hT_le
        _ = -(T.card : ℚ) := by simp
    have hT_nonpos : ∀ w ∈ T, ZMat G q v w ≤ 0 := fun w hw => by linarith [hT_le w hw]
    have hle1 := hneg_sub T hT_nonpos
    have hmin : min B.θ (1 / 2 : ℚ) ≤ B.θ := min_le_left _ _
    have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have hq_min : min B.θ (1 / 2 : ℚ) * (q : ℚ) ≤ B.θ * (q : ℚ) :=
      mul_le_mul_of_nonneg_right hmin hq0
    linarith [hv_hub.2]
  · by_cases hfv2 : 2 ≤ deficiency G q v
    · let T := insert v (G.neighborFinset v \ highSet G q)
      have hv_not_mem : v ∉ G.neighborFinset v \ highSet G q := fun h =>
        G.loopless.irrefl v (adj_of_mem_nbr (Finset.mem_sdiff.mp h).1)
      have hT_nonpos : ∀ w ∈ T, ZMat G q v w ≤ 0 := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · rw [ZMat_diag]
          have h1 : (2 : ℚ) ≤ (deficiency G q w : ℚ) := by exact_mod_cast hfv2
          nlinarith
        · rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, highSet, Finset.mem_filter] at hw
          have hvw : v ≠ w := G.ne_of_adj hw.1
          rw [ZMat_offDiag G q hvw, ite_eq_left hw.1]
          have hfw : (0 : ℚ) ≤ (deficiency G q w : ℚ) := by
            exact_mod_cast (by by_contra hlt; exact hw.2 ⟨Finset.mem_univ w, by omega⟩ :
              (0 : ℤ) ≤ deficiency G q w)
          have hfvq : (2 : ℚ) ≤ (deficiency G q v : ℚ) := by exact_mod_cast hfv2
          have hcod : (0 : ℚ) ≤ (codeg G v w : ℚ) := Nat.cast_nonneg _
          linarith
      have hT_sum : ∑ w ∈ T, ZMat G q v w ≤ -(q : ℚ) + (B.C : ℚ) := by
        rw [Finset.sum_insert hv_not_mem, ZMat_diag]
        have hnbr_le : ∑ w ∈ G.neighborFinset v \ highSet G q, ZMat G q v w ≤
            -((G.neighborFinset v \ highSet G q).card : ℚ) := by
          calc ∑ w ∈ G.neighborFinset v \ highSet G q, ZMat G q v w
              ≤ ∑ _w ∈ G.neighborFinset v \ highSet G q, (-1 : ℚ) := by
                refine Finset.sum_le_sum fun w hw => ?_
                rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, highSet, Finset.mem_filter]
                  at hw
                have hvw : v ≠ w := G.ne_of_adj hw.1
                rw [ZMat_offDiag G q hvw, ite_eq_left hw.1]
                have hfw : (0 : ℚ) ≤ (deficiency G q w : ℚ) := by
                  exact_mod_cast (by by_contra hlt; exact hw.2 ⟨Finset.mem_univ w, by omega⟩ :
                    (0 : ℤ) ≤ deficiency G q w)
                have hfvq : (2 : ℚ) ≤ (deficiency G q v : ℚ) := by exact_mod_cast hfv2
                have hcod : (0 : ℚ) ≤ (codeg G v w : ℚ) := Nat.cast_nonneg _
                linarith
            _ = -((G.neighborFinset v \ highSet G q).card : ℚ) := by simp
            _ = _ := by simp
        have hcard_ge : (q : ℤ) + 1 - deficiency G q v - (B.C : ℤ) ≤
            ((G.neighborFinset v \ highSet G q).card : ℤ) := by
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (highSet G q)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
          have hinter : (G.neighborFinset v ∩ highSet G q).card ≤ B.C :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (B.hhigh_card i)
          unfold deficiency
          omega
        have hcard_q : (q : ℚ) + 1 - (deficiency G q v : ℚ) - (B.C : ℚ) ≤
            ((G.neighborFinset v \ highSet G q).card : ℚ) := by exact_mod_cast hcard_ge
        have hfvq : (2 : ℚ) ≤ (deficiency G q v : ℚ) := by exact_mod_cast hfv2
        nlinarith
      have hle1 := hneg_sub T hT_nonpos
      have hmin : min B.θ (1 / 2 : ℚ) ≤ 1 / 2 := min_le_right _ _
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
      have hq_min : min B.θ (1 / 2 : ℚ) * (q : ℚ) ≤ (1 / 2 : ℚ) * (q : ℚ) :=
        mul_le_mul_of_nonneg_right hmin hq0
      linarith
    · have hfv1 : deficiency G q v = 1 := by omega
      have hlt_hub : ((G.neighborFinset v ∩ lowSet G q).card : ℚ) < B.θ * (q : ℚ) := by
        by_contra hge
        exact hv_hub (Finset.mem_filter.mpr ⟨hv_low, not_lt.mp hge⟩)
      have htri_ge : q ≤ 2 * triRegDeg G q v := by
        by_contra hlt
        exact hv_nL (Finset.mem_filter.mpr ⟨hv_low, hlt_hub, hfv1, not_le.mp hlt⟩)
      let T := (G.neighborFinset v ∩ regSet G q).filter fun x =>
        ∃ w, G.Adj v w ∧ G.Adj x w
      have hT_card : T.card = triRegDeg G q v := by
        unfold triRegDeg
        simp only [T]
        congr 1
        ext x
        simp [Finset.mem_filter]
      have hT_eq : ∀ x ∈ T, ZMat G q v x = -1 := fun x hx => by
        rw [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          regSet, Finset.mem_filter] at hx
        rcases hx with ⟨⟨hvx, _, hfx⟩, w, hvw, hxw⟩
        have hne : v ≠ x := G.ne_of_adj hvx
        have hcod_pos : 0 < codeg G v x := by
          refine Finset.card_pos.mpr ⟨w, ?_⟩
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨hvw, hxw⟩
        have hcod1 : codeg G v x = 1 := le_antisymm ((S.ext i).c4free v x hne) hcod_pos
        rw [ZMat_offDiag G q hne, ite_eq_left hvx, hcod1, hfv1, hfx]
        norm_num
      have hT_sum : ∑ x ∈ T, ZMat G q v x = -(T.card : ℚ) := by
        rw [Finset.sum_congr rfl hT_eq, Finset.sum_const, nsmul_eq_mul]
        ring
      have hT_nonpos : ∀ x ∈ T, ZMat G q v x ≤ 0 := fun x hx => by rw [hT_eq x hx]; norm_num
      have hle1 := hneg_sub T hT_nonpos
      have htri_q : (q : ℚ) / 2 ≤ (T.card : ℚ) := by
        rw [hT_card]
        have : (q : ℚ) ≤ 2 * (triRegDeg G q v : ℚ) := by exact_mod_cast htri_ge
        linarith
      have hmin : min B.θ (1 / 2 : ℚ) ≤ 1 / 2 := min_le_right _ _
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
      have hq_min : min B.θ (1 / 2 : ℚ) * (q : ℚ) ≤ (1 / 2 : ℚ) * (q : ℚ) :=
        mul_le_mul_of_nonneg_right hmin hq0
      have hC0 : (0 : ℚ) ≤ (B.C : ℚ) := Nat.cast_nonneg _
      linarith

lemma nonlight_low_M_neighbors_ge (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    {v : Fin ((S.q i) ^ 2 + S.q i + 2)}
    (hv : v ∈ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ) :
    min B.θ (1 / 2 : ℚ) * (S.q i : ℚ) - 3 * (B.C : ℚ) ≤
      (((lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ).filter
        fun w => w ≠ v ∧ codeg (S.G i) v w = 0).card : ℚ) := by
  let G := S.G i
  let q := S.q i
  let L := lightSet G q B.θ
  let NL := lowSet G q \ L
  have hv_low : v ∈ lowSet G q := (Finset.mem_sdiff.mp hv).1
  have hsub : posPartners G q v ∩ NL ⊆ NL.filter fun w => w ≠ v ∧ codeg G v w = 0 := by
    intro w hw
    rw [Finset.mem_inter] at hw
    have hw_low : w ∈ lowSet G q := (Finset.mem_sdiff.mp hw.2).1
    obtain ⟨hvw, _, hcod⟩ := ZMat_posPartner_of_low G q hv_low hw_low hw.1
    exact Finset.mem_filter.mpr ⟨hw.2, hvw.symm, hcod⟩
  have hpart : posPartners G q v ⊆
      (posPartners G q v ∩ (regSet G q ∪ L)) ∪ (posPartners G q v ∩ highSet G q) ∪
        (posPartners G q v ∩ NL) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, NL]
    by_cases hw_low : w ∈ lowSet G q
    · by_cases hwL : w ∈ L
      · exact Or.inl (Or.inl ⟨hw, Or.inr hwL⟩)
      · exact Or.inr ⟨hw, hw_low, hwL⟩
    · by_cases hw_high : w ∈ highSet G q
      · exact Or.inl (Or.inr ⟨hw, hw_high⟩)
      · have hw_reg : w ∈ regSet G q := by
          rw [lowSet, Finset.mem_filter] at hw_low
          rw [highSet, Finset.mem_filter] at hw_high
          rw [regSet, Finset.mem_filter]
          have h1 : deficiency G q w ≤ 0 := by
            by_contra hgt; exact hw_low ⟨Finset.mem_univ w, lt_of_not_ge hgt⟩
          have h2 : 0 ≤ deficiency G q w := by
            by_contra hlt; exact hw_high ⟨Finset.mem_univ w, lt_of_not_ge hlt⟩
          exact ⟨Finset.mem_univ w, le_antisymm h1 h2⟩
        exact Or.inl (Or.inl ⟨hw, Or.inl hw_reg⟩)
  have hcard_le : (posPartners G q v).card ≤
      2 * B.C + (posPartners G q v ∩ NL).card := by
    have h1 := Finset.card_le_card hpart
    have h2 := le_trans h1 (Finset.card_union_le
      ((posPartners G q v ∩ (regSet G q ∪ L)) ∪ (posPartners G q v ∩ highSet G q))
      (posPartners G q v ∩ NL))
    have h3 := Nat.add_le_add_right
      (Finset.card_union_le (posPartners G q v ∩ (regSet G q ∪ L))
        (posPartners G q v ∩ highSet G q))
      (posPartners G q v ∩ NL).card
    have hc1 : (posPartners G q v ∩ (regSet G q ∪ L)).card ≤ B.C := B.hprop i v hv_low
    have hc2 : (posPartners G q v ∩ highSet G q).card ≤ B.C :=
      le_trans (Finset.card_le_card (Finset.inter_subset_right (s₁ := posPartners G q v)))
        (B.hhigh_card i)
    omega
  have hpos_ge := nonlight_low_posPartners_ge S B i hv
  have hle_filt : (posPartners G q v ∩ NL).card ≤
      (NL.filter fun w => w ≠ v ∧ codeg G v w = 0).card := Finset.card_le_card hsub
  have hq1 : ((posPartners G q v).card : ℚ) ≤
      2 * (B.C : ℚ) + ((NL.filter fun w => w ≠ v ∧ codeg G v w = 0).card : ℚ) := by
    exact_mod_cast le_trans hcard_le (Nat.add_le_add_left hle_filt _)
  linarith

lemma exists_large_zero_codeg_clique (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ (c : ℚ) (I0 : ℕ), 0 < c ∧ ∀ i, I0 ≤ i →
      ∃ T0 : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T0 ⊆ lowSet (S.G i) (S.q i) ∧ IsZeroCodegSet (S.G i) T0 ∧
          c * (S.q i : ℚ) ≤ (T0.card : ℚ) := by
  let c1 : ℚ := min B.θ (1 / 2 : ℚ)
  have hc1_pos : 0 < c1 := lt_min B.hθ_pos (by norm_num)
  let c2 : ℚ := c1 / 2
  have hc2_pos : 0 < c2 := by positivity
  let c3 : ℚ := c2 ^ 2 / 4
  have hc3_pos : 0 < c3 := by positivity
  let Kcom : ℕ := B.K0 ^ 2 + 2 * B.C * B.K0 + 14 * B.C + 6
  let c4 : ℚ := c3 / 6
  have hc4_pos : 0 < c4 := by positivity
  let denom : ℚ := (9 * (Kcom : ℚ) / (2 * c4) + 3)
  have hdenom_pos : 0 < denom := by positivity
  let c5 : ℚ := c4 ^ 2 / denom
  have hc5_pos : 0 < c5 := by positivity
  obtain ⟨I_nl, hI_nl⟩ := exists_nonlight_low S B
  -- Choose I0 large enough so that:
  -- 1) I_nl ≤ i
  -- 2) 3 * B.C ≤ (c1 / 2) * q  (so NL neighbors ≥ c2 * q)
  -- 3) B.C ≤ q  (so |S| ≤ 2q + C ≤ 3q)
  -- 4) 1 / (c2 * q) ≤ 1/2  (for (d_M - 1))
  -- Wait: let's just pick I0 big enough in terms of `c1, B.C, Kcom`!
  let M : ℕ := Nat.ceil (6 * (B.C : ℚ) / c1) + B.C + 10
  refine ⟨c5, max I_nl (M + 1), hc5_pos, fun i hi => ?_⟩
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let NL := Low \ lightSet G q B.θ
  have hq_gt : M < q := by
    have hki : M + 1 < S.k i := by have := S.k_ge i; omega
    have hpow : S.k i < 4 ^ S.k i := Nat.lt_pow_self (by norm_num)
    change M < 4 ^ S.k i
    omega
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have h3C_le : 3 * (B.C : ℚ) ≤ c2 * (q : ℚ) := by
    have hM : 6 * (B.C : ℚ) / c1 ≤ (M : ℚ) := by
      calc 6 * (B.C : ℚ) / c1 ≤ (Nat.ceil (6 * (B.C : ℚ) / c1) : ℚ) := Nat.le_ceil _
        _ ≤ (M : ℚ) := by exact_mod_cast (by omega : Nat.ceil (6 * (B.C : ℚ) / c1) ≤ M)
    have hMq : (M : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_of_lt hq_gt
    have h6 : 6 * (B.C : ℚ) / c1 ≤ (q : ℚ) := le_trans hM hMq
    have hmul := mul_le_mul_of_nonneg_left h6 hc1_pos.le
    rw [mul_div_cancel₀ _ hc1_pos.ne'] at hmul
    dsimp only [c2]
    linarith
  have hLow_card : (Low.card : ℚ) ≤ 3 * (q : ℚ) := by
    have h1 : Low.card ≤ Fpos G q := pk_lowSet_card_le_Fpos G q
    have h2 : Fpos G q ≤ 2 * q + B.C := B.hFpos_le i
    have h3 : B.C ≤ q := by omega
    exact_mod_cast (by omega : Low.card ≤ 3 * q)
  obtain ⟨v0, hv0⟩ := hI_nl i (le_trans (le_max_left _ _) hi)
  let N0 := NL.filter fun w => w ≠ v0 ∧ codeg G v0 w = 0
  have hN0_card : c2 * (q : ℚ) ≤ (N0.card : ℚ) := by
    have h := nonlight_low_M_neighbors_ge S B i hv0
    dsimp only [N0, NL, Low, G, q, c1, c2] at *
    linarith
  -- Every w ∈ N0 has ≥ c2 * q M-neighbors in NL ⊆ Low
  -- Define M-degree on Low: dM(x) = |(Low.filter fun y => y ≠ x ∧ codeg G x y = 0)|
  let dM : _ → ℕ := fun x => (Low.filter fun y => y ≠ x ∧ codeg G x y = 0).card
  have hdM_ge : ∀ x ∈ N0, c2 * (q : ℚ) ≤ (dM x : ℚ) := by
    intro x hx
    have hxNL : x ∈ NL := (Finset.mem_filter.mp hx).1
    have h1 := nonlight_low_M_neighbors_ge S B i hxNL
    have hsub : NL.filter (fun y => y ≠ x ∧ codeg G x y = 0) ⊆
        Low.filter (fun y => y ≠ x ∧ codeg G x y = 0) :=
      Finset.filter_subset_filter _ (Finset.sdiff_subset)
    have hle : ((NL.filter (fun y => y ≠ x ∧ codeg G x y = 0)).card : ℚ) ≤ (dM x : ℚ) :=
      by exact_mod_cast Finset.card_le_card hsub
    dsimp only [dM, NL, Low, G, q, c1, c2] at *
    linarith
  have hsum_dM : c2 ^ 2 * (q : ℚ) ^ 2 ≤ ∑ x ∈ Low, (dM x : ℚ) := by
    have hN0_sub : N0 ⊆ Low := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
    calc c2 ^ 2 * (q : ℚ) ^ 2
        = (c2 * (q : ℚ)) * (c2 * (q : ℚ)) := by ring
      _ ≤ (N0.card : ℚ) * (c2 * (q : ℚ)) := by gcongr
      _ = ∑ _x ∈ N0, (c2 * (q : ℚ)) := by simp [mul_comm]
      _ ≤ ∑ x ∈ N0, (dM x : ℚ) := Finset.sum_le_sum hdM_ge
      _ ≤ ∑ x ∈ Low, (dM x : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hN0_sub fun x _ _ => Nat.cast_nonneg _
  -- Let LowBig = Low.filter (fun x => c4 * q ≤ dM x)
  let LowBig := Low.filter fun x => c4 * (q : ℚ) ≤ (dM x : ℚ)
  have hsum_big : c3 * (q : ℚ) ^ 2 ≤ ∑ x ∈ LowBig, (dM x : ℚ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not Low
      (fun x => c4 * (q : ℚ) ≤ (dM x : ℚ)) (fun x => (dM x : ℚ))
    have hsmall : ∑ x ∈ Low.filter (fun x => ¬ (c4 * (q : ℚ) ≤ (dM x : ℚ))), (dM x : ℚ) ≤
        (3 * (q : ℚ)) * (c4 * (q : ℚ)) := by
      calc ∑ x ∈ Low.filter (fun x => ¬ (c4 * (q : ℚ) ≤ (dM x : ℚ))), (dM x : ℚ)
          ≤ ∑ _x ∈ Low.filter (fun x => ¬ (c4 * (q : ℚ) ≤ (dM x : ℚ))), (c4 * (q : ℚ)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact le_of_not_ge (Finset.mem_filter.mp hx).2
        _ ≤ ((Low.card : ℚ)) * (c4 * (q : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact Finset.filter_subset _ _
        _ ≤ (3 * (q : ℚ)) * (c4 * (q : ℚ)) := by gcongr
    have h34 : c3 * (q : ℚ) ^ 2 ≤ c2 ^ 2 * (q : ℚ) ^ 2 - 3 * c4 * (q : ℚ) ^ 2 := by
      have hq2 : 0 ≤ c2 ^ 2 * (q : ℚ) ^ 2 := by positivity
      dsimp only [c3, c4]; linarith
    linarith
  have hLowBig_card : (c3 / 3) * (q : ℚ) ≤ (LowBig.card : ℚ) := by
    have hdM_le_Low : ∀ x ∈ LowBig, (dM x : ℚ) ≤ 3 * (q : ℚ) := fun x _ => by
      have hsub : Low.filter (fun y => y ≠ x ∧ codeg G x y = 0) ⊆ Low := Finset.filter_subset _ _
      have hle : (dM x : ℚ) ≤ (Low.card : ℚ) := by exact_mod_cast Finset.card_le_card hsub
      exact le_trans hle hLow_card
    have h1 : ∑ x ∈ LowBig, (dM x : ℚ) ≤ (LowBig.card : ℚ) * (3 * (q : ℚ)) := by
      calc ∑ x ∈ LowBig, (dM x : ℚ)
          ≤ ∑ _x ∈ LowBig, (3 * (q : ℚ)) := Finset.sum_le_sum hdM_le_Low
        _ = (LowBig.card : ℚ) * (3 * (q : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : c3 * (q : ℚ) ^ 2 ≤ (LowBig.card : ℚ) * (3 * (q : ℚ)) := le_trans hsum_big h1
    nlinarith
  have hLowBig_ne : LowBig.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    rw [hEmp, Finset.card_empty, Nat.cast_zero] at hLowBig_card
    have hpos : 0 < (c3 / 3) * (q : ℚ) := by positivity
    linarith
  -- Count ordered induced 2-paths: ∑ x ∈ Low, #{(u, w) ∈ N_M(x)^2 : u ≠ w ∧ codeg u w > 0}
  -- ≤ ∑ (u, w) ∈ Low ×ˢ Low with u ≠ w ∧ codeg u w > 0, Kcom ≤ |Low|^2 * Kcom ≤ 9 * q^2 * Kcom
  let missCount : _ → ℕ := fun x =>
    let Nx := Low.filter fun y => y ≠ x ∧ codeg G x y = 0
    (Nx ×ˢ Nx |>.filter fun p => p.1 ≠ p.2 ∧ 0 < codeg G p.1 p.2).card
  have hsum_miss : ∑ x ∈ LowBig, (missCount x : ℚ) ≤ 9 * (Kcom : ℚ) * (q : ℚ) ^ 2 := by
    let BadPairs := (Low ×ˢ Low).filter fun p => p.1 ≠ p.2 ∧ 0 < codeg G p.1 p.2
    have hswap : ∑ x ∈ Low, missCount x ≤
        ∑ p ∈ BadPairs, (Low.filter fun x =>
          x ≠ p.1 ∧ x ≠ p.2 ∧ codeg G p.1 x = 0 ∧ codeg G p.2 x = 0).card := by
      have heq1 : ∑ x ∈ Low, missCount x =
          ∑ x ∈ Low, ∑ p ∈ BadPairs,
            if x ≠ p.1 ∧ x ≠ p.2 ∧ codeg G p.1 x = 0 ∧ codeg G p.2 x = 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [missCount]
        have hL1 : ((Low.filter fun y => y ≠ x ∧ codeg G x y = 0) ×ˢ
            (Low.filter fun y => y ≠ x ∧ codeg G x y = 0)).filter
              (fun p => p.1 ≠ p.2 ∧ 0 < codeg G p.1 p.2) =
            BadPairs.filter (fun p =>
              x ≠ p.1 ∧ x ≠ p.2 ∧ codeg G p.1 x = 0 ∧ codeg G p.2 x = 0) := by
          ext p
          simp only [BadPairs, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨hp1, hp1x, hc1⟩, ⟨hp2, hp2x, hc2⟩⟩, h12, hcod⟩
            exact ⟨⟨⟨hp1, hp2⟩, h12, hcod⟩, hp1x.symm, hp2x.symm,
              by rw [codeg_comm]; exact hc1, by rw [codeg_comm]; exact hc2⟩
          · rintro ⟨⟨⟨hp1, hp2⟩, h12, hcod⟩, hx1, hx2, hc1, hc2⟩
            exact ⟨⟨⟨hp1, hx1.symm, by rw [codeg_comm]; exact hc1⟩,
              ⟨hp2, hx2.symm, by rw [codeg_comm]; exact hc2⟩⟩, h12, hcod⟩
        rw [hL1, Finset.card_filter]
      rw [heq1, Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.card_filter]
    have hcom_le : ∀ p ∈ BadPairs,
        (Low.filter fun x => x ≠ p.1 ∧ x ≠ p.2 ∧ codeg G p.1 x = 0 ∧ codeg G p.2 x = 0).card ≤
          Kcom := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact common_M_neighbors_le S B i hp.1.1 hp.1.2 hp.2.1 hp.2.2
    have hBad_card : BadPairs.card ≤ Low.card * Low.card := by
      calc BadPairs.card ≤ (Low ×ˢ Low).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Low.card * Low.card := Finset.card_product Low Low
    have hnat : ∑ x ∈ LowBig, missCount x ≤ Low.card * Low.card * Kcom := by
      calc ∑ x ∈ LowBig, missCount x
          ≤ ∑ x ∈ Low, missCount x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ ∑ p ∈ BadPairs, (Low.filter fun x =>
              x ≠ p.1 ∧ x ≠ p.2 ∧ codeg G p.1 x = 0 ∧ codeg G p.2 x = 0).card := hswap
        _ ≤ ∑ _p ∈ BadPairs, Kcom := Finset.sum_le_sum hcom_le
        _ = BadPairs.card * Kcom := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Low.card * Low.card * Kcom := by gcongr
    have hq_nat : ∑ x ∈ LowBig, (missCount x : ℚ) ≤
        (Low.card : ℚ) * (Low.card : ℚ) * (Kcom : ℚ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hsq_le : (Low.card : ℚ) * (Low.card : ℚ) ≤ (3 * (q : ℚ)) * (3 * (q : ℚ)) := by
      have h0 : (0 : ℚ) ≤ (Low.card : ℚ) := Nat.cast_nonneg _
      exact mul_self_le_mul_self h0 hLow_card
    have hK0 : (0 : ℚ) ≤ (Kcom : ℚ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hsq_le hK0
    linarith
  -- By pigeonhole, there is x ∈ LowBig with missCount x ≤ (9 * Kcom * q^2) / LowBig.card
  have hpig : ∃ x ∈ LowBig, (missCount x : ℚ) ≤
    9 * (Kcom : ℚ) * (q : ℚ) ^ 2 / (LowBig.card : ℚ) := by
    by_contra hno
    push Not at hno
    have hgt : 9 * (Kcom : ℚ) * (q : ℚ) ^ 2 < ∑ x ∈ LowBig, (missCount x : ℚ) := by
      have hpos_card : (0 : ℚ) < (LowBig.card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr hLowBig_ne
      calc 9 * (Kcom : ℚ) * (q : ℚ) ^ 2
          = ∑ _x ∈ LowBig, (9 * (Kcom : ℚ) * (q : ℚ) ^ 2 / (LowBig.card : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos_card.ne']
        _ < ∑ x ∈ LowBig, (missCount x : ℚ) := Finset.sum_lt_sum_of_nonempty hLowBig_ne hno
    linarith
  obtain ⟨x0, hx0_mem, hx0_miss⟩ := hpig
  let Nx0 := Low.filter fun y => y ≠ x0 ∧ codeg G x0 y = 0
  have hNx0_card : c4 * (q : ℚ) ≤ (Nx0.card : ℚ) := (Finset.mem_filter.mp hx0_mem).2
  have hx0_miss_le : (missCount x0 : ℚ) ≤ (9 * (Kcom : ℚ) / (2 * c4)) * (q : ℚ) := by
    have h1 : (c3 / 3) * (q : ℚ) ≤ (LowBig.card : ℚ) := hLowBig_card
    have hc3_eq : c3 / 3 = 2 * c4 := by dsimp only [c4]; ring
    rw [hc3_eq] at h1
    have hdiv : 9 * (Kcom : ℚ) * (q : ℚ) ^ 2 / (LowBig.card : ℚ) ≤
        9 * (Kcom : ℚ) * (q : ℚ) ^ 2 / ((2 * c4) * (q : ℚ)) := by
      gcongr
    have heq : 9 * (Kcom : ℚ) * (q : ℚ) ^ 2 / ((2 * c4) * (q : ℚ)) =
        (9 * (Kcom : ℚ) / (2 * c4)) * (q : ℚ) := by
      field_simp
    linarith
  -- Apply `caro_wei` to the complement of M on Nx0: H_adj u v := u ≠ v ∧ 0 < codeg G u.1 v.1
  let H : SimpleGraph {y // y ∈ Nx0} :=
    { Adj := fun u v => u ≠ v ∧ 0 < codeg G u.1 v.1
      symm := ⟨by rintro u v ⟨hne, hcod⟩; exact ⟨hne.symm, by rw [codeg_comm]; exact hcod⟩⟩
      loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩ }
  have hH_deg_sum : ∑ u : {y // y ∈ Nx0}, ((H.degree u : ℚ) + 1) ≤
      (9 * (Kcom : ℚ) / (2 * c4) + 3) * (q : ℚ) := by
    have hhand : ∑ u : {y // y ∈ Nx0}, H.degree u = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    have h2e : 2 * H.edgeFinset.card = missCount x0 := by
      rw [← hhand]
      have h1 : ∀ u : {y // y ∈ Nx0}, H.degree u =
          (Nx0.filter fun v => u.1 ≠ v ∧ 0 < codeg G u.1 v).card := fun u => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_filter.mpr ⟨v.2, fun h => hv.1 (Subtype.ext h), hv.2⟩
        · intro v1 _ v2 _ h; exact Subtype.ext h
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hv.2.1 (congrArg Subtype.val h), hv.2.2⟩
      simp_rw [h1]
      rw [Finset.sum_coe_sort Nx0 (fun y => (Nx0.filter fun v => y ≠ v ∧ 0 < codeg G y v).card)]
      dsimp only [missCount]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
    have hNx0_le : (Nx0.card : ℚ) ≤ 3 * (q : ℚ) := by
      have hsub : Nx0 ⊆ Low := Finset.filter_subset _ _
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hLow_card
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, ← Nat.cast_sum, hhand, h2e]
    linarith
  obtain ⟨I, hI_ind, hI_cw⟩ := caro_wei H
  have hI_card : c5 * (q : ℚ) ≤ (I.card : ℚ) := by
    have hcard_eq : (Fintype.card {y // y ∈ Nx0} : ℚ) = (Nx0.card : ℚ) := by
      rw [Fintype.card_coe]
    rw [hcard_eq] at hI_cw
    have hsq : c4 ^ 2 * (q : ℚ) ^ 2 ≤ (Nx0.card : ℚ) ^ 2 := by
      have h0 : (0 : ℚ) ≤ c4 * (q : ℚ) := mul_nonneg hc4_pos.le (Nat.cast_nonneg _)
      have hmul := mul_self_le_mul_self h0 hNx0_card
      linarith [show c4 ^ 2 * (q : ℚ) ^ 2 = (c4 * (q : ℚ)) * (c4 * (q : ℚ)) by ring,
        show (Nx0.card : ℚ) ^ 2 = (Nx0.card : ℚ) * (Nx0.card : ℚ) by ring]
    have hprod : c4 ^ 2 * (q : ℚ) ^ 2 ≤ (I.card : ℚ) * (denom * (q : ℚ)) := by
      calc c4 ^ 2 * (q : ℚ) ^ 2 ≤ (Nx0.card : ℚ) ^ 2 := hsq
        _ ≤ (I.card : ℚ) * ∑ u : {y // y ∈ Nx0}, ((H.degree u : ℚ) + 1) := hI_cw
        _ ≤ (I.card : ℚ) * (denom * (q : ℚ)) := by
            gcongr
    have hdiv : c5 * (q : ℚ) ≤ (I.card : ℚ) := by
      have h1 : (c4 ^ 2 / denom) * (q : ℚ) * (denom * (q : ℚ)) = c4 ^ 2 * (q : ℚ) ^ 2 := by
        field_simp
      nlinarith
    exact hdiv
  let T0 := I.image Subtype.val
  refine ⟨T0, ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨u, _, rfl⟩ := hy
    exact (Finset.mem_filter.mp u.2).1
  · intro u hu v hv huv
    rw [Finset.mem_image] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hne : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    have hnad := hI_ind hu' hv' hne
    by_contra hpos
    exact hnad ⟨hne, Nat.pos_of_ne_zero hpos⟩
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective]

lemma exists_maximal_packing_set (S : AssumedSeq) (B : BoundedStructure S) :
    ∃ (c : ℚ) (K : ℕ) (I0 : ℕ), 0 < c ∧ ∀ i, I0 ≤ i →
      ∃ T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2)),
        T ⊆ lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) B.θ ∧
        IsZeroCodegSet (S.G i) T ∧
        c * (S.q i : ℚ) ≤ (T.card : ℚ) ∧
        (∀ w ∈ lowSet (S.G i) (S.q i) \ T,
          (T.filter fun t => codeg (S.G i) w t = 0).card ≤ K) := by
  obtain ⟨c, I_cl, hc_pos, hcl⟩ := exists_large_zero_codeg_clique S B
  let Kcom : ℕ := B.K0 ^ 2 + 2 * B.C * B.K0 + 14 * B.C + 6
  let M : ℕ := Nat.ceil (((B.C : ℚ) + 2) / c) + 2
  refine ⟨c, Kcom, max I_cl (M + 1), hc_pos, fun i hi => ?_⟩
  let G := S.G i
  let q := S.q i
  let Low := lowSet G q
  let L := lightSet G q B.θ
  obtain ⟨T0, hT0_sub, hT0_zc, hT0_card⟩ := hcl i (le_trans (le_max_left _ _) hi)
  let Cands := @Finset.filter _ (fun T => T0 ⊆ T ∧ IsZeroCodegSet G T)
    (Classical.decPred _) Low.powerset
  have hCands_ne : Cands.Nonempty := by
    refine ⟨T0, ?_⟩
    simp only [Cands, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT0_sub, Finset.Subset.refl _, hT0_zc⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
  simp only [Cands, Finset.mem_filter, Finset.mem_powerset] at hT_mem
  rcases hT_mem with ⟨hT_sub, hT0_T, hT_zc⟩
  have hq_gt : M < q := by
    have hki : M + 1 < S.k i := by have := S.k_ge i; omega
    have hpow : S.k i < 4 ^ S.k i := Nat.lt_pow_self (by norm_num)
    change M < 4 ^ S.k i
    omega
  have hT_card_ge : c * (q : ℚ) ≤ (T.card : ℚ) :=
    le_trans hT0_card (by exact_mod_cast Finset.card_le_card hT0_T)
  have hT_gt_C : B.C + 1 < T.card := by
    have hM : ((B.C : ℚ) + 2) / c ≤ (M : ℚ) := by
      calc ((B.C : ℚ) + 2) / c ≤ (Nat.ceil (((B.C : ℚ) + 2) / c) : ℚ) := Nat.le_ceil _
        _ ≤ (M : ℚ) := by exact_mod_cast (by omega : Nat.ceil (((B.C : ℚ) + 2) / c) ≤ M)
    have hMq : (M : ℚ) < (q : ℚ) := by exact_mod_cast hq_gt
    have h1 : ((B.C : ℚ) + 2) < c * (q : ℚ) := by
      have := mul_lt_mul_of_pos_left (lt_of_le_of_lt hM hMq) hc_pos
      rw [mul_div_cancel₀ _ hc_pos.ne'] at this
      exact this
    have h2 : ((B.C : ℚ) + 2) < (T.card : ℚ) := lt_of_lt_of_le h1 hT_card_ge
    exact_mod_cast (by linarith : ((B.C : ℚ) + 1) < (T.card : ℚ))
  have hT_nl : T ⊆ Low \ L := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨hT_sub ht, fun htL => ?_⟩
    have hle := B.hlight_zero_low i t htL
    have hsub_t : T.erase t ⊆ Low.filter fun w => w ≠ t ∧ codeg G t w = 0 := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact Finset.mem_filter.mpr ⟨hT_sub hw.2, hw.1, hT_zc t ht w hw.2 hw.1.symm⟩
    have hcard_er : (T.erase t).card ≤ B.C := le_trans (Finset.card_le_card hsub_t) hle
    rw [Finset.card_erase_of_mem ht] at hcard_er
    omega
  refine ⟨T, hT_nl, hT_zc, hT_card_ge, fun w hw => ?_⟩
  rw [Finset.mem_sdiff] at hw
  have hpos_t : ∃ t ∈ T, 0 < codeg G w t := by
    by_contra hno
    push Not at hno
    have hnew_mem : insert w T ∈ Cands := by
      simp only [Cands, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hw.1, hT_sub⟩,
        Finset.Subset.trans hT0_T (Finset.subset_insert w T), ?_⟩
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact Nat.eq_zero_of_le_zero (hno v hv)
      · rw [codeg_comm]; exact Nat.eq_zero_of_le_zero (hno u hu)
      · exact hT_zc u hu v hv huv
    have hle := hT_max (insert w T) hnew_mem
    rw [Finset.card_insert_of_notMem hw.2] at hle
    omega
  obtain ⟨t, ht, hcod_wt⟩ := hpos_t
  have hwt : w ≠ t := fun h => hw.2 (h ▸ ht)
  have hsub_com : T.filter (fun u => codeg G w u = 0) ⊆
      Low.filter fun u => u ≠ w ∧ u ≠ t ∧ codeg G w u = 0 ∧ codeg G t u = 0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have huw : u ≠ w := fun h => hw.2 (h ▸ hu.1)
    have hut : u ≠ t := by
      rintro rfl
      omega
    exact Finset.mem_filter.mpr ⟨hT_sub hu.1, huw, hut, hu.2, hT_zc t ht u hu.1 hut.symm⟩
  exact le_trans (Finset.card_le_card hsub_com)
    (common_M_neighbors_le S B i hw.1 (hT_sub ht) hwt hcod_wt)

section NeighborhoodReplace

def replaceNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (U : Finset V) (hvU : v ∉ U) : SimpleGraph V where
  Adj x y := if x = v then y ∈ U else if y = v then x ∈ U else G.Adj x y
  symm := ⟨fun x y h => by
    by_cases hxv : x = v
    · by_cases hyv : y = v
      · simp only [ite_eq_left hxv] at h; exact absurd (hyv ▸ h) hvU
      · simp only [ite_eq_left hxv] at h; simp only [ite_eq_right hyv, ite_eq_left hxv]; exact h
    · by_cases hyv : y = v
      · simp only [ite_eq_right hxv, ite_eq_left hyv] at h; simp only [ite_eq_left hyv]; exact h
      · simp only [ite_eq_right hxv, ite_eq_right hyv] at h ⊢; exact h.symm⟩
  loopless := ⟨fun x h => by
    by_cases hxv : x = v
    · simp only [ite_eq_left hxv] at h; exact hvU (hxv ▸ h)
    · simp only [ite_eq_right hxv] at h; exact G.loopless.irrefl x h⟩

lemma replaceNbrs_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (U : Finset V) (hvU : v ∉ U) (x y : V) :
    (replaceNbrs G v U hvU).Adj x y ↔
      if x = v then y ∈ U else if y = v then x ∈ U else G.Adj x y := by rfl

instance replaceNbrs_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) (hvU : v ∉ U) :
    DecidableRel (replaceNbrs G v U hvU).Adj := fun x y => by
  rw [replaceNbrs_adj]
  infer_instance

lemma replaceNbrs_c4free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (v : V) (U : Finset V) (hvU : v ∉ U) (hU : IsZeroCodegSet G U) :
    C4Free (replaceNbrs G v U hvU) := by
  let G' := replaceNbrs G v U hvU
  intro x y hxy
  by_contra hgt
  have h2 : 1 < (G'.neighborFinset x ∩ G'.neighborFinset y).card := by
    dsimp only [G', codeg] at *
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at ha hb
  by_cases hxv : x = v
  · have hy : y ≠ v := fun h => hxy (hxv.trans h.symm)
    have haU : a ∈ U := by simpa [G', replaceNbrs_adj, hxv] using ha.1
    have hbU : b ∈ U := by simpa [G', replaceNbrs_adj, hxv] using hb.1
    have hav : a ≠ v := fun h => hvU (h ▸ haU)
    have hbv : b ≠ v := fun h => hvU (h ▸ hbU)
    have hya : G.Adj y a := by simpa [G', replaceNbrs_adj, hy, hav] using ha.2
    have hyb : G.Adj y b := by simpa [G', replaceNbrs_adj, hy, hbv] using hb.2
    have hcod := hU a haU b hbU hab
    have hy_mem : y ∈ G.neighborFinset a ∩ G.neighborFinset b := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨hya.symm, hyb.symm⟩
    have hpos : 0 < codeg G a b := Finset.card_pos.mpr ⟨y, hy_mem⟩
    omega
  · by_cases hyv : y = v
    · have haU : a ∈ U := by simpa [G', replaceNbrs_adj, hyv] using ha.2
      have hbU : b ∈ U := by simpa [G', replaceNbrs_adj, hyv] using hb.2
      have hav : a ≠ v := fun h => hvU (h ▸ haU)
      have hbv : b ≠ v := fun h => hvU (h ▸ hbU)
      have hxa : G.Adj x a := by simpa [G', replaceNbrs_adj, hxv, hav] using ha.1
      have hxb : G.Adj x b := by simpa [G', replaceNbrs_adj, hxv, hbv] using hb.1
      have hcod := hU a haU b hbU hab
      have hx_mem : x ∈ G.neighborFinset a ∩ G.neighborFinset b := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨hxa.symm, hxb.symm⟩
      have hpos : 0 < codeg G a b := Finset.card_pos.mpr ⟨x, hx_mem⟩
      omega
    · by_cases hav : a = v
      · have hxU : x ∈ U := by simpa [G', replaceNbrs_adj, hxv, hav] using ha.1
        have hyU : y ∈ U := by simpa [G', replaceNbrs_adj, hyv, hav] using ha.2
        have hbv : b ≠ v := fun h => hab (hav.trans h.symm)
        have hxb : G.Adj x b := by simpa [G', replaceNbrs_adj, hxv, hbv] using hb.1
        have hyb : G.Adj y b := by simpa [G', replaceNbrs_adj, hyv, hbv] using hb.2
        have hcod := hU x hxU y hyU hxy
        have hb_mem : b ∈ G.neighborFinset x ∩ G.neighborFinset y := by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨hxb, hyb⟩
        have hpos : 0 < codeg G x y := Finset.card_pos.mpr ⟨b, hb_mem⟩
        omega
      · by_cases hbv : b = v
        · have hxU : x ∈ U := by simpa [G', replaceNbrs_adj, hxv, hbv] using hb.1
          have hyU : y ∈ U := by simpa [G', replaceNbrs_adj, hyv, hbv] using hb.2
          have hxa : G.Adj x a := by simpa [G', replaceNbrs_adj, hxv, hav] using ha.1
          have hya : G.Adj y a := by simpa [G', replaceNbrs_adj, hyv, hav] using ha.2
          have hcod := hU x hxU y hyU hxy
          have ha_mem : a ∈ G.neighborFinset x ∩ G.neighborFinset y := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨hxa, hya⟩
          have hpos : 0 < codeg G x y := Finset.card_pos.mpr ⟨a, ha_mem⟩
          omega
        · have hxa : G.Adj x a := by simpa [G', replaceNbrs_adj, hxv, hav] using ha.1
          have hya : G.Adj y a := by simpa [G', replaceNbrs_adj, hyv, hav] using ha.2
          have hxb : G.Adj x b := by simpa [G', replaceNbrs_adj, hxv, hbv] using hb.1
          have hyb : G.Adj y b := by simpa [G', replaceNbrs_adj, hyv, hbv] using hb.2
          have ha_mem : a ∈ G.neighborFinset x ∩ G.neighborFinset y := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨hxa, hya⟩
          have hb_mem : b ∈ G.neighborFinset x ∩ G.neighborFinset y := by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨hxb, hyb⟩
          have hcod1 := hfree x y hxy
          have h2' : 1 < (G.neighborFinset x ∩ G.neighborFinset y).card :=
            Finset.one_lt_card.mpr ⟨a, ha_mem, b, hb_mem, hab⟩
          omega

lemma replaceNbrs_degree_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) (hvU : v ∉ U) :
    (replaceNbrs G v U hvU).degree v = U.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [SimpleGraph.mem_neighborFinset, replaceNbrs_adj, ite_eq_left rfl]

lemma replaceNbrs_degree_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) (hvU : v ∉ U)
    {w : V} (hw : w ≠ v) :
    ((replaceNbrs G v U hvU).degree w : ℤ) = (G.degree w : ℤ) -
      (if G.Adj w v then 1 else 0) + (if w ∈ U then 1 else 0) := by
  let G' := replaceNbrs G v U hvU
  have h1 : (G'.degree w : ℤ) = ((G'.neighborFinset w \ {v}).card : ℤ) +
      (if G'.Adj w v then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hadj : G'.Adj w v
    · rw [ite_eq_left hadj]
      have hv_mem : v ∈ G'.neighborFinset w := mem_nbr_of_adj hadj
      have hcard := Finset.card_erase_add_one hv_mem
      have heq : G'.neighborFinset w \ {v} = (G'.neighborFinset w).erase v := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [heq]; exact_mod_cast hcard.symm
    · rw [ite_eq_right hadj]
      have hv_not : v ∉ G'.neighborFinset w := fun h =>
        hadj (adj_of_mem_nbr h)
      have heq : G'.neighborFinset w \ {v} = G'.neighborFinset w :=
        Finset.sdiff_singleton_eq_erase v _ ▸ Finset.erase_eq_of_notMem hv_not
      rw [heq]; simp
  have h2 : (G.degree w : ℤ) = ((G.neighborFinset w \ {v}).card : ℤ) +
      (if G.Adj w v then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hadj : G.Adj w v
    · rw [ite_eq_left hadj]
      have hv_mem : v ∈ G.neighborFinset w := mem_nbr_of_adj hadj
      have hcard := Finset.card_erase_add_one hv_mem
      have heq : G.neighborFinset w \ {v} = (G.neighborFinset w).erase v := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [heq]; exact_mod_cast hcard.symm
    · rw [ite_eq_right hadj]
      have hv_not : v ∉ G.neighborFinset w := fun h =>
        hadj (adj_of_mem_nbr h)
      have heq : G.neighborFinset w \ {v} = G.neighborFinset w :=
        Finset.sdiff_singleton_eq_erase v _ ▸ Finset.erase_eq_of_notMem hv_not
      rw [heq]; simp
  have hdiff_eq : G'.neighborFinset w \ {v} = G.neighborFinset w \ {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hx, hxv⟩
      refine ⟨?_, hxv⟩
      simpa [G', replaceNbrs, hw, hxv] using hx
    · rintro ⟨hx, hxv⟩
      refine ⟨?_, hxv⟩
      simpa [G', replaceNbrs, hw, hxv] using hx
  have hG'wv : G'.Adj w v ↔ w ∈ U := by simp [G', replaceNbrs, hw]
  change (G'.degree w : ℤ) = (G.degree w : ℤ) -
      (if G.Adj w v then 1 else 0) + (if w ∈ U then 1 else 0)
  simp only [h1, h2, hdiff_eq, hG'wv]
  ring

lemma replaceNbrs_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) (hvU : v ∉ U) :
    (replaceNbrs G v U hvU).edgeFinset.card + G.degree v = G.edgeFinset.card + U.card := by
  let G' := replaceNbrs G v U hvU
  have h1 := G'.sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hdeg_v : G'.degree v = U.card := replaceNbrs_degree_v G v U hvU
  have hsum_er : ∑ w ∈ Finset.univ.erase v, (G'.degree w : ℤ) =
      ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) - (G.degree v : ℤ) + (U.card : ℤ) := by
    have hterm : ∀ w ∈ Finset.univ.erase v, (G'.degree w : ℤ) =
        (G.degree w : ℤ) - (if G.Adj w v then 1 else 0) + (if w ∈ U then 1 else 0) :=
      fun w hw => replaceNbrs_degree_ne G v U hvU (Finset.mem_erase.mp hw).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hG_deg : (∑ w ∈ Finset.univ.erase v, if G.Adj w v then (1 : ℤ) else 0) =
        (G.degree v : ℤ) := by
      rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 2
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2.symm, fun h => ⟨(G.ne_of_adj h).symm, h.symm⟩⟩
    have hU_card : (∑ w ∈ Finset.univ.erase v, if w ∈ U then (1 : ℤ) else 0) = (U.card : ℤ) := by
      rw [Finset.sum_boole]
      congr 2
      ext w
      simp [Finset.mem_filter, Finset.mem_erase]
      intro hwU rfl
      exact hvU hwU
    rw [hG_deg, hU_card]
  have hsum_G' : ∑ w : V, (G'.degree w : ℤ) =
      (G'.degree v : ℤ) + ∑ w ∈ Finset.univ.erase v, (G'.degree w : ℤ) :=
    (Finset.add_sum_erase Finset.univ (fun w => (G'.degree w : ℤ)) (Finset.mem_univ v)).symm
  have hsum_G : ∑ w : V, (G.degree w : ℤ) =
      (G.degree v : ℤ) + ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) :=
    (Finset.add_sum_erase Finset.univ (fun w => (G.degree w : ℤ)) (Finset.mem_univ v)).symm
  have hsum_eq : (∑ w : V, (G'.degree w : ℤ)) + 2 * (G.degree v : ℤ) =
      (∑ w : V, (G.degree w : ℤ)) + 2 * (U.card : ℤ) := by
    rw [hsum_G', hsum_G, hdeg_v, hsum_er]
    ring
  have hsum_nat : (∑ w : V, G'.degree w) + 2 * G.degree v =
      (∑ w : V, G.degree w) + 2 * U.card := by exact_mod_cast hsum_eq
  dsimp only [G'] at h1 hsum_nat
  omega

lemma replaceNbrs_card_le_deg {k : ℕ} (E : ExtremizerAt k)
    (v : Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))
    (U : Finset (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))) (hvU : v ∉ U)
    (hU : IsZeroCodegSet E.G U) :
    U.card ≤ E.G.degree v := by
  let G' := replaceNbrs E.G v U hvU
  have hfree : C4Free G' := replaceNbrs_c4free E.G E.c4free v U hvU hU
  have hfree_c4 : (cycleGraph 4).Free G' := (c4Free_iff_cycleGraph_free G').mp hfree
  have hle_ext : G'.edgeFinset.card ≤ extremalNumber ((4 ^ k) ^ 2 + 4 ^ k + 2) (cycleGraph 4) := by
    have h := SimpleGraph.card_edgeFinset_le_extremalNumber hfree_c4
    rwa [Fintype.card_fin] at h
  rw [← E.isExt] at hle_ext
  have hed := replaceNbrs_card_edges E.G v U hvU
  dsimp only [G'] at hle_ext
  omega

end NeighborhoodReplace

lemma high_low_neighbors_ge_of_unit (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hunit : ∀ w ∈ lowSet (S.G i) (S.q i), deficiency (S.G i) (S.q i) w = 1)
    {v : Fin ((S.q i) ^ 2 + S.q i + 2)} (hv : v ∈ highSet (S.G i) (S.q i)) :
    S.q i - 1 ≤ ((S.G i).neighborFinset v ∩ lowSet (S.G i) (S.q i)).card := by
  let G := S.G i
  let q := S.q i
  have hfv : deficiency G q v = -1 := highSet_deficiency_eq G q (B.hmax_deg i) hv
  have hdeg_v : G.degree v = q + 2 := by unfold deficiency at hfv; omega
  have hZ_vv : ZMat G q v v = -2 := by rw [ZMat_diag, hfv]; norm_num
  have hZ_row : ∑ w : _, ZMat G q v w = 1 := ZMat_row_sum G q (Fintype.card_fin _) v
  have hZ_erase : ∑ w ∈ Finset.univ.erase v, ZMat G q v w = 3 := by
    have h := Finset.add_sum_erase Finset.univ (fun w => ZMat G q v w) (Finset.mem_univ v)
    linarith
  have hZ_nonneg : ∀ w ∈ Finset.univ.erase v, 0 ≤ ZMat G q v w := by
    intro w hw
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    rw [ZMat_offDiag G q hvw]
    have hcod_le : (codeg G v w : ℚ) ≤ 1 := by exact_mod_cast (S.ext i).c4free v w hvw
    by_cases hadj : G.Adj v w
    · rw [ite_eq_left hadj]
      have hfw : deficiency G q w ≤ 1 := by
        by_cases hw_low : w ∈ lowSet G q
        · exact le_of_eq (hunit w hw_low)
        · rw [lowSet, Finset.mem_filter] at hw_low
          by_contra hgt; exact hw_low ⟨Finset.mem_univ w, by omega⟩
      have hfwq : (deficiency G q w : ℚ) ≤ 1 := by exact_mod_cast hfw
      have hfvq : (deficiency G q v : ℚ) = -1 := by exact_mod_cast hfv
      linarith
    · rw [ite_eq_right hadj]; linarith
  have hnonlow_le : (G.neighborFinset v \ lowSet G q).card ≤ 3 := by
    have hsub_er : G.neighborFinset v \ lowSet G q ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, Finset.mem_univ w⟩
    have h1 : ((G.neighborFinset v \ lowSet G q).card : ℚ) ≤
        ∑ w ∈ G.neighborFinset v \ lowSet G q, ZMat G q v w := by
      have hcard : ((G.neighborFinset v \ lowSet G q).card : ℚ) =
          ∑ _w ∈ G.neighborFinset v \ lowSet G q, (1 : ℚ) := by simp
      rw [hcard]
      refine Finset.sum_le_sum fun w hw => ?_
      have hw' := Finset.mem_sdiff.mp hw
      have hvw : v ≠ w := G.ne_of_adj (adj_of_mem_nbr hw'.1)
      rw [ZMat_offDiag G q hvw, ite_eq_left (adj_of_mem_nbr hw'.1)]
      have hcod_le : (codeg G v w : ℚ) ≤ 1 := by exact_mod_cast (S.ext i).c4free v w hvw
      have hfw : deficiency G q w ≤ 0 := by
        rw [lowSet, Finset.mem_filter] at hw'
        by_contra hgt; exact hw'.2 ⟨Finset.mem_univ w, by omega⟩
      have hfwq : (deficiency G q w : ℚ) ≤ 0 := by exact_mod_cast hfw
      have hfvq : (deficiency G q v : ℚ) = -1 := by exact_mod_cast hfv
      linarith
    have h2 : ∑ w ∈ G.neighborFinset v \ lowSet G q, ZMat G q v w ≤
        ∑ w ∈ Finset.univ.erase v, ZMat G q v w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun w hw _ => hZ_nonneg w hw
    have h3 : ((G.neighborFinset v \ lowSet G q).card : ℚ) ≤ 3 := by linarith
    exact_mod_cast h3
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (lowSet G q)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_v] at hpart
  dsimp only [G, q] at *
  omega

lemma packing_card_le_q (S : AssumedSeq) (B : BoundedStructure S) (i : ℕ)
    (hq3 : 3 ≤ S.q i)
    {T : Finset (Fin ((S.q i) ^ 2 + S.q i + 2))}
    (hT_sub : T ⊆ lowSet (S.G i) (S.q i)) (hT_zc : IsZeroCodegSet (S.G i) T) :
    T.card ≤ S.q i := by
  let G := S.G i
  let q := S.q i
  by_contra hgt
  have hge : q + 1 ≤ T.card := by omega
  rcases Nat.eq_or_lt_of_le hge with hp_eq | hp_ge
  · have hT_unit : ∀ t ∈ T, deficiency G q t = 1 := fun t ht => by
      have hle := replaceNbrs_card_le_deg (S.ext i) t (T.erase t) (Finset.notMem_erase t T)
        (fun u hu v hv huv => hT_zc u (Finset.erase_subset _ _ hu) v
          (Finset.erase_subset _ _ hv) huv)
      change (T.erase t).card ≤ G.degree t at hle
      rw [Finset.card_erase_of_mem ht, ← hp_eq] at hle
      have ht_low := hT_sub ht
      rw [lowSet, Finset.mem_filter] at ht_low
      unfold deficiency at ht_low ⊢
      dsimp only [G, q] at *
      omega
    have hS_eq_T : lowSet G q = T := by
      refine Finset.Subset.antisymm ?_ hT_sub
      intro w hw
      by_contra hwT
      have hle := replaceNbrs_card_le_deg (S.ext i) w T hwT hT_zc
      change T.card ≤ G.degree w at hle
      rw [← hp_eq] at hle
      rw [lowSet, Finset.mem_filter] at hw
      unfold deficiency at hw
      omega
    have hnohigh : highSet G q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hunit : ∀ w ∈ lowSet G q, deficiency G q w = 1 := fun w hw =>
        hT_unit w (hS_eq_T ▸ hw)
      have hlow_ge := high_low_neighbors_ge_of_unit S B i hunit hv
      have hle1 := zero_codeg_set_inter_nbr_le_one G hT_zc v
      rw [hS_eq_T] at hlow_ge
      dsimp only [G, q] at *
      omega
    have hFpos : Fpos G q = q + 1 := by
      unfold Fpos
      have h1 : ∑ v : _, (deficiency G q v).toNat = ∑ t ∈ T, 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [hT_unit t ht]; rfl
        · intro v _ hvT
          have hv_not_low : v ∉ lowSet G q := by rwa [hS_eq_T]
          rw [lowSet, Finset.mem_filter] at hv_not_low
          have hle0 : deficiency G q v ≤ 0 := by
            by_contra hgt0; exact hv_not_low ⟨Finset.mem_univ v, by omega⟩
          omega
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hp_eq, Nat.cast_id]
    have hFpos_eq := Fpos_eq_assumed S B i
    rw [hnohigh, Finset.card_empty, Nat.cast_zero, add_zero, hFpos] at hFpos_eq
    obtain ⟨m, hm⟩ := S.q_even i
    omega
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hle := replaceNbrs_card_le_deg (S.ext i) t (T.erase t) (Finset.notMem_erase t T)
      (fun u hu v hv huv => hT_zc u (Finset.erase_subset _ _ hu) v
        (Finset.erase_subset _ _ hv) huv)
    change (T.erase t).card ≤ G.degree t at hle
    rw [Finset.card_erase_of_mem ht] at hle
    have ht_low := hT_sub ht
    rw [lowSet, Finset.mem_filter] at ht_low
    unfold deficiency at ht_low
    dsimp only [G, q] at *
    omega

end Lemma7_2

end Erdos60Ws45
