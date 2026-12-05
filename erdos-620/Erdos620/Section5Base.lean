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

/-!
# Section 5 Probabilistic Base Lemmas for Erdős Problem 620

Self-contained probabilistic and combinatorial base lemmas for the Section 5
pseudorandomness properties in the upper bound for Erdős Problem 620:
- Bernoulli matrix measure `boolMatWeight` on `Fin m → Fin N → Bool`
- Exact subset probabilities and upper tail bounds (single set, independent rows/columns)
- Bipartition / max-cut lemma (`exists_bipartition_edges_ge`)
- Properties 5.0, 5.2, 5.3, and 5.6 (including the truncation witness and stars-and-bars count)
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### 1. Boolean matrix product measure and tail bounds -/

/-- Product Bernoulli(`p`) weight on `m × N` Boolean matrices. -/
def boolMatWeight {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) : ℝ :=
  ∏ i : Fin m, ∏ u : Fin N, if M i u then p else 1 - p

lemma boolMatWeight_nonneg {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Fin m → Fin N → Bool) :
    0 ≤ boolMatWeight p M := by
  unfold boolMatWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun u _ => ?_
  split_ifs <;> linarith

lemma boolMatWeight_transpose {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    boolMatWeight p (fun u i => M i u) = boolMatWeight p M := by
  unfold boolMatWeight
  exact Finset.prod_comm

/-- Exact probability that all entries in `E` are `true`. -/
lemma sum_boolMatWeight_true_on {m N : ℕ} (p : ℝ) (E : Finset (Fin m × Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) = p ^ E.card := by
  have hcur :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) =
      ∑ f : Fin m × Fin N → Bool,
        (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) := by
    symm
    refine Fintype.sum_equiv (Equiv.curry (Fin m) (Fin N) Bool) _ _ fun f => ?_
    simp only [Equiv.curry_apply, Function.curry_apply, boolMatWeight]
    congr 1
    · exact Fintype.prod_prod_type fun e : Fin m × Fin N => if f e then p else 1 - p
  rw [hcur]
  have hpt : ∀ f : Fin m × Fin N → Bool,
      (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) =
      ∏ e : Fin m × Fin N,
        if e ∈ E then (if f e then p else 0) else (if f e then p else 1 - p) := by
    intro f
    by_cases hf : ∀ e ∈ E, f e = true
    · rw [ite_eq_left hf]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ E
      · rw [ite_eq_left he, ite_eq_left (hf e he), ite_eq_left (hf e he)]
      · rw [ite_eq_right he]
    · rw [ite_eq_right hf]
      push Not at hf
      rcases hf with ⟨e₀, he₀E, hfe₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      rw [ite_eq_left he₀E, ite_eq_right hfe₀]
  simp_rw [hpt]
  have hps := Fintype.prod_sum (fun (e : Fin m × Fin N) (b : Bool) =>
    if e ∈ E then (if b then p else 0) else (if b then p else 1 - p))
  rw [← hps]
  have hfactor : ∀ e : Fin m × Fin N,
      (∑ b : Bool, if e ∈ E then (if b then p else 0) else (if b then p else 1 - p)) =
      if e ∈ E then p else 1 := by
    intro e
    rw [Fintype.sum_bool]
    by_cases he : e ∈ E <;> simp [he]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma sum_boolMatWeight {m N : ℕ} (p : ℝ) :
    ∑ M : Fin m → Fin N → Bool, boolMatWeight p M = 1 := by
  have h := sum_boolMatWeight_true_on (m := m) (N := N) p ∅
  simpa using h

/-- Generic finite union bound under `boolMatWeight`. -/
lemma sum_boolMatWeight_le_sum_of_exists {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) {dQ : DecidablePred Q}
    (P : α → (Fin m → Fin N → Bool) → Prop) {dP : ∀ x, DecidablePred (P x)}
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun M _ => ?_
  by_cases hQ : Q M
  · rw [ite_eq_left hQ]
    rcases hcov M hQ with ⟨x, hxS, hxP⟩
    calc
      boolMatWeight p M = (if P x M then boolMatWeight p M else 0) := by rw [ite_eq_left hxP]
      _ ≤ ∑ y ∈ S, (if P y M then boolMatWeight p M else 0) := by
        refine Finset.single_le_sum (f := fun y => if P y M then boolMatWeight p M else 0) ?_ hxS
        intro y _
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
  · rw [ite_eq_right hQ]
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact boolMatWeight_nonneg hp0 hp1 M
    · exact le_rfl

/-- Exact single-set upper tail bound. -/
theorem sum_boolMatWeight_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin m × Fin N)) (a : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if a ≤ (E.filter (fun e => M e.1 e.2 = true)).card then boolMatWeight p M else 0) ≤
      (E.card.choose a : ℝ) * p ^ a := by
  have hcov : ∀ M : Fin m → Fin N → Bool,
      a ≤ (E.filter (fun e => M e.1 e.2 = true)).card →
      ∃ F ∈ E.powersetCard a, ∀ e ∈ F, M e.1 e.2 = true := by
    intro M hM
    rcases Finset.exists_subset_card_eq hM with ⟨F, hFsub, hFcard⟩
    refine ⟨F, Finset.mem_powersetCard.mpr ⟨hFsub.trans (Finset.filter_subset _ _), hFcard⟩, ?_⟩
    intro e he
    exact (Finset.mem_filter.mp (hFsub he)).2
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if a ≤ (E.filter (fun e => M e.1 e.2 = true)).card then boolMatWeight p M else 0)
      ≤ ∑ F ∈ E.powersetCard a, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ F, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 (E.powersetCard a) _ _ hcov
    _ = ∑ F ∈ E.powersetCard a, p ^ a := by
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [sum_boolMatWeight_true_on, (Finset.mem_powersetCard.mp hF).2]
    _ = (E.card.choose a : ℝ) * p ^ a := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Independent-row upper tail bound. -/
theorem sum_boolMatWeight_rows_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (Fin m)) (a : Fin m → ℕ) (T : Finset (Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
  classical
  let Fam : Finset (Fin m → Finset (Fin N)) :=
    Fintype.piFinset fun i => if i ∈ I then T.powersetCard (a i) else {∅}
  let mkE : (Fin m → Finset (Fin N)) → Finset (Fin m × Fin N) :=
    fun F => I.biUnion fun i => (F i).image (Prod.mk i)
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card) →
      ∃ F ∈ Fam, ∀ e ∈ mkE F, M e.1 e.2 = true := by
    intro M hM
    have hch : ∀ i : Fin m, ∃ s : Finset (Fin N),
        (i ∈ I → s ⊆ T.filter (fun u => M i u = true) ∧ s.card = a i) ∧
        (i ∉ I → s = ∅) := by
      intro i
      by_cases hi : i ∈ I
      · rcases Finset.exists_subset_card_eq (hM i hi) with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hi h⟩
      · exact ⟨∅, fun h => absurd h hi, fun _ => rfl⟩
    choose F hF1 hF2 using hch
    refine ⟨F, ?_, ?_⟩
    · simp only [Fam, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, Finset.mem_powersetCard]
        exact ⟨(hF1 i hi).1.trans (Finset.filter_subset _ _), (hF1 i hi).2⟩
      · rw [ite_eq_right hi, Finset.mem_singleton]
        exact hF2 i hi
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_image] at he
      rcases he with ⟨i, hi, u, hu, rfl⟩
      exact (Finset.mem_filter.mp ((hF1 i hi).1 hu)).2
  have hcardE : ∀ F ∈ Fam, (mkE F).card = ∑ i ∈ I, a i := by
    intro F hF
    simp only [Fam, Fintype.mem_piFinset] at hF
    have hdisj : Set.PairwiseDisjoint (↑I : Set (Fin m)) (fun i => (F i).image (Prod.mk i)) := by
      intro i _ j _ hij
      change Disjoint ((F i).image (Prod.mk i)) ((F j).image (Prod.mk j))
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨u2, _, h⟩
      exact hij (Prod.mk.inj h).1.symm
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hFi := hF i
    rw [ite_eq_left hi, Finset.mem_powersetCard] at hFi
    exact hFi.2
  have hcardFam : (Fam.card : ℝ) = ∏ i ∈ I, (T.card.choose (a i) : ℝ) := by
    have h1 : Fam.card = ∏ i : Fin m, (if i ∈ I then T.powersetCard (a i) else {∅}).card :=
      Fintype.card_piFinset _
    have h2 : Fam.card = ∏ i ∈ I, T.card.choose (a i) := by
      rw [h1]
      have hite : ∀ i : Fin m,
          (if i ∈ I then T.powersetCard (a i) else {∅}).card =
          if i ∈ I then T.card.choose (a i) else 1 := by
        intro i
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi, ite_eq_left hi, Finset.card_powersetCard]
        · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_singleton]
      simp_rw [hite]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    rw [h2, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ F ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE F, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ F ∈ Fam, p ^ (∑ i ∈ I, a i) := by
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [sum_boolMatWeight_true_on, hcardE F hF]
    _ = (Fam.card : ℝ) * p ^ (∑ i ∈ I, a i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ i ∈ I, (T.card.choose (a i) : ℝ)) * (∏ i ∈ I, p ^ (a i)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
        rw [← Finset.prod_mul_distrib]

/-- Independent-column upper tail bound (transpose of `sum_boolMatWeight_rows_count_ge_le`). -/
theorem sum_boolMatWeight_cols_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D : Finset (Fin N)) (a : Fin N → ℕ) (Hset : Finset (Fin m)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Hset.card.choose (a u) : ℝ) * p ^ (a u)) := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact sum_boolMatWeight_rows_count_ge_le hp0 hp1 D a Hset

/-! ### 2. Max-Cut / Bipartition Lemma -/

/-- Every induced subgraph on `Y` has a bipartition `Y = Y₁ ⊔ Y₂` capturing at least
one quarter of all ordered edges in `Y.offDiag`. -/
theorem exists_bipartition_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Y : Finset V) :
    ∃ Y1 Y2 : Finset V, Disjoint Y1 Y2 ∧ Y1 ∪ Y2 = Y ∧
      (Y.offDiag.filter (fun e => H.Adj e.1 e.2)).card ≤
        4 * ((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card := by
  classical
  set E := Y.offDiag.filter (fun e => H.Adj e.1 e.2)
  by_cases hE : E.card = 0
  · refine ⟨∅, Y, Finset.disjoint_empty_left Y, Finset.empty_union Y, ?_⟩
    omega
  · have hEne : E.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
    rcases hEne with ⟨⟨u₀, v₀⟩, he₀⟩
    have hu₀v₀ := Finset.mem_offDiag.mp (Finset.mem_filter.mp he₀).1
    have hY2 : 2 ≤ Y.card := by
      have hsub : ({u₀, v₀} : Finset V) ⊆ Y := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu₀v₀.1
        · exact hu₀v₀.2.1
      calc
        2 = ({u₀, v₀} : Finset V).card := (Finset.card_pair hu₀v₀.2.2).symm
        _ ≤ Y.card := Finset.card_le_card hsub
    have hfilt : ∀ Y1 ∈ Y.powerset,
        ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)) =
          E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1) := by
      intro Y1 hY1
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      ext ⟨u, v⟩
      change (u, v) ∈ (Y1 ×ˢ (Y \ Y1)).filter (fun e => H.Adj e.1 e.2) ↔ _
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hu1, hvY, hv1⟩, hadj⟩
        refine ⟨⟨⟨hY1sub hu1, hvY, fun huv => hv1 (huv ▸ hu1)⟩, hadj⟩, hu1, hv1⟩
      · rintro ⟨⟨⟨_, hvY, _⟩, hadj⟩, hu1, hv1⟩
        exact ⟨⟨hu1, hvY, hv1⟩, hadj⟩
    have hpair : ∀ e ∈ E,
        (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card = 2 ^ (Y.card - 2) := by
      intro ⟨u, v⟩ he
      have huv := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1
      have huY : u ∈ Y := huv.1
      have hvY : v ∈ Y := huv.2.1
      have hne : u ≠ v := huv.2.2
      have hcard_erase : ((Y.erase u).erase v).card = Y.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hvY⟩),
          Finset.card_erase_of_mem huY]
        omega
      rw [← hcard_erase, ← Finset.card_powerset]
      refine Finset.card_bij (fun Y1 _ => Y1.erase u) ?_ ?_ ?_
      · intro Y1 hY1
        simp only [Finset.mem_filter, Finset.mem_powerset] at hY1 ⊢
        intro x hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hxY1 : x ∈ Y1 := (Finset.mem_erase.mp hx).2
        have hxv : x ≠ v := fun hxv => hY1.2.2 (hxv ▸ hxY1)
        exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hY1.1 hxY1⟩⟩
      · intro Y1 hY1 Y2 hY2 hEq
        simp only [Finset.mem_filter] at hY1 hY2
        have h1 := Finset.insert_erase hY1.2.1
        have h2 := Finset.insert_erase hY2.2.1
        rw [← h1, ← h2, hEq]
      · intro S hS
        have hSsub : S ⊆ (Y.erase u).erase v := Finset.mem_powerset.mp hS
        have huS : u ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
        have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
        refine ⟨insert u S, ?_, Finset.erase_insert huS⟩
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, true_and]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact huY
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSsub hxS))
        · rintro (hvu | hvS')
          · exact hne hvu.symm
          · exact hvS hvS'
    have hsum :
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card =
          E.card * 2 ^ (Y.card - 2) := by
      calc
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card
          = ∑ Y1 ∈ Y.powerset, (E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card :=
            Finset.sum_congr rfl fun Y1 hY1 => by rw [hfilt Y1 hY1]
        _ = ∑ Y1 ∈ Y.powerset, ∑ e ∈ E, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun Y1 _ => ?_
            rw [Finset.card_filter]
        _ = ∑ e ∈ E, ∑ Y1 ∈ Y.powerset, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ E, (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
        _ = ∑ _e ∈ E, 2 ^ (Y.card - 2) := Finset.sum_congr rfl hpair
        _ = E.card * 2 ^ (Y.card - 2) := by rw [Finset.sum_const, smul_eq_mul]
    have h4sum :
        ∑ _Y1 ∈ Y.powerset, E.card =
          ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) := by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
      have hpow : 4 * 2 ^ (Y.card - 2) = 2 ^ Y.card := by
        calc
          4 * 2 ^ (Y.card - 2) = 2 ^ 2 * 2 ^ (Y.card - 2) := by norm_num
          _ = 2 ^ (2 + (Y.card - 2)) := (pow_add 2 2 (Y.card - 2)).symm
          _ = 2 ^ Y.card := by congr 1; omega
      calc
        2 ^ Y.card * E.card = E.card * (4 * 2 ^ (Y.card - 2)) := by rw [hpow, mul_comm]
        _ = 4 * (E.card * 2 ^ (Y.card - 2)) := by ring
    by_contra hcontra
    push Not at hcontra
    have hlt :
        ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) <
          ∑ _Y1 ∈ Y.powerset, E.card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset Y⟩ fun Y1 hY1 => ?_
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      exact hcontra Y1 (Y \ Y1) disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hY1sub)
    omega

/-! ### 3. Property 5.0: Maximum set size -/

theorem prob_max_set_size_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Mmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ i : Fin m, ∑ M : Fin m → Fin N → Bool,
          (if Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
            then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Finset.univ _ _ (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
    _ ≤ ∑ _i : Fin m, ((N.choose Mmax : ℝ) * p ^ Mmax) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 {i} (fun _ => Mmax) Finset.univ
        simpa [Finset.card_univ] using h
    _ = (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 4. Property 5.2: Maximum vertex degree -/

theorem prob_max_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Δ0 : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact prob_max_set_size_bad_le hp0 hp1 Δ0

/-! ### 5. Property 5.3: Few high-degree vertices inside small set families -/

/-- Degree of vertex `u` inside the sub-family of sets `Hset`. -/
def degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Hset : Finset (Fin m)) (u : Fin N) : ℕ :=
  (Hset.filter (fun i => M i u = true)).card

theorem prob_few_high_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Hmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Hset : Finset (Fin m), Hset.card ≤ Hmax ∧
          Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
        then boolMatWeight p M else 0) ≤
      ∑ h ∈ Finset.Icc 8 Hmax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
  refine le_trans (b := ∑ h ∈ Finset.Icc 8 Hmax,
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)) ?_ (Finset.sum_le_sum fun h _ => ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M _ => ?_
    split_ifs with hQ
    · rcases hQ with ⟨Hset, hHle, hHlt⟩
      have hpos : 0 < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hHlt
      rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
      have h8le : 8 ≤ Hset.card := by
        have h1' : 8 ≤ degIn M Hset u₀ := (Finset.mem_filter.mp hu₀).2
        have h2' : degIn M Hset u₀ ≤ Hset.card := Finset.card_filter_le _ _
        exact le_trans h1' h2'
      rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hHlt) with ⟨D, hDsub, hDcard⟩
      have hmem : Hset.card ∈ Finset.Icc 8 Hmax := Finset.mem_Icc.mpr ⟨h8le, hHle⟩
      have hP : ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
          ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
            ∀ u ∈ D', 8 ≤ degIn M Hset' u :=
        ⟨Hset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩,
          fun u hu => (Finset.mem_filter.mp (hDsub hu)).2⟩
      calc
        boolMatWeight p M
          = (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) := by rw [ite_eq_left hP]
        _ ≤ ∑ h ∈ Finset.Icc 8 Hmax,
              (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                  ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D', 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) := by
          refine Finset.single_le_sum
            (f := fun h => if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) (fun h _ => ?_) hmem
          split_ifs
          · exact boolMatWeight_nonneg hp0 hp1 M
          · exact le_rfl
    · refine Finset.sum_nonneg fun h _ => ?_
      split_ifs
      · exact boolMatWeight_nonneg hp0 hp1 M
      · exact le_rfl
  · have h2 :
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0) ≤
        ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
          ∑ M : Fin m → Fin N → Bool,
            (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
              then boolMatWeight p M else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun M _ => ?_
      split_ifs with hQ
      · rcases hQ with ⟨Hset, hHmem, hD⟩
        calc
          boolMatWeight p M
            = (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset u
                then boolMatWeight p M else 0) := by rw [ite_eq_left hD]
          _ ≤ ∑ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D, 8 ≤ degIn M Hset' u
                  then boolMatWeight p M else 0) := by
            refine Finset.single_le_sum
              (f := fun Hset' => if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) (fun _ _ => ?_) hHmem
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      · refine Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)
        ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ∑ M : Fin m → Fin N → Bool,
                (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
          refine h2.trans (Finset.sum_le_sum fun Hset _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun M _ => ?_
          split_ifs with hQ
          · rcases hQ with ⟨D, hDmem, hD⟩
            calc
              boolMatWeight p M
                = (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                    rw [ite_eq_left hD]
              _ ≤ ∑ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    (if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                refine Finset.single_le_sum
                  (f := fun D' => if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0)
                  (fun _ _ => ?_) hDmem
                split_ifs
                · exact boolMatWeight_nonneg hp0 hp1 M
                · exact le_rfl
          · refine Finset.sum_nonneg fun _ _ => ?_
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      _ ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ _D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          refine Finset.sum_le_sum fun Hset hHset => Finset.sum_le_sum fun D hD => ?_
          have hHcard : Hset.card = h := (Finset.mem_powersetCard.mp hHset).2
          have hDcard : D.card = h + 1 := (Finset.mem_powersetCard.mp hD).2
          have hcol := sum_boolMatWeight_cols_count_ge_le (m := m) (N := N) hp0 hp1 D (fun _ => 8) Hset
          rw [hHcard, Finset.prod_const, hDcard] at hcol
          exact hcol
      _ = (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          simp [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 6. Property 5.6: Truncation witness, stars-and-bars, and big-intersection tail -/

/-- General integer interpolation: if `∑ l ≤ K ≤ ∑ u` on `S`, there exists `a` between `l` and `u`
summing to `K`. -/
private lemma exists_between_sum_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (l u : α → ℕ) (hlu : ∀ i ∈ S, l i ≤ u i) (K : ℕ)
    (hlow : ∑ i ∈ S, l i ≤ K) (hhigh : K ≤ ∑ i ∈ S, u i) :
    ∃ a : α → ℕ, (∀ i ∈ S, l i ≤ a i ∧ a i ≤ u i) ∧ ∑ i ∈ S, a i = K := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    simp at hlow hhigh ⊢
    omega
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj] at hlow hhigh
    have hluS : ∀ i ∈ S, l i ≤ u i := fun i hi => hlu i (Finset.mem_insert_of_mem hi)
    have hlj : l j ≤ u j := hlu j (Finset.mem_insert_self j S)
    set aj := min (u j) (K - ∑ i ∈ S, l i)
    have hlj_aj : l j ≤ aj := le_min hlj (by omega)
    have haj_uj : aj ≤ u j := min_le_left _ _
    have haj_le : aj ≤ K - ∑ i ∈ S, l i := min_le_right _ _
    have hsum_le : ∑ i ∈ S, l i ≤ ∑ i ∈ S, u i := Finset.sum_le_sum hluS
    have hK'_low : ∑ i ∈ S, l i ≤ K - aj := by omega
    have hK'_high : K - aj ≤ ∑ i ∈ S, u i := by
      rcases min_cases (u j) (K - ∑ i ∈ S, l i) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> omega
    rcases ih hluS (K - aj) hK'_low hK'_high with ⟨a', ha'lu, ha'sum⟩
    refine ⟨Function.update a' j aj, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [Function.update_self, hlj_aj, haj_uj]
      · have hij : i ≠ j := fun h => hj (h ▸ hiS)
        simp [Function.update_of_ne hij, ha'lu i hiS]
    · rw [Finset.sum_insert hj, Function.update_self]
      have hcongr : ∑ i ∈ S, Function.update a' j aj i = ∑ i ∈ S, a' i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Function.update_of_ne (by rintro rfl; exact hj hi) _ _
      rw [hcongr, ha'sum]
      omega

/-- Truncation Lemma: if the sum of `x i` over `{i | C ≤ x i}` exceeds `C * t`,
there is a subset `S` of size `1 ≤ |S| ≤ t` and truncated weights `C ≤ a i ≤ x i`
summing to `C * t`. -/
theorem exists_truncated_witness {m : ℕ} {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) (x : Fin m → ℕ)
    (hsum : C * t < ∑ i ∈ Finset.univ.filter (fun i => C ≤ x i), x i) :
    ∃ (S : Finset (Fin m)) (a : Fin m → ℕ),
      1 ≤ S.card ∧ S.card ≤ t ∧ (∀ i ∈ S, C ≤ a i ∧ a i ≤ x i) ∧ ∑ i ∈ S, a i = C * t := by
  classical
  set B := Finset.univ.filter (fun i : Fin m => C ≤ x i)
  set Cand := B.powerset.filter (fun S => C * t ≤ ∑ i ∈ S, x i)
  have hBmem : B ∈ Cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B), Nat.le_of_lt hsum⟩
  rcases Finset.exists_min_image Cand Finset.card ⟨B, hBmem⟩ with ⟨S, hSm, hSmin⟩
  have hSsub : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hSsum : C * t ≤ ∑ i ∈ S, x i := (Finset.mem_filter.mp hSm).2
  have hCx : ∀ i ∈ S, C ≤ x i := fun i hi => (Finset.mem_filter.mp (hSsub hi)).2
  have hSpos : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe, Finset.sum_empty] at hSsum
    have hCt : 1 ≤ C * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hSle : S.card ≤ t := by
    by_contra hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i₀, hi₀⟩
    set S' := S.erase i₀
    have hS'sub : S' ⊆ B := (Finset.erase_subset i₀ S).trans hSsub
    have hS'card : t ≤ S'.card := by
      rw [Finset.card_erase_of_mem hi₀]
      omega
    have hS'sum : C * t ≤ ∑ i ∈ S', x i := by
      calc
        C * t ≤ C * S'.card := Nat.mul_le_mul_left C hS'card
        _ = ∑ _i ∈ S', C := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S', x i := Finset.sum_le_sum fun i hi => hCx i (Finset.mem_of_mem_erase hi)
    have hS'mem : S' ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'sum⟩
    have hmin := hSmin S' hS'mem
    have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hi₀
    omega
  have hlow : ∑ _i ∈ S, C ≤ C * t := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left C hSle
  rcases exists_between_sum_eq S (fun _ => C) x hCx (C * t) hlow hSsum with ⟨a, ha, hasum⟩
  exact ⟨S, a, hSpos, hSle, ha, hasum⟩

/-- Strictly monotone functions from `Fin d` to `ℕ` with equal images are equal. -/
private lemma eq_of_strictMono_image_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : (Finset.univ.image f).card = d := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hfemb : f = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  have hgemb : g = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i => by rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
  exact hfemb.trans hgemb.symm

/-- Stars-and-bars upper bound: the number of positive integer tuples on `S` (`|S| = d`)
with each entry `≥ C ≥ 1` summing to `K` is at most `K.choose d`. -/
lemma card_compositions_ge_le_choose {m : ℕ} (S : Finset (Fin m)) {C K d : ℕ}
    (hC : 1 ≤ C) (hS : S.card = d) :
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
      (fun a => ∑ i ∈ S, a i = K)).card ≤ K.choose d := by
  classical
  let e : Fin d ≃ S := (S.equivFinOfCardEq hS).symm
  let Φ : (Fin m → ℕ) → Finset ℕ := fun a =>
    Finset.univ.image fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1
  have hmono : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      StrictMono (fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1) := by
    intro a ha j1 j2 hlt
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    have hpos : ∀ k : Fin d, 1 ≤ a (e k).1 := by
      intro k
      have hk := ha1 (e k).1
      rw [ite_eq_left (e k).2, Finset.mem_Icc] at hk
      omega
    have hsub : Finset.Iic j1 ⊆ (Finset.Iic j2).erase j2 := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hlt),
        Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hk) (le_of_lt hlt))⟩
    have hsum1 : 1 ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 := by
      calc
        1 ≤ a (e j1).1 := hpos j1
        _ ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 :=
          Finset.single_le_sum (f := fun k => a (e k).1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    have hsum_lt : ∑ k ∈ Finset.Iic j1, a (e k).1 < ∑ k ∈ Finset.Iic j2, a (e k).1 := by
      have h1 : ∑ k ∈ Finset.Iic j1, a (e k).1 ≤ ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 + a (e j2).1 =
          ∑ k ∈ Finset.Iic j2, a (e k).1 :=
        Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr le_rfl)
      have h3 := hpos j2
      omega
    dsimp only
    omega
  have hmaps : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      Φ a ∈ (Finset.range K).powersetCard d := by
    intro a ha
    have hsum : ∑ i ∈ S, a i = K := (Finset.mem_filter.mp ha).2
    have hsum_d : ∑ k : Fin d, a (e k).1 = K := by
      rw [← hsum]
      calc
        ∑ k : Fin d, a (e k).1 = ∑ x : S, a x.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ i ∈ S, a i := Finset.sum_coe_sort S a
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hpos : 1 ≤ a (e j).1 := by
        have hj := ha1 (e j).1
        rw [ite_eq_left (e j).2, Finset.mem_Icc] at hj
        omega
      have h1 : 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 :=
        le_trans hpos (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
      have h2 : ∑ k ∈ Finset.Iic j, a (e k).1 ≤ K := by
        rw [← hsum_d]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    · rw [Finset.card_image_of_injective _ (hmono a ha).injective, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn Φ ↑((Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K)) := by
    intro a1 ha1 a2 ha2 hEq
    have hfg := eq_of_strictMono_image_eq (hmono a1 ha1) (hmono a2 ha2) hEq
    have hpos : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
        if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
        ∀ j : Fin d, 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 := by
      intro a ha j
      have hmem := (Finset.mem_filter.mp ha).1
      simp only [Fintype.mem_piFinset] at hmem
      have hj := hmem (e j).1
      rw [ite_eq_left (e j).2, Finset.mem_Icc] at hj
      exact le_trans (by omega)
        (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hps : ∀ j : Fin d, ∑ k ∈ Finset.Iic j, a1 (e k).1 = ∑ k ∈ Finset.Iic j, a2 (e k).1 := by
      intro j
      have h1 := congr_fun hfg j
      have hp1 := hpos a1 ha1 j
      have hp2 := hpos a2 ha2 j
      omega
    have hval : ∀ j : Fin d, a1 (e j).1 = a2 (e j).1 := by
      intro j
      induction hj : j.1 using Nat.strong_induction_on generalizing j with
      | _ n ih =>
        have h1 := hps j
        have h2 : ∑ k ∈ (Finset.Iic j).erase j, a1 (e k).1 =
            ∑ k ∈ (Finset.Iic j).erase j, a2 (e k).1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)
          exact ih k.1 (hj ▸ hkj) k rfl
        have h3 := Finset.sum_erase_add (Finset.Iic j) (fun k => a1 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        have h4 := Finset.sum_erase_add (Finset.Iic j) (fun k => a2 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        omega
    ext i
    by_cases hi : i ∈ S
    · have := hval (e.symm ⟨i, hi⟩)
      simpa using this
    · have h1 := (Finset.mem_filter.mp ha1).1
      have h2 := (Finset.mem_filter.mp ha2).1
      simp only [Fintype.mem_piFinset] at h1 h2
      have h1i := h1 i
      have h2i := h2 i
      rw [ite_eq_right hi, Finset.mem_singleton] at h1i h2i
      rw [h1i, h2i]
  calc
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
        (fun a => ∑ i ∈ S, a i = K)).card
      ≤ ((Finset.range K).powersetCard d).card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = K.choose d := by rw [Finset.card_powersetCard, Finset.card_range]

/-- Elementary binomial upper bound: `choose t k ≤ (e * t / k)^k` for `1 ≤ k`. -/
lemma choose_le_exp_mul_div_pow (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (t.choose k : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (k.factorial : ℝ) * (t.choose k : ℝ) ≤ (t : ℝ) ^ k := by
    have hnat : k.factorial * t.choose k ≤ t ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow t k
    exact_mod_cast hnat
  have h1 : (t.choose k : ℝ) ≤ (t : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀' hfacpos).mpr hdesc
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have h2 : (t : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow]
    have hmul := mul_le_mul_of_nonneg_right hexp (div_nonneg (pow_nonneg (Nat.cast_nonneg t) k)
      (pow_nonneg hkpos.le k))
    have hlhs : (k : ℝ) ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (t : ℝ) ^ k / (k.factorial : ℝ) := by
      have hkpow : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hkpos.ne'
      field_simp
    have hrhs : (Real.exp 1) ^ k * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (Real.exp 1) ^ k * (t : ℝ) ^ k / (k : ℝ) ^ k := by ring
    linarith
  exact h1.trans h2

/-- Property 5.6: upper tail on the total intersection size of heavy sets with a `t`-set `T`. -/
theorem prob_few_big_intersections_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ T : Finset (Fin N), T.card = t ∧
          C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
  classical
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nonneg : 0 ≤ Real.exp 1 * (t : ℝ) * p / (C : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0) hCpos.le
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0) :=
    sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ fun _ ⟨T, hTcard, hTlt⟩ =>
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hTlt⟩
  have hinner : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
      ∑ M : Fin m → Fin N → Bool,
        (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    let compSet : Finset (Fin m) → Finset (Fin m → ℕ) := fun S =>
      (Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C (C * t) else {0}).filter
        (fun a => ∑ i ∈ S, a i = C * t)
    have hcov_d : ∀ M : Fin m → Fin N → Bool,
        C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card →
        ∃ d ∈ Finset.Icc 1 t,
          ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
            ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card := by
      intro M hM
      rcases exists_truncated_witness hC ht (fun i => (T.filter (fun u => M i u = true)).card) hM
        with ⟨S, a, hS1, hSt, haS, hasum⟩
      let a' : Fin m → ℕ := fun i => if i ∈ S then a i else 0
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSt⟩,
        S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, a', ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S
          · simp only [a', ite_eq_left hi, Finset.mem_Icc]
            refine ⟨(haS i hi).1, ?_⟩
            rw [← hasum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · simp [a', hi]
        · rw [← hasum]
          exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
      · intro i hi
        simpa [a', hi] using (haS i hi).2
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0)
        ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc 1 t) _ _ hcov_d
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ a ∈ compSet S,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hS :
              ∑ M : Fin m → Fin N → Bool,
                (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                    ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                  then boolMatWeight p M else 0) ≤
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) :=
            sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
          refine hS.trans (Finset.sum_le_sum fun S _ => ?_)
          exact sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ _a ∈ compSet S,
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun S _ =>
            Finset.sum_le_sum fun a ha => ?_
          have ha_mem := (Finset.mem_filter.mp ha).1
          have ha_sum : ∑ i ∈ S, a i = C * t := (Finset.mem_filter.mp ha).2
          simp only [Fintype.mem_piFinset] at ha_mem
          have hrow := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 S a T
          rw [hTcard] at hrow
          refine hrow.trans ?_
          have hprod_le :
              ∏ i ∈ S, ((t.choose (a i) : ℝ) * p ^ (a i)) ≤
                ∏ i ∈ S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
            refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) ?_
            intro i hi
            have hai := ha_mem i
            rw [ite_eq_left hi, Finset.mem_Icc] at hai
            have hai_pos : 1 ≤ a i := le_trans hC hai.1
            have hch := choose_le_exp_mul_div_pow t hai_pos
            have h1 : (t.choose (a i) : ℝ) * p ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by
              calc
                (t.choose (a i) : ℝ) * p ^ (a i)
                  ≤ (Real.exp 1 * (t : ℝ) / (a i : ℝ)) ^ (a i) * p ^ (a i) :=
                    mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 _)
                _ = (Real.exp 1 * (t : ℝ) / (a i : ℝ) * p) ^ (a i) := (mul_pow _ _ _).symm
                _ = (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by ring
            have h2 : (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
              refine pow_le_pow_left₀ ?_ ?_ (a i)
              · exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  (Nat.cast_nonneg _)
              · exact div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  hCpos (Nat.cast_le.mpr hai.1)
            exact h1.trans h2
          rw [Finset.prod_pow_eq_pow_sum, ha_sum] at hprod_le
          exact hprod_le
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => ?_
          calc
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ _a ∈ compSet S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t)
              = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((compSet S).card : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((C * t).choose d : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_le_sum fun S hS => ?_
                have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
                exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (card_compositions_ge_le_choose S hC hScard))
                  (pow_nonneg hbase_nonneg _)
            _ = (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
                  (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
          ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) :=
        hstep1.trans (Finset.sum_le_sum hinner)
    _ = (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

end Erdos620.Upper
