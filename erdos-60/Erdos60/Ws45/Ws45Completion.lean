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
# Trace Bound and Conclusion for Erdős Problem 60 Disproof (WS45)

Formalizes Sections 9–10 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`):
- Lemma 9.2 (`lemma_9_2_cycle_transitions`): cycle transition bound on `ZMod s` (`s ≥ 3`),
- Proposition 9.3 (`prop_9_3_trace_bound`): `tr(C) ≥ q - 3` for the matrix completion `C`,
- Non-squareness of `4^k - 2` (`not_isSquare_four_pow_sub_two`),
- `no_assumed_seq_of_completion` and `not_erdos_60_of_no_assumed_seq`.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Lemma9_2

/-- Adjacency matrix of the `s`-cycle on `ZMod s`. -/
def cycleAdj (s : ℕ) : Matrix (ZMod s) (ZMod s) ℚ :=
  Matrix.of fun i j => if j = i + 1 ∨ j = i - 1 then 1 else 0

lemma cycleAdj_add_one_ne_sub_one {s : ℕ} (hs : 3 ≤ s) (i : ZMod s) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : ZMod s) = 0 := by linear_combination h
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_zero] at hv
  have hlt : 2 < s := by omega
  have hv2 : (2 : ZMod s).val = 2 := by
    rw [← Nat.cast_ofNat (n := 2), ZMod.val_natCast_of_lt hlt]
  omega

lemma mul_cycleAdj_apply {s : ℕ} [NeZero s] (hs : 3 ≤ s)
    (D : Matrix (ZMod s) (ZMod s) ℚ) (i j : ZMod s) :
    (D * cycleAdj s) i j = D i (j - 1) + D i (j + 1) := by
  rw [Matrix.mul_apply]
  have hne : j - 1 ≠ j + 1 := (cycleAdj_add_one_ne_sub_one hs j).symm
  have hterm : ∀ k : ZMod s, D i k * cycleAdj s k j =
      (if k = j - 1 then D i (j - 1) else 0) +
      (if k = j + 1 then D i (j + 1) else 0) := by
    intro k
    simp only [cycleAdj, Matrix.of_apply]
    by_cases hk1 : k = j - 1
    · subst hk1
      have hk2 : j - 1 ≠ j + 1 := hne
      simp [hk2]
    · by_cases hk2 : k = j + 1
      · subst hk2
        simp [hk1]
      · have hnot : ¬ (j = k + 1 ∨ j = k - 1) := by
          rintro (h | h)
          · exact hk1 (by linear_combination -h)
          · exact hk2 (by linear_combination -h)
        simp [hk1, hk2, hnot]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma cycleAdj_mul_apply {s : ℕ} [NeZero s] (hs : 3 ≤ s)
    (D : Matrix (ZMod s) (ZMod s) ℚ) (i j : ZMod s) :
    (cycleAdj s * D) i j = D (i - 1) j + D (i + 1) j := by
  rw [Matrix.mul_apply]
  have hne : i + 1 ≠ i - 1 := cycleAdj_add_one_ne_sub_one hs i
  have hterm : ∀ k : ZMod s, cycleAdj s i k * D k j =
      (if k = i - 1 then D (i - 1) j else 0) +
      (if k = i + 1 then D (i + 1) j else 0) := by
    intro k
    simp only [cycleAdj, Matrix.of_apply]
    by_cases hk1 : k = i - 1
    · subst hk1
      have hk2 : i - 1 ≠ i + 1 := hne.symm
      simp [hk2]
    · by_cases hk2 : k = i + 1
      · subst hk2
        simp [hk1]
      · simp [hk1, hk2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma rowSum_const_of_comm_cycleAdj {s : ℕ} [NeZero s] (hs : 3 ≤ s)
    (D : Matrix (ZMod s) (ZMod s) ℚ) (hcomm : D * cycleAdj s = cycleAdj s * D) :
    ∀ i : ZMod s, ∑ j : ZMod s, D i j = ∑ j : ZMod s, D 0 j := by
  let R : ZMod s → ℚ := fun i => ∑ j : ZMod s, D i j
  have hstep : ∀ i : ZMod s, R (i + 1) - R i = R i - R (i - 1) := by
    intro i
    have hsum : (∑ j : ZMod s, (cycleAdj s * D) i j) =
        ∑ j : ZMod s, (D * cycleAdj s) i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcomm]
    simp_rw [cycleAdj_mul_apply hs, mul_cycleAdj_apply hs, Finset.sum_add_distrib] at hsum
    have h1 : (∑ j : ZMod s, D i (j - 1)) = R i :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod s)) (fun k => D i k)
    have h2 : (∑ j : ZMod s, D i (j + 1)) = R i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod s)) (fun k => D i k)
    change R (i - 1) + R (i + 1) = _ at hsum
    rw [h1, h2] at hsum
    linarith
  have hdiff : ∀ n : ℕ, R ((n : ZMod s) + 1) - R (n : ZMod s) = R 1 - R 0 := by
    intro n
    induction n with
    | zero => simp [Nat.cast_zero, zero_add]
    | succ m ih =>
      have h := hstep ((m : ZMod s) + 1)
      have hm1 : (m : ZMod s) + 1 - 1 = (m : ZMod s) := by ring
      have hm2 : ((m + 1 : ℕ) : ZMod s) = (m : ZMod s) + 1 := by push_cast; ring
      rw [hm1] at h
      rw [hm2]
      linarith
  have hnat : ∀ n : ℕ, R (n : ZMod s) = R 0 + (n : ℚ) * (R 1 - R 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod s) = (m : ZMod s) + 1 := by push_cast; ring
      have hd := hdiff m
      rw [hm]
      push_cast
      linarith
  have hs0 := hnat s
  have hsz : (s : ZMod s) = 0 := ZMod.natCast_self s
  rw [hsz] at hs0
  have hspos : (s : ℚ) ≠ 0 := by positivity
  have h10 : R 1 - R 0 = 0 := by
    have : (s : ℚ) * (R 1 - R 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hspos
  intro i
  have hi := hnat i.val
  rw [ZMod.natCast_zmod_val, h10, mul_zero, add_zero] at hi
  exact hi

lemma zmod_two_mul_add_one_fiber_le_two {s : ℕ} [NeZero s] (hs : 3 ≤ s) (k : ZMod s) :
    (Finset.univ.filter fun j : ZMod s => 2 * j + 1 = k).card ≤ 2 := by
  let S := Finset.univ.filter fun j : ZMod s => 2 * j + 1 = k
  by_cases hne : S.Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    have hj0' : 2 * j0 + 1 = k := (Finset.mem_filter.mp hj0).2
    have hsub : S ⊆ {j0, j0 + ((s / 2 : ℕ) : ZMod s)} := by
      intro j hj
      have hj' : 2 * j + 1 = k := (Finset.mem_filter.mp hj).2
      have h2 : 2 * (j - j0) = 0 := by linear_combination hj' - hj0'
      have hdvd : s ∣ 2 * (j - j0).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact h2
      have hlt : (j - j0).val < s := ZMod.val_lt _
      rcases hdvd with ⟨t, ht⟩
      have ht_lt : t < 2 := by nlinarith
      interval_cases t
      · have hv0 : (j - j0).val = 0 := by omega
        have hj_eq : j - j0 = 0 := ZMod.val_injective s (by rw [ZMod.val_zero, hv0])
        simp [show j = j0 by linear_combination hj_eq]
      · have hvs : 2 * (j - j0).val = s := by omega
        have hv_eq : (j - j0).val = s / 2 := by omega
        have hj_eq : j - j0 = ((s / 2 : ℕ) : ZMod s) := by
          apply ZMod.val_injective s
          rw [hv_eq, ZMod.val_natCast_of_lt (by omega)]
        simp [show j = j0 + ((s / 2 : ℕ) : ZMod s) by linear_combination hj_eq]
    show S.card ≤ 2
    calc S.card ≤ ({j0, j0 + ((s / 2 : ℕ) : ZMod s)} : Finset (ZMod s)).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    show S.card ≤ 2
    rw [hne, Finset.card_empty]
    omega

/-- Lemma 9.2 (Cycle transitions): if `D` is a symmetric binary matrix on `ZMod s` (`s ≥ 3`)
commuting with `cycleAdj s`, then `D` has constant row sum `r` and at most `4 * r` cyclic
transitions `u_{i-1} ≠ u_i` where `u_i = D i (i + 1)`. -/
theorem lemma_9_2_cycle_transitions {s : ℕ} [NeZero s] (hs : 3 ≤ s)
    (D : Matrix (ZMod s) (ZMod s) ℚ)
    (_hsym : D.transpose = D)
    (hbin : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hcomm : D * cycleAdj s = cycleAdj s * D) :
    ∃ r : ℚ, (∀ i, ∑ j : ZMod s, D i j = r) ∧
      ((Finset.univ.filter fun i : ZMod s =>
        D (i - 1) i ≠ D i (i + 1)).card : ℚ) ≤ 4 * r := by
  let r : ℚ := ∑ j : ZMod s, D 0 j
  have hrow : ∀ i : ZMod s, ∑ j : ZMod s, D i j = r :=
    rowSum_const_of_comm_cycleAdj hs D hcomm
  have hr_nonneg : 0 ≤ r := by
    refine Finset.sum_nonneg fun j _ => ?_
    rcases hbin 0 j with h | h <;> linarith
  let u : ZMod s → ℚ := fun i => D i (i + 1)
  have hu_eq : ∀ i : ZMod s, D (i - 1) i = u (i - 1) := fun i => by
    simp only [u, sub_add_cancel]
  refine ⟨r, hrow, ?_⟩
  by_cases hconst : ∀ i j : ZMod s, u i = u j
  · have hzero : (Finset.univ.filter fun i : ZMod s => D (i - 1) i ≠ D i (i + 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [hu_eq i]
      exact not_not.mpr (hconst (i - 1) i)
    rw [hzero, Nat.cast_zero]
    linarith
  · push Not at hconst
    obtain ⟨a0, b0, hab0⟩ := hconst
    have hdiag_step : ∀ j : ℕ, ∀ i : ZMod s,
        D i (i + (2 * j + 1 : ℕ)) = u (i + (j : ℕ)) := by
      intro j
      induction j with
      | zero =>
        intro i
        simp [u]
      | succ m ih =>
        let v : ZMod s → ℚ := fun i => D i (i + (2 * (m + 1) + 1 : ℕ))
        have hstep_diff : ∀ i : ZMod s,
            v i - u (i + ((m + 1 : ℕ) : ZMod s)) =
              v (i - 1) - u ((i - 1) + ((m + 1 : ℕ) : ZMod s)) := by
          intro i
          have heq := congrFun (congrFun hcomm i) (i + (2 * m + 2 : ℕ))
          rw [mul_cycleAdj_apply hs, cycleAdj_mul_apply hs] at heq
          have h1 : i + (2 * m + 2 : ℕ) - 1 = i + (2 * m + 1 : ℕ) := by push_cast; ring
          have h2 : i + (2 * m + 2 : ℕ) + 1 = i + (2 * (m + 1) + 1 : ℕ) := by push_cast; ring
          have h3 : i + (2 * m + 2 : ℕ) = (i - 1) + (2 * (m + 1) + 1 : ℕ) := by push_cast; ring
          have h4 : i + (2 * m + 2 : ℕ) = (i + 1) + (2 * m + 1 : ℕ) := by push_cast; ring
          have hda1 : D i (i + (2 * m + 2 : ℕ) - 1) = u (i + (m : ℕ)) := by
            rw [h1, ih i]
          have hda2 : D i (i + (2 * m + 2 : ℕ) + 1) = v i := by rw [h2]
          have had1 : D (i - 1) (i + (2 * m + 2 : ℕ)) = v (i - 1) := by rw [h3]
          have had2 : D (i + 1) (i + (2 * m + 2 : ℕ)) = u ((i + 1) + (m : ℕ)) := by
            rw [h4, ih (i + 1)]
          rw [hda1, hda2, had1, had2] at heq
          have hm1 : (i + 1) + (m : ZMod s) = i + ((m + 1 : ℕ) : ZMod s) := by push_cast; ring
          have hm2 : (i - 1) + ((m + 1 : ℕ) : ZMod s) = i + (m : ZMod s) := by push_cast; ring
          rw [hm1] at heq
          rw [hm2]
          linarith
        let c : ZMod s → ℚ := fun i => v i - u (i + ((m + 1 : ℕ) : ZMod s))
        have hc_const : ∀ i : ZMod s, c i = c 0 := by
          have hnat : ∀ n : ℕ, c (n : ZMod s) = c 0 := by
            intro n
            induction n with
            | zero => simp
            | succ t iht =>
              have ht : ((t + 1 : ℕ) : ZMod s) = (t : ZMod s) + 1 := by push_cast; ring
              have hs1 := hstep_diff ((t : ZMod s) + 1)
              have ht1 : (t : ZMod s) + 1 - 1 = (t : ZMod s) := by ring
              rw [ht1] at hs1
              rw [ht]
              exact hs1.trans iht
          intro i
          rw [← ZMod.natCast_zmod_val i]
          exact hnat i.val
        have hc0 : c 0 = 0 := by
          have hc_bin : ∀ i : ZMod s, c i = 0 ∨ c i = 1 ∨ c i = -1 := by
            intro i
            rcases hbin i (i + (2 * (m + 1) + 1 : ℕ)) with hv0 | hv1 <;>
              rcases hbin (i + ((m + 1 : ℕ) : ZMod s))
                (i + ((m + 1 : ℕ) : ZMod s) + 1) with hu0 | hu1
            · left; dsimp only [c, v, u]; rw [hv0, hu0]; norm_num
            · right; right; dsimp only [c, v, u]; rw [hv0, hu1]; norm_num
            · right; left; dsimp only [c, v, u]; rw [hv1, hu0]; norm_num
            · left; dsimp only [c, v, u]; rw [hv1, hu1]; norm_num
          rcases hc_bin 0 with h0 | h1 | hm1
          · exact h0
          · exfalso
            have hu_zero : ∀ x : ZMod s, u x = 0 := by
              intro x
              have hx := hc_const (x - ((m + 1 : ℕ) : ZMod s))
              rw [h1] at hx
              have hsub : x - ((m + 1 : ℕ) : ZMod s) + ((m + 1 : ℕ) : ZMod s) = x := by ring
              simp only [c, hsub] at hx
              dsimp only [v] at hx
              rcases hbin (x - ((m + 1 : ℕ) : ZMod s))
                (x - ((m + 1 : ℕ) : ZMod s) + (2 * (m + 1) + 1 : ℕ)) with hv0 | hv1
              · rw [hv0] at hx
                have hu_bin : u x = 0 ∨ u x = 1 := hbin x (x + 1)
                rcases hu_bin with hu0 | hu1 <;> linarith
              · rw [hv1] at hx
                have hu_bin : u x = 0 ∨ u x = 1 := hbin x (x + 1)
                rcases hu_bin with hu0 | hu1 <;> linarith
            exact hab0 (by rw [hu_zero a0, hu_zero b0])
          · exfalso
            have hu_one : ∀ x : ZMod s, u x = 1 := by
              intro x
              have hx := hc_const (x - ((m + 1 : ℕ) : ZMod s))
              rw [hm1] at hx
              have hsub : x - ((m + 1 : ℕ) : ZMod s) + ((m + 1 : ℕ) : ZMod s) = x := by ring
              simp only [c, hsub] at hx
              dsimp only [v] at hx
              rcases hbin (x - ((m + 1 : ℕ) : ZMod s))
                (x - ((m + 1 : ℕ) : ZMod s) + (2 * (m + 1) + 1 : ℕ)) with hv0 | hv1
              · rw [hv0] at hx
                have hu_bin : u x = 0 ∨ u x = 1 := hbin x (x + 1)
                rcases hu_bin with hu0 | hu1 <;> linarith
              · rw [hv1] at hx
                have hu_bin : u x = 0 ∨ u x = 1 := hbin x (x + 1)
                rcases hu_bin with hu0 | hu1 <;> linarith
            exact hab0 (by rw [hu_one a0, hu_one b0])
        intro i
        have hi := hc_const i
        rw [hc0] at hi
        exact sub_eq_zero.mp hi
    have hu_formula : ∀ j : ZMod s, u j = D 0 (2 * j + 1) := by
      intro j
      have h0 := hdiag_step j.val 0
      rw [zero_add, zero_add, ZMod.natCast_zmod_val] at h0
      push_cast at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact h0.symm
    have hsum_u : ∑ j : ZMod s, u j ≤ 2 * r := by
      calc ∑ j : ZMod s, u j
          = ∑ j : ZMod s, D 0 (2 * j + 1) := Finset.sum_congr rfl fun j _ => hu_formula j
        _ = ∑ k : ZMod s, ∑ j ∈ Finset.univ.filter (fun j : ZMod s => 2 * j + 1 = k),
              D 0 k := by
            rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod s)) (fun j => 2 * j + 1)
              (fun j => D 0 (2 * j + 1))]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2]
        _ = ∑ k : ZMod s,
              ((Finset.univ.filter (fun j : ZMod s => 2 * j + 1 = k)).card : ℚ) * D 0 k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k : ZMod s, 2 * D 0 k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hD0 : 0 ≤ D 0 k := by rcases hbin 0 k with h | h <;> linarith
            have hfib :
                ((Finset.univ.filter (fun j : ZMod s => 2 * j + 1 = k)).card : ℚ) ≤ 2 := by
              exact_mod_cast zmod_two_mul_add_one_fiber_le_two hs k
            exact mul_le_mul_of_nonneg_right hfib hD0
        _ = 2 * r := by rw [← Finset.mul_sum]
    have hones :
        ((Finset.univ.filter fun i : ZMod s => u i = 1).card : ℚ) = ∑ i : ZMod s, u i := by
      have hterm : ∀ i : ZMod s, u i = if u i = 1 then (1 : ℚ) else 0 := fun i => by
        rcases hbin i (i + 1) with h | h <;> simp [u, h]
      calc ((Finset.univ.filter fun i : ZMod s => u i = 1).card : ℚ)
          = ∑ i : ZMod s, if u i = 1 then (1 : ℚ) else 0 := by
            simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero]
        _ = ∑ i : ZMod s, u i := Finset.sum_congr rfl fun i _ => (hterm i).symm
    have htrans_sub : Finset.univ.filter (fun i : ZMod s => D (i - 1) i ≠ D i (i + 1)) ⊆
        Finset.univ.filter (fun i : ZMod s => u (i - 1) = 1) ∪
        Finset.univ.filter (fun i : ZMod s => u i = 1) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      rw [hu_eq i] at hne
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hbin (i - 1) i with h0 | h1 <;> rcases hbin i (i + 1) with h0' | h1'
      · exfalso; apply hne; dsimp only [u]; rw [sub_add_cancel, h0, h0']
      · right; exact ⟨Finset.mem_univ i, h1'⟩
      · left; exact ⟨Finset.mem_univ i, by dsimp only [u]; rw [sub_add_cancel]; exact h1⟩
      · exfalso; apply hne; dsimp only [u]; rw [sub_add_cancel, h1, h1']
    have hprev_card : (Finset.univ.filter fun i : ZMod s => u (i - 1) = 1).card =
        (Finset.univ.filter fun i : ZMod s => u i = 1).card := by
      refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i1 _ i2 _ h
        linear_combination h
      · intro j hj
        refine ⟨j + 1, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
    have hcard_le : (Finset.univ.filter fun i : ZMod s => D (i - 1) i ≠ D i (i + 1)).card ≤
        2 * (Finset.univ.filter fun i : ZMod s => u i = 1).card := by
      calc (Finset.univ.filter fun i : ZMod s => D (i - 1) i ≠ D i (i + 1)).card
          ≤ (Finset.univ.filter (fun i : ZMod s => u (i - 1) = 1) ∪
              Finset.univ.filter (fun i : ZMod s => u i = 1)).card :=
            Finset.card_le_card htrans_sub
        _ ≤ (Finset.univ.filter fun i : ZMod s => u (i - 1) = 1).card +
            (Finset.univ.filter fun i : ZMod s => u i = 1).card := Finset.card_union_le _ _
        _ = 2 * (Finset.univ.filter fun i : ZMod s => u i = 1).card := by rw [hprev_card]; omega
    have hcard_q :
        ((Finset.univ.filter fun i : ZMod s => D (i - 1) i ≠ D i (i + 1)).card : ℚ) ≤
        2 * ((Finset.univ.filter fun i : ZMod s => u i = 1).card : ℚ) := by
      exact_mod_cast hcard_le
    linarith

end Lemma9_2

section Prop9_3

/-- If `n : ℕ` is a rational square, then `n` is a natural number square. -/
lemma exists_nat_sq_of_rat_sq {n : ℕ} {r : ℚ} (hr : r * r = (n : ℚ)) :
    ∃ m : ℕ, m ^ 2 = n := by
  have hq : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
    have h1 : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [h1] at hr
    field_simp at hr
    linarith
  have hz : r.num ^ 2 = (n : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : r.num.natAbs ^ 2 = n * r.den ^ 2 := by
    zify
    rw [sq_abs]
    exact hz
  have hcop : Nat.Coprime (r.num.natAbs ^ 2) (r.den ^ 2) := r.reduced.pow 2 2
  have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := ⟨n, by linarith⟩
  have hden1 : r.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by
    simpa using hdvd))
  rw [hden1, mul_one] at hn
  exact ⟨r.num.natAbs, hn⟩

/-- For every `k ≥ 1`, `4^k - 2` is not a rational square (since `4^k - 2 ≡ 2 (mod 4)`). -/
theorem not_isSquare_four_pow_sub_two (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSquare ((4 ^ k : ℚ) - 2) := by
  rintro ⟨r, hr⟩
  have hk' : 4 ≤ 4 ^ k := by
    have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa using this
  have hsub : ((4 ^ k - 2 : ℕ) : ℚ) = (4 ^ k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hr' : r * r = ((4 ^ k - 2 : ℕ) : ℚ) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_sq_of_rat_sq hr'
  have hmod4_pow : 4 ^ k % 4 = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]
    omega
  have hmod4_lhs : (4 ^ k - 2) % 4 = 2 := by omega
  have hmod4_sq : (m ^ 2) % 4 = 0 ∨ (m ^ 2) % 4 = 1 := by
    have hmlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    have hsq : m ^ 2 % 4 = (m % 4) ^ 2 % 4 := by
      rw [Nat.pow_mod]
    rw [hsq]
    interval_cases (m % 4) <;> norm_num
  omega

/-- Cycle decomposition of a finite 2-regular simple graph on a connected component. -/
lemma two_regular_component_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg2 : ∀ v : V, H.degree v = 2)
    (c : H.ConnectedComponent)
    [DecidablePred fun v : V => H.connectedComponentMk v = c] :
    let K : Finset V := Finset.univ.filter fun v => H.connectedComponentMk v = c
    3 ≤ K.card ∧ ∃ e : ZMod K.card ≃ K,
      ∀ t1 t2 : ZMod K.card, H.Adj (e t1).1 (e t2).1 ↔ t2 = t1 + 1 ∨ t2 = t1 - 1 := by
  classical
  intro K
  obtain ⟨v0, hv0⟩ := c.exists_rep
  have hv0K : v0 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩
  have hK3 : 3 ≤ K.card := by
    have hd : (H.neighborFinset v0).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg2]
    obtain ⟨w1, w2, hw12, hnf⟩ := Finset.card_eq_two.mp hd
    have hw1adj : H.Adj v0 w1 :=
      (mem_neighborFinset H v0 w1).mp (hnf ▸ Finset.mem_insert_self w1 {w2})
    have hw2adj : H.Adj v0 w2 :=
      (mem_neighborFinset H v0 w2).mp
        (hnf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))
    have hw1K : w1 ∈ K := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hv0]
      exact SimpleGraph.ConnectedComponent.sound hw1adj.symm.reachable
    have hw2K : w2 ∈ K := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hv0]
      exact SimpleGraph.ConnectedComponent.sound hw2adj.symm.reachable
    have hv0_w1 : v0 ≠ w1 := hw1adj.ne
    have hv0_w2 : v0 ≠ w2 := hw2adj.ne
    have hsub : {v0, w1, w2} ⊆ K := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({v0, w1, w2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv0_w1, hv0_w2]),
        Finset.card_pair hw12]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hv1_ex : ∃ v1, H.Adj v0 v1 := by
    have hd : 0 < (H.neighborFinset v0).card := by
      rw [card_neighborFinset_eq_degree, hdeg2]; omega
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hd
    exact ⟨v1, (mem_neighborFinset H v0 v1).mp hv1⟩
  obtain ⟨v1, hv01⟩ := hv1_ex
  have hnext_ex : ∀ (p q : V), ∃ w : V, w ∈ H.neighborFinset q ∧ w ≠ p := by
    intro p q
    have hpos : 0 < ((H.neighborFinset q).erase p).card := by
      have hd : (H.neighborFinset q).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg2]
      have := Finset.pred_card_le_card_erase (s := H.neighborFinset q) (a := p)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
  let nextV : V → V → V := fun p q => Classical.choose (hnext_ex p q)
  have hnextV_adj : ∀ p q, H.Adj q (nextV p q) := fun p q =>
    (mem_neighborFinset H q _).mp (Classical.choose_spec (hnext_ex p q)).1
  have hnextV_ne : ∀ p q, nextV p q ≠ p := fun p q =>
    (Classical.choose_spec (hnext_ex p q)).2
  let walk : ℕ → V × V := Nat.rec (v0, v1) (fun _ pq => (pq.2, nextV pq.1 pq.2))
  let f : ℕ → V := fun n => (walk n).1
  have hf0 : f 0 = v0 := rfl
  have hf1 : f 1 = v1 := rfl
  have hf_snd : ∀ n, (walk n).2 = f (n + 1) := fun _ => rfl
  have hf_adj : ∀ n, H.Adj (f n) (f (n + 1)) := by
    intro n
    induction n with
    | zero => exact hv01
    | succ m _ => exact hnextV_adj (walk m).1 (walk m).2
  have hf_ne_two : ∀ n, f (n + 2) ≠ f n := fun n => hnextV_ne (walk n).1 (walk n).2
  have hf_nbrs : ∀ n, 1 ≤ n → ∀ x : V, H.Adj (f n) x →
      x = f (n - 1) ∨ x = f (n + 1) := by
    intro n hn x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcard2 : (H.neighborFinset (f (m + 1))).card = 2 := by
      rw [card_neighborFinset_eq_degree, hdeg2]
    have hmem1 : f m ∈ H.neighborFinset (f (m + 1)) :=
      (mem_neighborFinset H (f (m + 1)) (f m)).mpr (hf_adj m).symm
    have hmem2 : f (m + 2) ∈ H.neighborFinset (f (m + 1)) :=
      (mem_neighborFinset H (f (m + 1)) (f (m + 2))).mpr (hf_adj (m + 1))
    have hne : f (m + 2) ≠ f m := hf_ne_two m
    have hnf : H.neighborFinset (f (m + 1)) = {f m, f (m + 2)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne.symm, hcard2]
    have hxmem : x ∈ H.neighborFinset (f (m + 1)) := (mem_neighborFinset H (f (m + 1)) x).mpr hx
    rw [hnf, Finset.mem_insert, Finset.mem_singleton] at hxmem
    simpa [Nat.add_sub_cancel] using hxmem
  have hf_comp : ∀ n, f n ∈ K := by
    intro n
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    induction n with
    | zero => exact hv0
    | succ m ih =>
      rw [← ih]
      exact SimpleGraph.ConnectedComponent.sound (hf_adj m).symm.reachable
  -- Find a collision among f 0, ..., f K.card
  have hnot_inj :
      ¬ Function.Injective (fun i : Fin (K.card + 1) => (⟨f i.1, hf_comp i.1⟩ : K)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, hfab, habne⟩ := Function.not_injective_iff.mp hnot_inj
  have hab_lt : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ f p.1 = f p.2 := by
    have hval : a0 ≠ b0 := fun h => habne (Fin.ext h)
    have hfeq : f a0 = f b0 := congrArg Subtype.val hfab
    rcases lt_or_gt_of_ne hval with h | h
    · exact ⟨(a0, b0), h, hfeq⟩
    · exact ⟨(b0, a0), h, hfeq.symm⟩
  let P_a : ℕ → Prop := fun a => ∃ b, a < b ∧ f a = f b
  have hP_ex : ∃ a, P_a a := ⟨hab_lt.choose.1, hab_lt.choose.2, hab_lt.choose_spec.1,
    hab_lt.choose_spec.2⟩
  let a_min := Nat.find hP_ex
  have ha_min_spec := Nat.find_spec hP_ex
  have ha_zero : a_min = 0 := by
    by_contra hpos
    obtain ⟨b, hab, hfab_eq⟩ := ha_min_spec
    have ha1 : 1 ≤ a_min := Nat.one_le_iff_ne_zero.mpr hpos
    have hb1 : 1 ≤ b := by omega
    have hadj_b1 : H.Adj (f a_min) (f (b - 1)) := by
      rw [hfab_eq]
      have : b - 1 + 1 = b := by omega
      conv_lhs => rw [← this]
      exact (hf_adj (b - 1)).symm
    have hadj_b2 : H.Adj (f a_min) (f (b + 1)) := by
      rw [hfab_eq]
      exact hf_adj b
    have hne_prev : f (a_min - 1) ≠ f (b - 1) := by
      intro hprev
      have hlt : a_min - 1 < a_min := by omega
      exact Nat.find_min hP_ex hlt ⟨b - 1, by omega, hprev⟩
    have hne_b : f (b - 1) ≠ f (b + 1) := by
      have : b + 1 = b - 1 + 2 := by omega
      rw [this]
      exact (hf_ne_two (b - 1)).symm
    rcases hf_nbrs a_min ha1 (f (b - 1)) hadj_b1 with h1 | h1
    · exact hne_prev h1.symm
    · rcases hf_nbrs a_min ha1 (f (b + 1)) hadj_b2 with h2 | h2
      · have hlt : a_min - 1 < a_min := by omega
        exact Nat.find_min hP_ex hlt ⟨b + 1, by omega, h2.symm⟩
      · exact hne_b (h1.trans h2.symm)
  have ha_min_spec' : P_a 0 := ha_zero ▸ ha_min_spec
  let P_m : ℕ → Prop := fun m => 0 < m ∧ f m = f 0
  have hPm_ex : ∃ m, P_m m := by
    obtain ⟨b, hb0', hfb⟩ := ha_min_spec'
    exact ⟨b, hb0', hfb.symm⟩
  let m := Nat.find hPm_ex
  have hm_spec : 0 < m ∧ f m = f 0 := Nat.find_spec hPm_ex
  have hm_pos : 0 < m := hm_spec.1
  have hfm0 : f m = f 0 := hm_spec.2
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    by_cases hm0 : m = 0
    · omega
    · by_cases hm1 : m = 1
      · have h01 : f 1 = f 0 := by rw [← hm1]; exact hfm0
        exact (hf_adj 0).ne h01.symm
      · by_cases hm2 : m = 2
        · have h02 : f 2 = f 0 := by rw [← hm2]; exact hfm0
          exact hf_ne_two 0 h02
        · omega
  have hf_inj_m : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj heq
    by_contra hne
    let P_d : ℕ → Prop := fun d => 0 < d ∧ ∃ a, a + d < m ∧ f a = f (a + d)
    have hPd_ex : ∃ d, P_d d := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨j - i, by omega, i, by omega, by rwa [Nat.add_sub_cancel' h.le]⟩
      · exact ⟨i - j, by omega, j, by omega,
          by rw [Nat.add_sub_cancel' h.le]; exact heq.symm⟩
    let d := Nat.find hPd_ex
    have hd_spec : 0 < d ∧ ∃ a, a + d < m ∧ f a = f (a + d) := Nat.find_spec hPd_ex
    have hd_pos : 0 < d := hd_spec.1
    let P_i : ℕ → Prop := fun a => a + d < m ∧ f a = f (a + d)
    have hPi_ex : ∃ a, P_i a := hd_spec.2
    let a := Nat.find hPi_ex
    have ha_spec : a + d < m ∧ f a = f (a + d) := Nat.find_spec hPi_ex
    have had_lt : a + d < m := ha_spec.1
    have hfa : f a = f (a + d) := ha_spec.2
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, zero_add] at had_lt hfa
      have hmd : m ≤ d := Nat.find_min' hPm_ex ⟨hd_pos, hfa.symm⟩
      omega
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    have hd_ge3 : 3 ≤ d := by
      by_contra hdlt
      by_cases hd1 : d = 1
      · rw [hd1] at hfa
        exact (hf_adj a).ne hfa
      · by_cases hd2 : d = 2
        · rw [hd2] at hfa
          exact (hf_ne_two a).symm hfa
        · omega
    have hadj_prev : H.Adj (f (a + d)) (f (a + d - 1)) := by
      have : a + d - 1 + 1 = a + d := by omega
      conv_lhs => rw [← this]
      exact (hf_adj (a + d - 1)).symm
    rw [← hfa] at hadj_prev
    rcases hf_nbrs a ha1 (f (a + d - 1)) hadj_prev with hprev | hnext
    · have hlt_a : a - 1 < a := by omega
      have h1 : a - 1 + d < m := by omega
      have h2 : f (a - 1) = f (a - 1 + d) := by
        have : a - 1 + d = a + d - 1 := by omega
        rw [this]; exact hprev.symm
      exact Nat.find_min hPi_ex hlt_a ⟨h1, h2⟩
    · have hlt_d : d - 2 < d := by omega
      have h1 : 0 < d - 2 := by omega
      have h2 : a + 1 + (d - 2) < m := by omega
      have h3 : f (a + 1) = f (a + 1 + (d - 2)) := by
        have : a + 1 + (d - 2) = a + d - 1 := by omega
        rw [this]; exact hnext.symm
      exact Nat.find_min hPd_ex hlt_d ⟨h1, a + 1, h2, h3⟩
  have hfm1 : f (m + 1) = f 1 := by
    have hadj_m1 : H.Adj (f 0) (f (m - 1)) := by
      rw [← hfm0]
      have : m - 1 + 1 = m := by omega
      conv_lhs => rw [← this]
      exact (hf_adj (m - 1)).symm
    have hhd0 : (H.neighborFinset (f 0)).card = 2 := by
      rw [card_neighborFinset_eq_degree, hdeg2]
    have hmem1 : f 1 ∈ H.neighborFinset (f 0) := (mem_neighborFinset H (f 0) (f 1)).mpr (hf_adj 0)
    have hmem_m1 : f (m - 1) ∈ H.neighborFinset (f 0) :=
      (mem_neighborFinset H (f 0) (f (m - 1))).mpr hadj_m1
    have hne_1_m1 : f 1 ≠ f (m - 1) := by
      intro h
      have := hf_inj_m 1 (m - 1) (by omega) (by omega) h
      omega
    have hnf0 : H.neighborFinset (f 0) = {f 1, f (m - 1)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne_1_m1, hhd0]
    have hadj_next : H.Adj (f 0) (f (m + 1)) := by
      rw [← hfm0]
      exact hf_adj m
    have hmem_next : f (m + 1) ∈ H.neighborFinset (f 0) :=
      (mem_neighborFinset H (f 0) (f (m + 1))).mpr hadj_next
    rw [hnf0, Finset.mem_insert, Finset.mem_singleton] at hmem_next
    rcases hmem_next with h | h
    · exact h
    · exfalso
      have hne2 : f (m + 1) ≠ f (m - 1) := by
        have : m + 1 = (m - 1) + 2 := by omega
        rw [this]
        exact hf_ne_two (m - 1)
      exact hne2 h
  have hwalk_per : ∀ n, walk (n + m) = walk n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_add]
      ext <;> simp [f, hf_snd, hfm0, hfm1, hf0, hf1]
    | succ k ih =>
      rw [Nat.add_right_comm k 1 m]
      exact congrArg (fun pq : V × V => (pq.2, nextV pq.1 pq.2)) ih
  have hf_per : ∀ n, f (n + m) = f n := fun n => congrArg Prod.fst (hwalk_per n)
  let S : Finset V := (Finset.range m).image f
  have hS_sub : S ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact hf_comp n
  have hS_closed : ∀ u ∈ S, ∀ w : V, H.Adj u w → w ∈ S := by
    intro u hu w huw
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hadj_m1 : H.Adj (f 0) (f (m - 1)) := by
        rw [← hfm0]
        have : m - 1 + 1 = m := by omega
        conv_lhs => rw [← this]
        exact (hf_adj (m - 1)).symm
      have hhd0 : (H.neighborFinset (f 0)).card = 2 := by
        rw [card_neighborFinset_eq_degree, hdeg2]
      have hmem1 : f 1 ∈ H.neighborFinset (f 0) := (mem_neighborFinset H (f 0) (f 1)).mpr (hf_adj 0)
      have hmem_m1 : f (m - 1) ∈ H.neighborFinset (f 0) :=
        (mem_neighborFinset H (f 0) (f (m - 1))).mpr hadj_m1
      have hne_1_m1 : f 1 ≠ f (m - 1) := by
        intro h
        have := hf_inj_m 1 (m - 1) (by omega) (by omega) h
        omega
      have hnf0 : H.neighborFinset (f 0) = {f 1, f (m - 1)} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hne_1_m1, hhd0]
      have hwmem : w ∈ H.neighborFinset (f 0) := (mem_neighborFinset H (f 0) w).mpr huw
      rw [hnf0, Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hk1 : 1 ≤ k := by omega
      rcases hf_nbrs k hk1 w huw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkm : k + 1 < m
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkm, rfl⟩
        · have hkeq : k + 1 = m := by omega
          rw [hkeq, hfm0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
  have hK_sub : K ⊆ S := by
    intro x hx
    have hmk : H.connectedComponentMk x = H.connectedComponentMk v0 := by
      rw [(Finset.mem_filter.mp hx).2]
      exact hv0.symm
    have hreach : H.Reachable v0 x := SimpleGraph.ConnectedComponent.exact hmk.symm
    obtain ⟨w⟩ := hreach
    have hv0S : v0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, hf0⟩
    have hwalk_mem : ∀ {a b : V} (p : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons u v z huv _ ih => exact ih (hS_closed u ha v huv)
    exact hwalk_mem w hv0S
  have hSK : S = K := Finset.Subset.antisymm hS_sub hK_sub
  have hm_card : m = K.card := by
    rw [← hSK]
    symm
    calc S.card = (Finset.range m).card := by
          refine Finset.card_image_of_injOn ?_
          intro i hi j hj heq
          rw [Finset.coe_range, Set.mem_Iio] at hi hj
          exact hf_inj_m i j hi hj heq
      _ = m := Finset.card_range m
  refine ⟨hK3, ?_⟩
  let _ : NeZero K.card := ⟨by omega⟩
  let toFun : ZMod K.card → K := fun t => ⟨f t.val, hf_comp t.val⟩
  have hinj : Function.Injective toFun := by
    intro t1 t2 heq
    have hv : f t1.val = f t2.val := congrArg Subtype.val heq
    have hval := hf_inj_m t1.val t2.val
      ((ZMod.val_lt t1).trans_eq hm_card.symm) ((ZMod.val_lt t2).trans_eq hm_card.symm) hv
    exact ZMod.val_injective K.card hval
  have hsurj : Function.Surjective toFun := by
    rintro ⟨x, hx⟩
    have hxS : x ∈ S := hSK.symm ▸ hx
    rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    refine ⟨(i : ZMod K.card), Subtype.ext ?_⟩
    have hval : ((i : ZMod K.card)).val = i := ZMod.val_natCast_of_lt (hi.trans_eq hm_card)
    dsimp only [toFun]
    rw [hval]
  let e : ZMod K.card ≃ K := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  refine ⟨e, fun t1 t2 => ?_⟩
  have he : ∀ t : ZMod K.card, (e t).1 = f t.val := fun _ => rfl
  rw [he t1, he t2]
  have hsucc : ∀ t : ZMod K.card, f (t + 1).val = f (t.val + 1) := by
    intro t
    have hlt : t.val < K.card := ZMod.val_lt t
    by_cases hlast : t.val + 1 < K.card
    · have hval : (t + 1).val = t.val + 1 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val t]
        have : ((t.val : ZMod K.card) + 1) = ((t.val + 1 : ℕ) : ZMod K.card) := by push_cast; ring
        rw [this, ZMod.val_natCast_of_lt hlast]
      rw [hval]
    · have heq : t.val + 1 = K.card := by omega
      have hz : t + 1 = 0 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val t]
        have : ((t.val : ZMod K.card) + 1) = ((K.card : ℕ) : ZMod K.card) := by
          have hc := congrArg (fun x : ℕ => (x : ZMod K.card)) heq
          push_cast at hc
          exact hc
        rw [this, ZMod.natCast_self]
      rw [hz, ZMod.val_zero, heq, ← hm_card, hfm0]
  constructor
  · intro hadj
    by_cases ht1 : t1.val = 0
    · have ht1z : t1 = 0 := ZMod.val_injective K.card (by rw [ht1, ZMod.val_zero])
      subst ht1z
      rw [ZMod.val_zero] at hadj
      have hadj_m1 : H.Adj (f 0) (f (m - 1)) := by
        rw [← hfm0]
        have : m - 1 + 1 = m := by omega
        conv_lhs => rw [← this]
        exact (hf_adj (m - 1)).symm
      have hhd0 : (H.neighborFinset (f 0)).card = 2 := by
        rw [card_neighborFinset_eq_degree, hdeg2]
      have hmem1 : f 1 ∈ H.neighborFinset (f 0) :=
        (mem_neighborFinset H (f 0) (f 1)).mpr (hf_adj 0)
      have hmem_m1 : f (m - 1) ∈ H.neighborFinset (f 0) :=
        (mem_neighborFinset H (f 0) (f (m - 1))).mpr hadj_m1
      have hne_1_m1 : f 1 ≠ f (m - 1) := by
        intro h
        have := hf_inj_m 1 (m - 1) (by omega) (by omega) h
        omega
      have hnf0 : H.neighborFinset (f 0) = {f 1, f (m - 1)} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hne_1_m1, hhd0]
      have hmem2 : f t2.val ∈ H.neighborFinset (f 0) :=
        (mem_neighborFinset H (f 0) (f t2.val)).mpr hadj
      rw [hnf0, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h1 | hm1
      · left
        have hv : t2.val = 1 :=
          hf_inj_m t2.val 1 ((ZMod.val_lt t2).trans_eq hm_card.symm) (by omega) h1
        apply ZMod.val_injective K.card
        rw [hv, zero_add]
        simpa using (ZMod.val_natCast_of_lt (n := K.card) (a := 1) (by omega)).symm
      · right
        have hv : t2.val = m - 1 :=
          hf_inj_m t2.val (m - 1) ((ZMod.val_lt t2).trans_eq hm_card.symm) (by omega) hm1
        apply ZMod.val_injective K.card
        rw [hv, hm_card, zero_sub]
        have hneg : (-1 : ZMod K.card) = ((K.card - 1 : ℕ) : ZMod K.card) := by
          have : ((K.card - 1 : ℕ) : ZMod K.card) + 1 = 0 := by
            have h1 : K.card - 1 + 1 = K.card := by omega
            have : (((K.card - 1 : ℕ) : ZMod K.card) + 1) = ((K.card : ℕ) : ZMod K.card) := by
              rw [← h1]; push_cast; ring
            rw [this, ZMod.natCast_self]
          exact (eq_neg_of_add_eq_zero_left this).symm
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    · have hge1 : 1 ≤ t1.val := Nat.one_le_iff_ne_zero.mpr ht1
      rcases hf_nbrs t1.val hge1 (f t2.val) hadj with hprev | hnext
      · right
        have hv : t2.val = t1.val - 1 :=
          hf_inj_m t2.val (t1.val - 1) ((ZMod.val_lt t2).trans_eq hm_card.symm)
            (by have := ZMod.val_lt t1; omega) hprev
        apply ZMod.val_injective K.card
        rw [hv]
        conv_rhs => rw [← ZMod.natCast_zmod_val t1]
        have : ((t1.val : ZMod K.card) - 1) = ((t1.val - 1 : ℕ) : ZMod K.card) := by
          have h1 : t1.val - 1 + 1 = t1.val := by omega
          have h2 : ((t1.val - 1 : ℕ) : ZMod K.card) + 1 = (t1.val : ZMod K.card) := by
            rw [← h1]; push_cast; ring
          exact (eq_sub_of_add_eq h2).symm
        rw [this, ZMod.val_natCast_of_lt (by have := ZMod.val_lt t1; omega)]
      · left
        rw [← hsucc t1] at hnext
        have hv : t2.val = (t1 + 1).val :=
          hf_inj_m t2.val (t1 + 1).val ((ZMod.val_lt t2).trans_eq hm_card.symm)
            ((ZMod.val_lt (t1 + 1)).trans_eq hm_card.symm) hnext
        exact ZMod.val_injective K.card hv
  · rintro (rfl | rfl)
    · rw [hsucc t1]
      exact hf_adj t1.val
    · have h1 : t1 = (t1 - 1) + 1 := by ring
      conv_lhs => rw [h1]
      rw [hsucc (t1 - 1)]
      exact (hf_adj (t1 - 1).val).symm

/-- Proposition 9.3: if `q > 2` is even, `q - 2` is not a rational square, and
`C : Matrix (Fin (q^2 + q + 3)) (Fin (q^2 + q + 3)) ℚ` is symmetric, binary, has row sum
`q + 1`, and `(C * C) i j ≤ 1` for `i ≠ j`, then `q - 3 ≤ Matrix.trace C`. -/
theorem prop_9_3_trace_bound (q : ℕ) (hq2 : 2 < q) (hq_even : Even q)
    (hnsq : ¬ IsSquare ((q : ℚ) - 2))
    (C : Matrix (Fin (q ^ 2 + q + 3)) (Fin (q ^ 2 + q + 3)) ℚ)
    (hCsym : C.transpose = C)
    (hCbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hCrow : ∀ i, ∑ j, C i j = (q : ℚ) + 1)
    (hCgram : ∀ i j, i ≠ j → (C * C) i j ≤ 1) :
    (q : ℚ) - 3 ≤ Matrix.trace C := by
  classical
  let N := q ^ 2 + q + 3
  let V := Fin N
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let Z' : Matrix V V ℚ := (q : ℚ) • (1 : Matrix V V ℚ) + J - C * C
  let C_nat : Matrix V V ℕ := Matrix.of fun i j => if C i j = 1 then 1 else 0
  have hC_cast : ∀ i j, (C_nat i j : ℚ) = C i j := fun i j => by
    simp only [C_nat, Matrix.of_apply]
    rcases hCbin i j with h | h <;> simp [h]
  have hC_nat_bin : ∀ i j, C_nat i j = 0 ∨ C_nat i j = 1 := fun i j => by
    simp only [C_nat, Matrix.of_apply]
    split_ifs <;> simp
  have hC_nat_sym : ∀ i j, C_nat i j = C_nat j i := fun i j => by
    have h := congrFun (congrFun hCsym i) j
    simp only [Matrix.transpose_apply] at h
    simp only [C_nat, Matrix.of_apply, h]
  have hC_nat_col : ∀ j, ∑ i : V, C_nat i j = q + 1 := fun j => by
    have hq : (∑ i : V, (C_nat i j : ℚ)) = (q : ℚ) + 1 := by
      have hsym_sum : (∑ i : V, C i j) = ∑ i : V, C j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := congrFun (congrFun hCsym j) i
        simpa [Matrix.transpose_apply] using h
      simp_rw [hC_cast, hsym_sum]
      exact hCrow j
    exact_mod_cast hq
  have hC2_diag : ∀ i : V, (C * C) i i = (q : ℚ) + 1 := by
    intro i
    rw [Matrix.mul_apply]
    have hterm : ∀ k : V, C i k * C k i = C i k := by
      intro k
      have hsym : C k i = C i k := by
        have h := congrFun (congrFun hCsym k) i
        simpa [Matrix.transpose_apply] using h.symm
      rw [hsym]
      rcases hCbin i k with h | h <;> simp [h]
    simp_rw [hterm]
    exact hCrow i
  have hZ'_diag : ∀ i : V, Z' i i = 0 := fun i => by
    simp [Z', J, hC2_diag i]
  have hZ'_sym : Z'.transpose = Z' := by
    simp only [Z', Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, hCsym]
    have hJT : J.transpose = J := by ext i j; simp [J]
    rw [hJT]
  have hZ'_bin : ∀ i j : V, Z' i j = 0 ∨ Z' i j = 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; left; exact hZ'_diag i
    · have hC2_nat : (C * C) i j = ((∑ k : V, C_nat i k * C_nat k j : ℕ) : ℚ) := by
        rw [Matrix.mul_apply, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, hC_cast, hC_cast]
      have hle1 : (∑ k : V, C_nat i k * C_nat k j) ≤ 1 := by
        have h := hCgram i j hij
        rw [hC2_nat] at h
        exact_mod_cast h
      have hval : Z' i j = 1 - ((∑ k : V, C_nat i k * C_nat k j : ℕ) : ℚ) := by
        simp [Z', J, hij, hC2_nat]
      rw [hval]
      interval_cases (∑ k : V, C_nat i k * C_nat k j) <;> simp
  have hZ'_row : ∀ i : V, ∑ j : V, Z' i j = 2 := by
    intro i
    have hC2_row : ∑ j : V, (C * C) i j = ((q : ℚ) + 1) ^ 2 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k : V, ∑ j : V, C i k * C k j
          = ∑ k : V, C i k * ∑ j : V, C k j :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k : V, C i k * ((q : ℚ) + 1) :=
            Finset.sum_congr rfl fun k _ => by rw [hCrow k]
        _ = (∑ k : V, C i k) * ((q : ℚ) + 1) := (Finset.sum_mul _ _ _).symm
        _ = ((q : ℚ) + 1) ^ 2 := by rw [hCrow]; ring
    simp only [Z', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      J, Matrix.of_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hC2_row]
    have hI : (∑ j : V, (q : ℚ) * (if i = j then 1 else 0)) = (q : ℚ) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp
    have hJ : (∑ _j : V, (1 : ℚ)) = (q : ℚ) ^ 2 + (q : ℚ) + 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hI, hJ]
    ring
  have hCJ : C * J = ((q : ℚ) + 1) • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hCrow i
  have hJC : J * C = ((q : ℚ) + 1) • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul]
    have hsym : ∀ k, C k j = C j k := fun k => by
      have h := congrFun (congrFun hCsym j) k
      simpa [Matrix.transpose_apply] using h
    simp_rw [hsym]
    rw [hCrow j, mul_one]
  have hCZ'_comm : C * Z' = Z' * C := by
    change C * ((q : ℚ) • 1 + J - C * C) = ((q : ℚ) • 1 + J - C * C) * C
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hCJ, hJC, Matrix.mul_assoc]
  let H : SimpleGraph V :=
    { Adj := fun i j => Z' i j = 1
      symm := ⟨fun i j h => by
        have ht := congrFun (congrFun hZ'_sym j) i
        simpa [Matrix.transpose_apply, h] using ht.symm⟩
      loopless := ⟨fun i h => by rw [hZ'_diag i] at h; norm_num at h⟩ }
  have hdeg2 : ∀ i : V, H.degree i = 2 := by
    intro i
    have hsum : (∑ j : V, Z' i j) = (H.degree i : ℚ) := by
      have hterm : ∀ j : V, Z' i j = if H.Adj i j then (1 : ℚ) else 0 := fun j => by
        rcases hZ'_bin i j with h | h
        · have hn : ¬ H.Adj i j := by change Z' i j ≠ 1; rw [h]; norm_num
          simp [h, hn]
        · have ha : H.Adj i j := h
          simp [h, ha]
      simp_rw [hterm]
      rw [Finset.sum_boole, ← card_neighborFinset_eq_degree]
      congr 2; ext j; simp
    rw [hZ'_row i] at hsum
    exact_mod_cast hsum.symm
  let comp : V → Finset V := fun i =>
    Finset.univ.filter fun j => H.connectedComponentMk j = H.connectedComponentMk i
  have hcomp_mem : ∀ i : V, i ∈ comp i := fun i => by simp [comp]
  have hcomp_pos : ∀ i : V, 0 < (comp i).card := fun i =>
    Finset.card_pos.mpr ⟨i, hcomp_mem i⟩
  have hcomp_eq : ∀ {i j : V}, H.connectedComponentMk i = H.connectedComponentMk j →
      comp i = comp j := by
    intro i j h
    dsimp only [comp]
    ext k
    simp [h]
  let E : Matrix V V ℚ := Matrix.of fun i j =>
    if H.connectedComponentMk i = H.connectedComponentMk j then 1 / ((comp i).card : ℚ) else 0
  have hET : E.transpose = E := by
    ext i j
    simp only [Matrix.transpose_apply, E, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rw [hcomp_eq h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hE_row : ∀ i : V, ∑ j : V, E i j = 1 := by
    intro i
    have hsum : ∑ j : V, E i j = ∑ j ∈ comp i, (1 / ((comp i).card : ℚ)) := by
      dsimp only [E]
      simp only [Matrix.of_apply]
      rw [← Finset.sum_filter (p := fun j => H.connectedComponentMk i = H.connectedComponentMk j)]
      have hset : (Finset.univ.filter fun j =>
          H.connectedComponentMk i = H.connectedComponentMk j) = comp i := by
        ext j
        dsimp only [comp]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm
      rw [hset]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hne : ((comp i).card : ℚ) ≠ 0 := by
      have := hcomp_pos i
      positivity
    field_simp
  have hE_idem : E * E = E := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : H.connectedComponentMk i = H.connectedComponentMk j
    · have hterm : ∀ k : V, E i k * E k j =
          if k ∈ comp i then (1 / ((comp i).card : ℚ)) ^ 2 else 0 := by
        intro k
        by_cases hk : k ∈ comp i
        · have hmk_ik : H.connectedComponentMk i = H.connectedComponentMk k :=
            (Finset.mem_filter.mp hk).2.symm
          have hmk_kj : H.connectedComponentMk k = H.connectedComponentMk j := hmk_ik.symm.trans hij
          have hck : comp k = comp i := hcomp_eq hmk_ik.symm
          dsimp only [E]
          simp only [Matrix.of_apply, hmk_ik, hmk_kj, ↓reduceIte, hck, sq]
          simp [hk]
        · have hmk_ik : H.connectedComponentMk i ≠ H.connectedComponentMk k := fun h =>
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
          dsimp only [E]
          rw [Matrix.of_apply, ite_eq_right hmk_ik, zero_mul, ite_eq_right hk]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hne : ((comp i).card : ℚ) ≠ 0 := by have := hcomp_pos i; positivity
      simp only [E, Matrix.of_apply, hij, ↓reduceIte]
      field_simp
    · have hterm : ∀ k : V, E i k * E k j = 0 := by
        intro k
        simp only [E, Matrix.of_apply]
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hij
        · simp
        · simp
        · simp
      simp_rw [hterm, Finset.sum_const_zero]
      dsimp only [E]
      rw [Matrix.of_apply, ite_eq_right hij]
  have hZ'E : Z' * E = (2 : ℚ) • E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ k : V, Z' i k * E k j = Z' i k * E i j := by
      intro k
      by_cases hzk : Z' i k = 0
      · simp [hzk]
      · have h1 : Z' i k = 1 := (hZ'_bin i k).resolve_left hzk
        have hadj : H.Adj i k := h1
        have hmk : H.connectedComponentMk i = H.connectedComponentMk k :=
          SimpleGraph.ConnectedComponent.sound hadj.reachable
        have hcomp_ik : comp i = comp k := hcomp_eq hmk
        have hE : E k j = E i j := by
          simp only [E, Matrix.of_apply, hcomp_ik, hmk]
        rw [hE]
    simp_rw [hterm, ← Finset.sum_mul, hZ'_row i]
  have hCE_const : ∀ i k j : V, H.connectedComponentMk i = H.connectedComponentMk k →
      (C * E) i j = (C * E) k j := by
    intro i k j hik
    let x : V → ℚ := fun v => (C * E) v j
    have hx_eig : ∀ v : V, ∑ w : V, Z' v w * x w = 2 * x v := by
      intro v
      have h1 : (Z' * (C * E)) v j = ((2 : ℚ) • (C * E)) v j := by
        have hmat : Z' * (C * E) = (2 : ℚ) • (C * E) := by
          rw [← Matrix.mul_assoc, ← hCZ'_comm, Matrix.mul_assoc, hZ'E, Matrix.mul_smul]
        rw [hmat]
      simpa [x, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using h1
    have hx_nbr : ∀ v : V, ∑ w ∈ H.neighborFinset v, x w = 2 * x v := by
      intro v
      have h1 := hx_eig v
      have hterm : ∀ w : V, Z' v w * x w =
          if w ∈ H.neighborFinset v then x w else 0 := fun w => by
        rcases hZ'_bin v w with h0 | h1'
        · have hn : w ∉ H.neighborFinset v := by
            rw [mem_neighborFinset]; change Z' v w ≠ 1; rw [h0]; norm_num
          simp [h0, hn]
        · have ha : w ∈ H.neighborFinset v := (mem_neighborFinset H v w).mpr h1'
          simp [h1', ha]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter] at h1
      exact h1
    let K := comp i
    obtain ⟨vmax, hvmax_mem, hvmax⟩ := K.exists_max_image x ⟨i, hcomp_mem i⟩
    have hclosed : ∀ u ∈ K, x u = x vmax → ∀ w : V, H.Adj u w → x w = x vmax := by
      intro u hu hxu w huw
      have hnw : (H.neighborFinset u).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨w1, w2, hw12, hnf⟩ := Finset.card_eq_two.mp hnw
      have hsum : x w1 + x w2 = 2 * x vmax := by
        have h := hx_nbr u
        rw [hnf, Finset.sum_pair hw12, hxu] at h
        exact h
      have hw1K : w1 ∈ K := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← (Finset.mem_filter.mp hu).2]
        exact SimpleGraph.ConnectedComponent.sound
          ((mem_neighborFinset H u w1).mp
            (hnf ▸ Finset.mem_insert_self w1 {w2})).symm.reachable
      have hw2K : w2 ∈ K := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← (Finset.mem_filter.mp hu).2]
        exact SimpleGraph.ConnectedComponent.sound
          ((mem_neighborFinset H u w2).mp
            (hnf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).symm.reachable
      have hle1 : x w1 ≤ x vmax := hvmax w1 hw1K
      have hle2 : x w2 ≤ x vmax := hvmax w2 hw2K
      have hw1eq : x w1 = x vmax := by linarith
      have hw2eq : x w2 = x vmax := by linarith
      have hwmem : w ∈ H.neighborFinset u := (mem_neighborFinset H u w).mpr huw
      rw [hnf, Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl <;> assumption
    have hwalk_eq : ∀ {a b : V} (p : H.Walk a b), a ∈ K → x a = x vmax → x b = x vmax := by
      intro a b p ha hxa
      induction p with
      | nil => exact hxa
      | @cons u v z huv _ ih =>
        have hvK : v ∈ K := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← (Finset.mem_filter.mp ha).2]
          exact SimpleGraph.ConnectedComponent.sound huv.symm.reachable
        exact ih hvK (hclosed u ha hxa v huv)
    have hK_eq : ∀ v ∈ K, x v = x vmax := by
      intro v hv
      have hmk : H.connectedComponentMk vmax = H.connectedComponentMk v := by
        rw [(Finset.mem_filter.mp hvmax_mem).2, (Finset.mem_filter.mp hv).2]
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hmk
      exact hwalk_eq p hvmax_mem rfl
    have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik.symm⟩
    change x i = x k
    rw [hK_eq i (hcomp_mem i), hK_eq k hkK]
  have hECE : E * (C * E) = C * E := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : V, E i k * (C * E) k j = E i k * (C * E) i j := by
      intro k
      by_cases he : E i k = 0
      · simp [he]
      · have hmk : H.connectedComponentMk i = H.connectedComponentMk k := by
          by_contra hne
          apply he
          dsimp only [E]
          rw [Matrix.of_apply, ite_eq_right hne]
        rw [hCE_const i k j hmk]
    simp_rw [hterm, ← Finset.sum_mul, hE_row i, one_mul]
  have hCE_comm : C * E = E * C := by
    have hsym : (E * (C * E)).transpose = E * (C * E) := by
      simp only [Matrix.transpose_mul, hET, hCsym, Matrix.mul_assoc]
    have h1 : (C * E).transpose = E * C := by simp only [Matrix.transpose_mul, hET, hCsym]
    rw [hECE] at hsym
    rw [← h1, hsym]
  let P0 : Matrix V V ℚ := (1 / (N : ℚ)) • J
  let P : Matrix V V ℚ := E - P0
  have hNpos : (N : ℚ) ≠ 0 := by positivity
  have hEP0 : E * P0 = P0 := by
    ext i j
    simp only [P0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, J,
      Matrix.of_apply, mul_one]
    rw [← Finset.sum_mul, hE_row i, one_mul]
  have hP0E : P0 * E = P0 := by
    ext i j
    simp only [P0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, J,
      Matrix.of_apply, mul_one]
    have hcol : ∑ k : V, E k j = 1 := by
      have hsym : ∀ k : V, E k j = E j k := fun k => by
        have h := congrFun (congrFun hET j) k
        simpa [Matrix.transpose_apply] using h
      simp_rw [hsym]
      exact hE_row j
    rw [← Finset.mul_sum, hcol, mul_one]
  have hP0_idem : P0 * P0 = P0 := by
    ext i j
    simp only [P0, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, J, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [show Fintype.card V = N from Fintype.card_fin N]
    field_simp
  have hP_idem : P * P = P := by
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, hE_idem, hEP0, hP0E, hP0_idem]
    abel
  have hCP_comm : C * P = P * C := by
    have hCP0 : C * P0 = P0 * C := by
      simp only [P0, Matrix.mul_smul, Matrix.smul_mul, hCJ, hJC]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, hCE_comm, hCP0]
  have hC2P : C * C * P = ((q : ℚ) - 2) • P := by
    have hCC : C * C = (q : ℚ) • 1 + J - Z' := by simp [Z']
    have hJP0 : J * P0 = J := by
      ext i j
      simp only [P0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, J,
        Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show Fintype.card V = N from Fintype.card_fin N]
      field_simp
    have hJE : J * E = J := by
      ext i j
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]
      have hcol : ∑ k : V, E k j = 1 := by
        have hsym : ∀ k : V, E k j = E j k := fun k => by
          have h := congrFun (congrFun hET j) k
          simpa [Matrix.transpose_apply] using h
        simp_rw [hsym]
        exact hE_row j
      exact hcol
    have hJP : J * P = 0 := by simp [P, Matrix.mul_sub, hJE, hJP0]
    have hZ'P0 : Z' * P0 = (2 : ℚ) • P0 := by
      ext i j
      simp only [P0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, J,
        Matrix.of_apply, mul_one]
      rw [← Finset.sum_mul, hZ'_row i]
    have hZ'P : Z' * P = (2 : ℚ) • P := by
      simp only [P, Matrix.mul_sub, hZ'E, hZ'P0, smul_sub]
    rw [hCC, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hJP, add_zero, hZ'P,
      sub_smul]
  have hnsq_mul : ∀ r : ℚ, r * r ≠ (q : ℚ) - 2 := fun r hr => hnsq ⟨r, hr.symm⟩
  have htr_CP : (C * P).trace = 0 :=
    matrix_trace_mul_proj_eq_zero C P ((q : ℚ) - 2) hnsq_mul hP_idem hCP_comm hC2P
  have htr_CE : (C * E).trace = (q : ℚ) + 1 := by
    have hsub : (C * P).trace = (C * E).trace - (C * P0).trace := by
      simp [P, Matrix.mul_sub, Matrix.trace_sub]
    have htr_CP0 : (C * P0).trace = (q : ℚ) + 1 := by
      simp only [P0, Matrix.mul_smul, hCJ, smul_smul, Matrix.trace, Matrix.diag_apply,
        Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one, Finset.sum_const,
        Finset.card_univ]
      rw [nsmul_eq_mul, show Fintype.card V = N from Fintype.card_fin N]
      field_simp
    linarith
  -- Decompose over connected components of H
  let K_of : H.ConnectedComponent → Finset V := fun c =>
    Finset.univ.filter fun v => H.connectedComponentMk v = c
  have hpart : ∀ g : V → ℚ,
      ∑ v : V, g v = ∑ c : H.ConnectedComponent, ∑ v ∈ K_of c, g v := by
    intro g
    rw [← Finset.sum_fiberwise (Finset.univ : Finset V) H.connectedComponentMk g]
  have hcomp_bound : ∀ c : H.ConnectedComponent,
      ∃ r_c : ℚ,
        (∑ v ∈ K_of c, (C * E) v v = r_c) ∧
        (∑ v ∈ K_of c, (1 : ℚ)) ≤
          (∑ v ∈ K_of c, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) + 4 * r_c := by
    intro c
    obtain ⟨hK3, e, he⟩ := two_regular_component_cycle H hdeg2 c
    let s := (K_of c).card
    have hs_pos : 0 < s := by
      obtain ⟨v0, hv0⟩ := c.exists_rep
      exact Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
    let _ : NeZero s := ⟨by omega⟩
    let D : Matrix (ZMod s) (ZMod s) ℚ := Matrix.of fun t1 t2 => C (e t1).1 (e t2).1
    have hDsym : D.transpose = D := by
      ext t1 t2
      have h := congrFun (congrFun hCsym (e t2).1) (e t1).1
      dsimp only [D]
      simpa [Matrix.transpose_apply] using h.symm
    have hDbin : ∀ t1 t2, D t1 t2 = 0 ∨ D t1 t2 = 1 := fun t1 t2 => hCbin _ _
    have hDcomm : D * cycleAdj s = cycleAdj s * D := by
      ext t1 t2
      have hZ_block : ∀ t1 t2 : ZMod s, Z' (e t1).1 (e t2).1 = cycleAdj s t1 t2 := by
        intro a b
        rcases hZ'_bin (e a).1 (e b).1 with h0 | h1
        · have hn : ¬ H.Adj (e a).1 (e b).1 := by
            change Z' (e a).1 (e b).1 ≠ 1; rw [h0]; norm_num
          rw [he a b] at hn
          simp [cycleAdj, h0, hn]
        · have ha : H.Adj (e a).1 (e b).1 := h1
          rw [he a b] at ha
          simp [cycleAdj, h1, ha]
      have hZ_zero : ∀ t : ZMod s, ∀ w : V, w ∉ K_of c → Z' (e t).1 w = 0 := by
        intro t w hw
        by_contra hne
        have h1 : Z' (e t).1 w = 1 := (hZ'_bin _ _).resolve_left hne
        have hadj : H.Adj (e t).1 w := h1
        have hmk : H.connectedComponentMk w = c := by
          rw [← (Finset.mem_filter.mp (e t).2).2]
          exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩)
      have hZ_zero' : ∀ w : V, ∀ t : ZMod s, w ∉ K_of c → Z' w (e t).1 = 0 := by
        intro w t hw
        have ht := congrFun (congrFun hZ'_sym (e t).1) w
        simpa [Matrix.transpose_apply, hZ_zero t w hw] using ht
      have hL : (D * cycleAdj s) t1 t2 = (C * Z') (e t1).1 (e t2).1 := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hsum_K : ∑ w : V, C (e t1).1 w * Z' w (e t2).1 =
            ∑ w ∈ K_of c, C (e t1).1 w * Z' w (e t2).1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (K_of c))]
          intro w _ hw
          rw [hZ_zero' w t2 hw, mul_zero]
        rw [hsum_K]
        rw [← Finset.sum_coe_sort (K_of c)]
        exact Fintype.sum_equiv e (fun a => D t1 a * cycleAdj s a t2)
          (fun w : K_of c => C (e t1).1 w.1 * Z' w.1 (e t2).1) fun a => by
            dsimp only [D, Matrix.of_apply]; rw [hZ_block]
      have hR : (cycleAdj s * D) t1 t2 = (Z' * C) (e t1).1 (e t2).1 := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hsum_K : ∑ w : V, Z' (e t1).1 w * C w (e t2).1 =
            ∑ w ∈ K_of c, Z' (e t1).1 w * C w (e t2).1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (K_of c))]
          intro w _ hw
          rw [hZ_zero t1 w hw, zero_mul]
        rw [hsum_K]
        rw [← Finset.sum_coe_sort (K_of c)]
        exact Fintype.sum_equiv e (fun a => cycleAdj s t1 a * D a t2)
          (fun w : K_of c => Z' (e t1).1 w.1 * C w.1 (e t2).1) fun a => by
            dsimp only [D, Matrix.of_apply]; rw [hZ_block]
      rw [hL, hR, hCZ'_comm]
    obtain ⟨r_c, hr_c, htrans⟩ := lemma_9_2_cycle_transitions hK3 D hDsym hDbin hDcomm
    refine ⟨r_c, ?_, ?_⟩
    · have hdiag_eq : ∀ v ∈ K_of c, (C * E) v v = r_c / (s : ℚ) := by
        intro v hv
        obtain ⟨t, ht⟩ := e.surjective ⟨v, hv⟩
        have hvt : v = (e t).1 := congrArg Subtype.val ht.symm
        subst hvt
        rw [Matrix.mul_apply]
        have hsum_K : ∑ w : V, C (e t).1 w * E w (e t).1 =
            ∑ w ∈ K_of c, C (e t).1 w * (1 / (s : ℚ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ (K_of c))]
          · refine Finset.sum_congr rfl fun w hw => ?_
            have hmk : H.connectedComponentMk w = H.connectedComponentMk (e t).1 := by
              rw [(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp (e t).2).2]
            have hcomp_w : (comp w).card = s := by
              congr 1; ext z; dsimp only [comp, K_of]
              simp [(Finset.mem_filter.mp hw).2]
            dsimp only [E]
            rw [Matrix.of_apply, ite_eq_left hmk, hcomp_w]
          · intro w _ hw
            have hmk : H.connectedComponentMk w ≠ H.connectedComponentMk (e t).1 := by
              intro h
              apply hw
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp (e t).2).2⟩
            dsimp only [E]
            rw [Matrix.of_apply, ite_eq_right hmk, mul_zero]
        rw [hsum_K, ← Finset.sum_mul, ← Finset.sum_coe_sort (K_of c)]
        have hsum_D : ∑ w : K_of c, C (e t).1 w.1 = r_c := by
          rw [← hr_c t]
          symm
          refine Fintype.sum_equiv e _ _ fun t2 => rfl
        rw [hsum_D]
        ring
      rw [Finset.sum_congr rfl hdiag_eq, Finset.sum_const, nsmul_eq_mul]
      have hs0 : (s : ℚ) ≠ 0 := by positivity
      change (s : ℚ) * (r_c / (s : ℚ)) = r_c
      field_simp
    · -- Parity bound (9.2) on each vertex of K_of c
      have h92 : ∀ t : ZMod s,
          (1 : ℚ) ≤ ((∑ w : V, C_nat (e t).1 w * C_nat w w : ℕ) : ℚ) +
            if D (t - 1) t ≠ D t (t + 1) then 1 else 0 := by
        intro t
        set v := (e t).1
        set m_v := ∑ w : V, C_nat v w * C_nat w w
        by_cases hm0 : m_v = 0
        · have hC3_nat : (C_nat * C_nat * C_nat) v v % 2 = m_v % 2 := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            have hsplit : (∑ w : V, ∑ x : V, C_nat v w * C_nat w x * C_nat x v) =
                (∑ w : V, C_nat v w * C_nat w w * C_nat w v) +
                ∑ w : V, ∑ x ∈ Finset.univ.erase w, C_nat v w * C_nat w x * C_nat x v := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
            have hdiag : (∑ w : V, C_nat v w * C_nat w w * C_nat w v) = m_v := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [hC_nat_sym w v]
              rcases hC_nat_bin v w with h | h <;> simp [h]
            have hoff : Even (∑ w : V, ∑ x ∈ Finset.univ.erase w,
                C_nat v w * C_nat w x * C_nat x v) := by
              let g : V → V → ℕ := fun w x => C_nat v w * C_nat w x * C_nat x v
              have hg_sym : ∀ w x, g x w = g w x := fun w x => by
                simp only [g, hC_nat_sym v x, hC_nat_sym x w, hC_nat_sym w v]
                ring
              have hsplit2 : (∑ w : V, ∑ x ∈ Finset.univ.erase w, g w x) =
                  (∑ w : V, ∑ x : V, if w < x then g w x else 0) +
                  (∑ w : V, ∑ x : V, if x < w then g w x else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun w _ => ?_
                have h1 : (∑ x : V, if w < x then g w x else 0) =
                    ∑ x ∈ Finset.univ.erase w, if w < x then g w x else 0 := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), ite_eq_right (lt_irrefl w),
                    zero_add]
                have h2 : (∑ x : V, if x < w then g w x else 0) =
                    ∑ x ∈ Finset.univ.erase w, if x < w then g w x else 0 := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), ite_eq_right (lt_irrefl w),
                    zero_add]
                rw [h1, h2, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x hx => ?_
                rcases lt_trichotomy w x with h | rfl | h
                · have hn : ¬ x < w := lt_asymm h
                  simp [h, hn]
                · exfalso; exact (Finset.mem_erase.mp hx).1 rfl
                · have hn : ¬ w < x := lt_asymm h
                  simp [h, hn]
              have hswap : (∑ w : V, ∑ x : V, if x < w then g w x else 0) =
                  ∑ w : V, ∑ x : V, if w < x then g w x else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
                rw [hg_sym]
              rw [hsplit2, hswap]
              exact ⟨∑ w : V, ∑ x : V, if w < x then g w x else 0, rfl⟩
            have htot : (∑ w : V, ∑ x : V, C_nat v w * C_nat w x * C_nat x v) =
                m_v + ∑ w : V, ∑ x ∈ Finset.univ.erase w,
                  C_nat v w * C_nat w x * C_nat x v := by
              rw [hsplit, hdiag]
            rcases hoff with ⟨t, ht⟩
            rw [ht] at htot
            rw [htot]
            omega
          have hCZ'_eq : (C * Z') v v =
              (q : ℚ) * C v v + ((q : ℚ) + 1) - (C * C * C) v v := by
            have hmat : C * Z' = (q : ℚ) • C + ((q : ℚ) + 1) • J - C * C * C := by
              change C * ((q : ℚ) • 1 + J - C * C) = _
              simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hCJ,
                Matrix.mul_assoc]
            have hv := congrFun (congrFun hmat v) v
            simpa [J] using hv
          have hC3_cast : (C * C * C) v v = (((C_nat * C_nat * C_nat) v v : ℕ) : ℚ) := by
            simp only [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, ← hC_cast]
            rfl
          have hCZ'_cycle : (C * Z') v v = D (t - 1) t + D t (t + 1) := by
            have hZ_zero : ∀ w : V, w ∉ K_of c → Z' w v = 0 := by
              intro w hw
              by_contra hne
              have h1 : Z' w v = 1 := (hZ'_bin w v).resolve_left hne
              have hadj : H.Adj w v := h1
              have hmk : H.connectedComponentMk w = c := by
                rw [← (Finset.mem_filter.mp (e t).2).2]
                exact SimpleGraph.ConnectedComponent.sound hadj.reachable
              exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩)
            rw [Matrix.mul_apply]
            have hsum_K : ∑ w : V, C v w * Z' w v = ∑ w ∈ K_of c, C v w * Z' w v := by
              rw [← Finset.sum_subset (Finset.subset_univ (K_of c))]
              intro w _ hw
              rw [hZ_zero w hw, mul_zero]
            rw [hsum_K, ← Finset.sum_coe_sort (K_of c)]
            have hZ_block : ∀ a b : ZMod s, Z' (e a).1 (e b).1 = cycleAdj s a b := by
              intro a b
              rcases hZ'_bin (e a).1 (e b).1 with h0 | h1
              · have hn : ¬ H.Adj (e a).1 (e b).1 := by
                  change Z' (e a).1 (e b).1 ≠ 1; rw [h0]; norm_num
                rw [he a b] at hn
                simp [cycleAdj, h0, hn]
              · have ha : H.Adj (e a).1 (e b).1 := h1
                rw [he a b] at ha
                simp [cycleAdj, h1, ha]
            have hsum_Z : (∑ w : K_of c, C v w.1 * Z' w.1 v) =
                ∑ a : ZMod s, D t a * cycleAdj s a t := by
              refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
              simp only [D, Matrix.of_apply, hZ_block, v]
            rw [hsum_Z, ← Matrix.mul_apply, mul_cycleAdj_apply hK3 D t t]
            have hsym_t : D t (t - 1) = D (t - 1) t := by
              have h := congrFun (congrFun hDsym t) (t - 1)
              simpa [Matrix.transpose_apply] using h.symm
            rw [hsym_t]
          -- Since m_v = 0, (C_nat * C_nat * C_nat) v v is even, while q is even and q+1 is odd
          have hDt_odd : ∃ k : ℤ, D (t - 1) t + D t (t + 1) = (2 * k + 1 : ℚ) := by
            rcases hq_even with ⟨qt, rfl⟩
            have hC3_even : Even ((C_nat * C_nat * C_nat) v v) := by
              rw [Nat.even_iff, hC3_nat, hm0]
            rcases hC3_even with ⟨c3, hc3⟩
            rw [hC3_cast, hc3] at hCZ'_eq
            rw [hCZ'_cycle] at hCZ'_eq
            refine ⟨(qt : ℤ) * (C_nat v v : ℤ) + (qt : ℤ) - (c3 : ℤ), ?_⟩
            rw [← hC_cast v v] at hCZ'_eq
            push_cast [hCZ'_eq]
            ring
          have hne_D : D (t - 1) t ≠ D t (t + 1) := by
            intro heq
            rcases hDt_odd with ⟨k, hk⟩
            rw [heq] at hk
            rcases hDbin t (t + 1) with h0 | h1
            · rw [h0] at hk
              have h0' : (0 : ℚ) = ((2 * k + 1 : ℤ) : ℚ) := by push_cast; linarith
              have : (0 : ℤ) = 2 * k + 1 := by exact_mod_cast h0'
              omega
            · rw [h1] at hk
              have h2' : (2 : ℚ) = ((2 * k + 1 : ℤ) : ℚ) := by push_cast; linarith
              have : (2 : ℤ) = 2 * k + 1 := by exact_mod_cast h2'
              omega
          simp [m_v, hm0, hne_D]
        · have hm1 : (1 : ℚ) ≤ (m_v : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
          have hnonneg : (0 : ℚ) ≤ if D (t - 1) t ≠ D t (t + 1) then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
      have hsum_92 : (∑ v ∈ K_of c, (1 : ℚ)) ≤
          (∑ v ∈ K_of c, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) +
          ∑ t : ZMod s, (if D (t - 1) t ≠ D t (t + 1) then (1 : ℚ) else 0) := by
        have h1 : (∑ v ∈ K_of c, (1 : ℚ)) = ∑ _t : ZMod s, (1 : ℚ) := by
          rw [← Finset.sum_coe_sort (K_of c)]
          exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        have h2 : (∑ v ∈ K_of c, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) =
            ∑ t : ZMod s, ((∑ w : V, C_nat (e t).1 w * C_nat w w : ℕ) : ℚ) := by
          rw [← Finset.sum_coe_sort (K_of c)]
          exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => h92 t
      have htrans_sum : (∑ t : ZMod s, (if D (t - 1) t ≠ D t (t + 1) then (1 : ℚ) else 0)) ≤
          4 * r_c := by
        simp only [Finset.sum_boole]
        simpa using htrans
      linarith
  choose r_of hr_diag hr_bd using hcomp_bound
  have hsum_r : ∑ c : H.ConnectedComponent, r_of c = (q : ℚ) + 1 := by
    calc ∑ c : H.ConnectedComponent, r_of c
        = ∑ c : H.ConnectedComponent, ∑ v ∈ K_of c, (C * E) v v :=
          Finset.sum_congr rfl fun c _ => (hr_diag c).symm
      _ = ∑ v : V, (C * E) v v := (hpart fun v => (C * E) v v).symm
      _ = (C * E).trace := rfl
      _ = (q : ℚ) + 1 := htr_CE
  have hsum_all : (N : ℚ) ≤
      (∑ v : V, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) + 4 * ((q : ℚ) + 1) := by
    calc (N : ℚ) = ∑ _v : V, (1 : ℚ) := by simp [N, V]
      _ = ∑ c : H.ConnectedComponent, ∑ _v ∈ K_of c, (1 : ℚ) := hpart fun _ => 1
      _ ≤ ∑ c : H.ConnectedComponent,
            ((∑ v ∈ K_of c, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) + 4 * r_of c) :=
          Finset.sum_le_sum fun c _ => hr_bd c
      _ = (∑ c : H.ConnectedComponent, ∑ v ∈ K_of c,
            ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) +
          4 * ∑ c : H.ConnectedComponent, r_of c := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ v : V, ((∑ w : V, C_nat v w * C_nat w w : ℕ) : ℚ)) + 4 * ((q : ℚ) + 1) := by
          rw [← hpart, hsum_r]
  have hsum_m : (∑ v : V, ∑ w : V, C_nat v w * C_nat w w) =
      (q + 1) * (∑ w : V, C_nat w w) := by
    rw [Finset.sum_comm]
    calc ∑ w : V, ∑ v : V, C_nat v w * C_nat w w
        = ∑ w : V, (∑ v : V, C_nat v w) * C_nat w w :=
          Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ w : V, (q + 1) * C_nat w w := by simp_rw [hC_nat_col]
      _ = (q + 1) * ∑ w : V, C_nat w w := (Finset.mul_sum _ _ _).symm
  have htr_cast : Matrix.trace C = ((∑ w : V, C_nat w w : ℕ) : ℚ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => (hC_cast w w).symm
  have hnat_ineq : N ≤ (q + 1) * (∑ w : V, C_nat w w) + 4 * (q + 1) := by
    have hq_ineq : (N : ℚ) ≤
        ((q + 1 : ℕ) : ℚ) * ((∑ w : V, C_nat w w : ℕ) : ℚ) +
          4 * ((q + 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_sum] at hsum_all
      push_cast [hsum_m] at hsum_all ⊢
      exact hsum_all
    exact_mod_cast hq_ineq
  have htr_nat : q - 3 ≤ ∑ w : V, C_nat w w := by
    by_contra hlt
    have hle : ∑ w : V, C_nat w w ≤ q - 4 := by omega
    have h1 : (q + 1) * (∑ w : V, C_nat w w) + 4 * (q + 1) ≤
        (q + 1) * (q - 4) + 4 * (q + 1) := by
      gcongr
    have h2 : (q + 1) * (q - 4) + 4 * (q + 1) = (q + 1) * q := by
      zify [show 4 ≤ q by omega]
      ring
    have h3 : (q + 1) * q < N := by
      dsimp [N]
      nlinarith
    omega
  rw [htr_cast]
  have hq3 : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hq3]
  exact_mod_cast htr_nat

end Prop9_3

section Conclusion

/-- Proposition 9.3 + non-squareness of `4^k - 2` rules out any `AssumedSeq` having a
matrix completion with `tr(C) = q + 3 - 2 a`. -/
theorem no_assumed_seq_of_completion
    (hcomp : ∀ S : AssumedSeq,
      ∃ (i : ℕ) (C : Matrix (Fin ((S.q i) ^ 2 + S.q i + 3))
          (Fin ((S.q i) ^ 2 + S.q i + 3)) ℚ),
        C.transpose = C ∧
        (∀ u v, C u v = 0 ∨ C u v = 1) ∧
        (∀ u, ∑ v, C u v = (S.q i : ℚ) + 1) ∧
        (∀ u v, u ≠ v → (C * C) u v ≤ 1) ∧
        Matrix.trace C = (S.q i : ℚ) + 3 - 2 * (S.a i : ℚ)) :
    IsEmpty AssumedSeq := by
  refine ⟨fun S => ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / S.eps)
  let φ : ℕ → ℕ := fun j => j + N0
  have hφ : StrictMono φ := fun a b hab => by dsimp [φ]; omega
  let S' : AssumedSeq := S.subseq φ hφ
  obtain ⟨i, C, hCsym, hCbin, hCrow, hCgram, hCtr⟩ := hcomp S'
  have hk_pos : 1 ≤ S'.k i := S'.hk_pos i
  have hq2 : 2 < S'.q i := by
    have : 4 ^ 1 ≤ 4 ^ S'.k i := Nat.pow_le_pow_right (by norm_num) hk_pos
    simpa [AssumedSeq.q] using (by omega : 2 < 4 ^ S'.k i)
  have hq_even : Even (S'.q i) := S'.q_even i
  have hnsq : ¬ IsSquare ((S'.q i : ℚ) - 2) := by
    simpa [AssumedSeq.q] using not_isSquare_four_pow_sub_two (S'.k i) hk_pos
  have hbound := prop_9_3_trace_bound (S'.q i) hq2 hq_even hnsq C hCsym hCbin hCrow hCgram
  have ha_le : (S'.a i : ℚ) ≤ 3 := by linarith
  have ha_ge : S'.eps * (2 ^ (S'.k i) : ℚ) ≤ (S'.a i : ℚ) := S'.ha i
  have hk_ge : N0 + 1 ≤ S'.k i := by
    have := S.k_ge (i + N0)
    change i + N0 + 1 ≤ S.k (i + N0) at this
    change N0 + 1 ≤ S.k (i + N0)
    omega
  have h2_ge : (N0 : ℚ) ≤ (2 ^ (S'.k i) : ℚ) := by
    have h1 : N0 + 1 ≤ 2 ^ (S'.k i) := by
      have : S'.k i < 2 ^ (S'.k i) := Nat.lt_two_pow_self
      omega
    exact_mod_cast (by omega : N0 ≤ 2 ^ (S'.k i))
  have hmul : 3 < S'.eps * (2 ^ (S'.k i) : ℚ) := by
    have h1 : 3 < S.eps * (N0 : ℚ) := by linarith [(div_lt_iff₀ S.heps_pos).mp hN0]
    have h2 : S.eps * (N0 : ℚ) ≤ S.eps * (2 ^ (S'.k i) : ℚ) :=
      mul_le_mul_of_nonneg_left h2_ge S.heps_pos.le
    change S.eps * (2 ^ (S'.k i) : ℚ) > 3
    linarith
  linarith

/-- For every `k ≥ 1`, there exists an extremizer `ExtremizerAt k`. -/
lemma exists_extremizerAt (k : ℕ) (hk : 1 ≤ k) : Nonempty (ExtremizerAt k) := by
  classical
  let n := (4 ^ k) ^ 2 + 4 ^ k + 2
  let V := Fin n
  have hex_free : ∃ (G : SimpleGraph V) (dec : DecidableRel G.Adj),
      C4Free G ∧
        (let _ := dec; G.edgeFinset.card) = extremalNumber n (cycleGraph 4) := by
    by_cases h0 : extremalNumber n (cycleGraph 4) = 0
    · refine ⟨⊥, inferInstance, ?_, ?_⟩
      · exact (c4Free_iff_cycleGraph_free (⊥ : SimpleGraph V)).mpr (by
          intro ⟨f⟩
          exact f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 0 1))
      · simp [h0]
    · have hlt : extremalNumber n (cycleGraph 4) - 1 <
          extremalNumber (Fintype.card V) (cycleGraph 4) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨G, decG, hGfree, hGgt⟩ :=
        (SimpleGraph.lt_extremalNumber_iff (V := V) (cycleGraph 4) _).mp hlt
      have hGle : (let _ := decG; G.edgeFinset.card) ≤
          extremalNumber (Fintype.card V) (cycleGraph 4) := by
        convert SimpleGraph.card_edgeFinset_le_extremalNumber hGfree
      have hcard_eq : (let _ := decG; G.edgeFinset.card) = G.edgeFinset.card := by
        congr!
      rw [Fintype.card_fin] at hGle hlt
      rw [hcard_eq] at hGle
      exact ⟨G, decG, (c4Free_iff_cycleGraph_free G).mpr hGfree, by omega⟩
  let P : ℕ → Prop := fun p =>
    ∃ (G : SimpleGraph V) (dec : DecidableRel G.Adj),
      C4Free G ∧
        (let _ := dec; G.edgeFinset.card) = extremalNumber n (cycleGraph 4) ∧
        (let _ := dec; phi G) = p
  have hP_ex : ∃ p, P p := by
    obtain ⟨G, decG, hGc4, hGext⟩ := hex_free
    exact ⟨let _ := decG; phi G, G, decG, hGc4, hGext, rfl⟩
  let p_min := Nat.find hP_ex
  obtain ⟨G, decG, hGc4, hGext, hGphi⟩ := Nat.find_spec hP_ex
  refine ⟨⟨hk, G, decG, hGc4, hGext, fun H decH hHc4 hHcard => ?_⟩⟩
  have hHext : (let _ := decH; H.edgeFinset.card) = extremalNumber n (cycleGraph 4) :=
    hHcard.trans hGext
  have hHP : P (let _ := decH; phi H) := ⟨H, decH, hHc4, hHext, rfl⟩
  have hle : p_min ≤ (let _ := decH; phi H) := Nat.find_min' hP_ex hHP
  exact hGphi.symm ▸ hle

/-- Theorem 1.1 reduction: if `AssumedSeq` is empty, then Erdős Problem 60 is false. -/
theorem not_erdos_60_of_no_assumed_seq (hno : IsEmpty AssumedSeq) :
    ¬ (∃ c : ℝ, c > 0 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (extremalNumber n (cycleGraph 4) < G.edgeFinset.card) →
          (c * Real.sqrt (n : ℝ) ≤
            ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℝ))) := by
  rintro ⟨c, hc_pos, hfor⟩
  rw [Filter.eventually_atTop] at hfor
  obtain ⟨N0, hN0⟩ := hfor
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc_pos one_pos
  have hc'_le_one : c' ≤ 1 := min_le_right c 1
  have hc'_le_c : c' ≤ c := min_le_left c 1
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / c')
  have hM_ge3 : 3 ≤ M := by
    have h1 : (2 : ℝ) < c' * (M : ℝ) := by linarith [(div_lt_iff₀ hc'_pos).mp hM]
    have h2 : (2 : ℝ) < (M : ℝ) := by nlinarith
    have h3 : 2 < M := by exact_mod_cast h2
    omega
  let eps : ℚ := 1 / (M : ℚ)
  have heps_pos : 0 < eps := by positivity
  have heps_lt : eps < 1 := by
    dsimp [eps]
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < M)
  have heps_le : (eps : ℝ) ≤ c' / 2 := by
    have h1 : (2 : ℝ) < c' * (M : ℝ) := by linarith [(div_lt_iff₀ hc'_pos).mp hM]
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    dsimp [eps]
    push_cast
    rw [div_le_div_iff₀ hMpos (by positivity)]
    linarith
  let Kmin : ℕ := N0 + 1
  let k : ℕ → ℕ := fun i => i + Kmin
  have hk_mono : StrictMono k := fun a b hab => by dsimp [k]; omega
  have hk_pos : ∀ i, 1 ≤ k i := fun i => by dsimp [k, Kmin]; omega
  have hex_ext : ∀ i, ∃ E : ExtremizerAt (k i), True := fun i => by
    obtain ⟨E⟩ := exists_extremizerAt (k i) (hk_pos i)
    exact ⟨E, trivial⟩
  choose ext _ using hex_ext
  have hn_ge : ∀ i, N0 ≤ (4 ^ k i) ^ 2 + 4 ^ k i + 2 := fun i => by
    have h1 : k i < 4 ^ k i := by
      have : k i < 2 ^ k i := Nat.lt_two_pow_self
      have : 2 ^ k i ≤ 4 ^ k i := Nat.pow_le_pow_left (by norm_num) (k i)
      omega
    have h2 : N0 < 4 ^ k i := by dsimp [k, Kmin] at h1 ⊢; omega
    nlinarith
  have hsqrt_ge : ∀ q : ℕ, (q : ℝ) ≤ Real.sqrt ((q ^ 2 + q + 2 : ℕ) : ℝ) := by
    intro q
    rw [← Real.sqrt_sq (Nat.cast_nonneg q)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have ha_bd : ∀ i, eps * (2 ^ (k i) : ℚ) ≤ ((ext i).a : ℚ) := by
    intro i
    by_contra hlt
    push Not at hlt
    let q := 4 ^ k i
    let a := (ext i).a
    have ha_ge2 : 2 ≤ a := (ext i).a_ge_two
    have hpow : q = 2 ^ (2 * k i) := by dsimp [q]; rw [pow_mul]; norm_num
    have ha_lt_q : a < q := by
      have h1 : (a : ℚ) < (2 ^ (k i) : ℚ) := by
        have : eps * (2 ^ (k i) : ℚ) < 1 * (2 ^ (k i) : ℚ) :=
          mul_lt_mul_of_pos_right heps_lt (by positivity)
        linarith
      have ha_lt_2k : a < 2 ^ (k i) := by exact_mod_cast h1
      have h2k_le : 2 ^ (k i) ≤ 2 ^ (2 * k i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hpow]
      omega
    obtain ⟨G', dec', hG'_edges, hG'_N4⟩ :=
      polarity_splitting (2 * k i) (by have := hk_pos i; omega) a (by omega) (by omega)
    let n := (2 ^ (2 * k i)) ^ 2 + 2 ^ (2 * k i) + 2
    have hG'_gt : extremalNumber n (cycleGraph 4) < G'.edgeFinset.card := by
      have heq_ext : (ext i).G.edgeFinset.card = EqNum q + a := (ext i).eq_Eq_add_a
      have his_ext : (ext i).G.edgeFinset.card = extremalNumber (q ^ 2 + q + 2) (cycleGraph 4) :=
        (ext i).isExt
      have hqn : n = q ^ 2 + q + 2 := by dsimp [n]; rw [hpow]
      rw [hG'_edges, ← hpow, hqn, ← his_ext, heq_ext]
      omega
    have hN4_ge := hN0 n (by simpa [n, ← hpow] using hn_ge i) G' hG'_gt
    change c * Real.sqrt (n : ℝ) ≤ (N4 G' : ℝ) at hN4_ge
    rw [hG'_N4] at hN4_ge
    have hc'_bd : c' * (q : ℝ) ≤ (a.choose 2 : ℝ) := by
      have h1 : c' * Real.sqrt (n : ℝ) ≤ c * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc'_le_c (Real.sqrt_nonneg _)
      have h2 : c' * (q : ℝ) ≤ c' * Real.sqrt (n : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hc'_pos.le
        simpa [n, ← hpow] using hsqrt_ge q
      linarith
    have hch_le : (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 / 2 := by
      have h2c : 2 * a.choose 2 ≤ a * a := by
        rw [Nat.choose_two_right]
        have h1 : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
        have h2 : a * (a - 1) / 2 * 2 ≤ a * (a - 1) := Nat.div_mul_le_self _ 2
        omega
      have : (2 : ℝ) * (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using h2c : 2 * a.choose 2 ≤ a ^ 2)
      linarith
    have ha_r : (a : ℝ) < (eps : ℝ) * (2 ^ (k i) : ℝ) := by exact_mod_cast hlt
    have ha_sq : (a : ℝ) ^ 2 / 2 < (eps : ℝ) ^ 2 / 2 * (q : ℝ) := by
      have ha_pos : (0 : ℝ) ≤ (a : ℝ) := by positivity
      have hsq : (a : ℝ) ^ 2 < ((eps : ℝ) * (2 ^ (k i) : ℝ)) ^ 2 :=
        sq_lt_sq' (by linarith) ha_r
      have hq_r : ((2 : ℝ) ^ (k i)) ^ 2 = (q : ℝ) := by
        dsimp [q]
        push_cast
        rw [← pow_mul, mul_comm (k i) 2, pow_mul]
        norm_num
      have hsq' : (a : ℝ) ^ 2 < (eps : ℝ) ^ 2 * (q : ℝ) := by
        calc (a : ℝ) ^ 2 < ((eps : ℝ) * (2 ^ (k i) : ℝ)) ^ 2 := hsq
          _ = (eps : ℝ) ^ 2 * ((2 : ℝ) ^ (k i)) ^ 2 := by ring
          _ = (eps : ℝ) ^ 2 * (q : ℝ) := by rw [hq_r]
      linarith
    have heps2 : (eps : ℝ) ^ 2 / 2 < c' := by
      have heps_r : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast heps_pos
      have h1 : (eps : ℝ) ≤ c' / 2 := heps_le
      have h2 : (eps : ℝ) ^ 2 ≤ (c' / 2) ^ 2 := sq_le_sq' (by linarith) h1
      have h3 : (c' / 2) ^ 2 / 2 < c' := by nlinarith
      linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hmul_lt : (eps : ℝ) ^ 2 / 2 * (q : ℝ) < c' * (q : ℝ) :=
      mul_lt_mul_of_pos_right heps2 hq_pos
    linarith
  have hgamma_bd : ∀ i, ∀ (u v : Fin ((4 ^ k i) ^ 2 + 4 ^ k i + 2)),
      u ≠ v → ¬ (ext i).G.Adj u v →
      eps * (4 ^ k i : ℚ) ≤ (N4 (addEdge (ext i).G u v) : ℚ) := by
    intro i u v hne hnadj
    let q := 4 ^ k i
    let n := q ^ 2 + q + 2
    let G' := addEdge (ext i).G u v
    have hG'_edges : G'.edgeFinset.card = (ext i).G.edgeFinset.card + 1 :=
      card_edgeFinset_addEdge (ext i).G hne hnadj
    have hG'_gt : extremalNumber n (cycleGraph 4) < G'.edgeFinset.card := by
      change extremalNumber ((4 ^ k i) ^ 2 + 4 ^ k i + 2) (cycleGraph 4) < G'.edgeFinset.card
      rw [hG'_edges, (ext i).isExt]
      omega
    have hN4_ge := hN0 n (hn_ge i) G' hG'_gt
    change c * Real.sqrt (n : ℝ) ≤ (N4 G' : ℝ) at hN4_ge
    have h1 : c' * (q : ℝ) ≤ (N4 G' : ℝ) := by
      have ha1 : c' * Real.sqrt (n : ℝ) ≤ c * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc'_le_c (Real.sqrt_nonneg _)
      have ha2 : c' * (q : ℝ) ≤ c' * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left (hsqrt_ge q) hc'_pos.le
      linarith
    have h2 : (eps : ℝ) * (q : ℝ) ≤ (N4 G' : ℝ) := by
      have : (eps : ℝ) ≤ c' := by linarith
      nlinarith
    exact_mod_cast h2
  exact hno.false ⟨eps, heps_pos, heps_lt, k, hk_mono, hk_pos, ext, ha_bd, hgamma_bd⟩

end Conclusion

end Erdos60Ws45
