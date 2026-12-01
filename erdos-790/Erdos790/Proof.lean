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

public import Erdos790.Defs
public import Mathlib

/-!
# Proof of Erdős Problem 790 (Part (iii) Disproof & Near-Linear Lower Bound)

Proves `l(n) ≥ n^{1 - o(1)}` (`erdos_790.variants.near_linear`) via dyadic
binning and forbidden-distance reduction, and thereby disproves `l(n) < n^{1-c}`
(`erdos_790.parts.iii`).
-/

section Erdos790Helpers

open Filter

private def dyadicBin (x : ℕ) : ℕ := Nat.log 2 x

private def forbOfDist (m Δ : ℕ) : Finset ℕ :=
  Finset.Icc (Nat.log 2 Δ - Nat.log 2 (8 * m)) (Nat.log 2 Δ)

private lemma card_forbOfDist_le (m Δ : ℕ) :
    (forbOfDist m Δ).card ≤ Nat.log 2 (8 * m) + 1 := by
  simp only [forbOfDist, Nat.card_Icc]
  omega

private lemma mem_forbOfDist {m Δ j : ℕ} (_hm : 1 ≤ m) (hΔ : 1 ≤ Δ)
    (h1 : Δ < 8 * m * 2 ^ j) (h2 : 2 ^ j ≤ Δ) : j ∈ forbOfDist m Δ := by
  rw [forbOfDist, Finset.mem_Icc]
  refine ⟨?_, Nat.le_log_of_pow_le (by omega) h2⟩
  have hlogΔ : 2 ^ Nat.log 2 Δ ≤ Δ := Nat.pow_log_le_self 2 (by omega)
  have hlogm : 8 * m < 2 ^ (Nat.log 2 (8 * m) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (8 * m)
  have hpow : 2 ^ Nat.log 2 Δ < 2 ^ (Nat.log 2 (8 * m) + 1 + j) := by
    calc 2 ^ Nat.log 2 Δ ≤ Δ := hlogΔ
      _ < 8 * m * 2 ^ j := h1
      _ < 2 ^ (Nat.log 2 (8 * m) + 1) * 2 ^ j :=
        Nat.mul_lt_mul_of_pos_right hlogm (by positivity)
      _ = 2 ^ (Nat.log 2 (8 * m) + 1 + j) := (pow_add 2 _ _).symm
  have hlt : Nat.log 2 Δ < Nat.log 2 (8 * m) + 1 + j :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  omega

private def cutDist2 (P : Finset ℕ) (i : Fin P.card) (t : ℕ) : ℕ :=
  let e := P.orderEmbOfFin rfl
  let q := i.val / 2 ^ (t + 1)
  let M := q * 2 ^ (t + 1) + 2 ^ t
  if hM : M < P.card then
    let cut2 := e ⟨M - 1, lt_of_le_of_lt (Nat.sub_le M 1) hM⟩ + e ⟨M, hM⟩
    if 2 * e i ≤ cut2 then cut2 - 2 * e i else 2 * e i - cut2
  else 0

private lemma exists_cutDist2_approx (P : Finset ℕ) {i j : Fin P.card} (hij : i < j) :
    ∃ t < Nat.log 2 P.card + 1,
      (P.orderEmbOfFin rfl j - P.orderEmbOfFin rfl i ≤ cutDist2 P i t ∧
        cutDist2 P i t ≤ 2 * (P.orderEmbOfFin rfl j - P.orderEmbOfFin rfl i)) ∨
      (P.orderEmbOfFin rfl j - P.orderEmbOfFin rfl i ≤ cutDist2 P j t ∧
        cutDist2 P j t ≤ 2 * (P.orderEmbOfFin rfl j - P.orderEmbOfFin rfl i)) := by
  set K := Nat.log 2 P.card + 1
  have hK : P.card < 2 ^ K := Nat.lt_pow_succ_log_self (by omega) P.card
  set S := (Finset.range K).filter (fun t => i.val / 2 ^ t ≠ j.val / 2 ^ t)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, Nat.div_one]
    exact ⟨Nat.succ_pos _, Nat.ne_of_lt hij⟩
  set t := S.max' ⟨0, h0S⟩
  have htS : t ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have htK : t < K := (Finset.mem_range.mp (Finset.mem_filter.mp htS).1)
  have htne : i.val / 2 ^ t ≠ j.val / 2 ^ t := (Finset.mem_filter.mp htS).2
  have hteq : i.val / 2 ^ (t + 1) = j.val / 2 ^ (t + 1) := by
    by_cases hlt : t + 1 < K
    · by_contra hne
      have hmem : t + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
      have hle : t + 1 ≤ t := Finset.le_max' S (t + 1) hmem
      omega
    · have hEqK : t + 1 = K := by omega
      rw [hEqK, Nat.div_eq_of_lt (lt_trans i.isLt hK), Nat.div_eq_of_lt (lt_trans j.isLt hK)]
  set q := i.val / 2 ^ (t + 1)
  have hi_div2 : (i.val / 2 ^ t) / 2 = q := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hj_div2 : (j.val / 2 ^ t) / 2 = q := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hteq]
  have hij_div : i.val / 2 ^ t ≤ j.val / 2 ^ t := Nat.div_le_div_right (le_of_lt hij)
  have hi_div : i.val / 2 ^ t = 2 * q := by omega
  have hj_div : j.val / 2 ^ t = 2 * q + 1 := by omega
  set M := q * 2 ^ (t + 1) + 2 ^ t
  have h2t_pos : 0 < 2 ^ t := by positivity
  have hM_eq : M = (2 * q + 1) * 2 ^ t := by ring
  have hiM : i.val < M := by
    have h1 := Nat.div_add_mod i.val (2 ^ t)
    have h2 := Nat.mod_lt i.val h2t_pos
    rw [hi_div] at h1
    rw [hM_eq]
    nlinarith
  have hMj : M ≤ j.val := by
    have h1 := Nat.div_add_mod j.val (2 ^ t)
    rw [hj_div, mul_comm] at h1
    rw [hM_eq]
    omega
  have hM_lt : M < P.card := lt_of_le_of_lt hMj j.isLt
  have hM_pos : 1 ≤ M := by omega
  set e := P.orderEmbOfFin rfl
  have hei : e i ≤ e ⟨M - 1, by omega⟩ := e.monotone (show i.val ≤ M - 1 by omega)
  have hem : e ⟨M - 1, by omega⟩ < e ⟨M, hM_lt⟩ := e.strictMono (show M - 1 < M by omega)
  have hej : e ⟨M, hM_lt⟩ ≤ e j := e.monotone (show M ≤ j.val by omega)
  set cut2 := e ⟨M - 1, by omega⟩ + e ⟨M, hM_lt⟩
  have hci : cutDist2 P i t = cut2 - 2 * e i := by
    have hle : 2 * e i ≤ cut2 := by omega
    unfold cutDist2
    change (if hM : M < P.card then
      let c := e ⟨M - 1, lt_of_le_of_lt (Nat.sub_le M 1) hM⟩ + e ⟨M, hM⟩
      if 2 * e i ≤ c then c - 2 * e i else 2 * e i - c
    else 0) = cut2 - 2 * e i
    rw [dif_pos hM_lt, if_pos hle]
  have hcj : cutDist2 P j t = 2 * e j - cut2 := by
    have hgt : ¬ (2 * e j ≤ cut2) := by omega
    unfold cutDist2
    dsimp only
    simp only [← hteq]
    change (if hM : M < P.card then
      let c := e ⟨M - 1, lt_of_le_of_lt (Nat.sub_le M 1) hM⟩ + e ⟨M, hM⟩
      if 2 * e j ≤ c then c - 2 * e j else 2 * e j - c
    else 0) = 2 * e j - cut2
    rw [dif_pos hM_lt, if_neg hgt]
  refine ⟨t, htK, ?_⟩
  omega

private def forbBins (P : Finset ℕ) (x : ℕ) : Finset ℕ :=
  if hx : x ∈ P then
    let i : Fin P.card := (P.orderIsoOfFin rfl).symm ⟨x, hx⟩
    ((forbOfDist P.card (2 * x) ∪
      (Finset.range (Nat.log 2 P.card + 1)).biUnion
        (fun t => forbOfDist P.card (cutDist2 P i t))).erase (dyadicBin x)) ∩
      (P.image dyadicBin)
  else ∅

private lemma forbBins_subset (P : Finset ℕ) (x : ℕ) :
    forbBins P x ⊆ P.image dyadicBin := by
  unfold forbBins
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.empty_subset _

private lemma dyadicBin_not_mem_forbBins (P : Finset ℕ) (x : ℕ) :
    dyadicBin x ∉ forbBins P x := by
  unfold forbBins
  split_ifs
  · simp
  · simp

private lemma card_forbBins_le (P : Finset ℕ) (x : ℕ) :
    (forbBins P x).card ≤ (Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1) := by
  unfold forbBins
  split_ifs with hx
  · set i : Fin P.card := (P.orderIsoOfFin rfl).symm ⟨x, hx⟩
    set B1 := forbOfDist P.card (2 * x)
    set B2 := (Finset.range (Nat.log 2 P.card + 1)).biUnion
      (fun t => forbOfDist P.card (cutDist2 P i t))
    have h1 : (((B1 ∪ B2).erase (dyadicBin x)) ∩ P.image dyadicBin).card ≤ (B1 ∪ B2).card :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (Finset.card_erase_le)
    have h2 : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le B1 B2
    have hB1 : B1.card ≤ Nat.log 2 (8 * P.card) + 1 := card_forbOfDist_le P.card (2 * x)
    have hB2 : B2.card ≤ (Nat.log 2 P.card + 1) * (Nat.log 2 (8 * P.card) + 1) := by
      calc B2.card ≤ ∑ t ∈ Finset.range (Nat.log 2 P.card + 1),
            (forbOfDist P.card (cutDist2 P i t)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range (Nat.log 2 P.card + 1), (Nat.log 2 (8 * P.card) + 1) :=
            Finset.sum_le_sum (fun t _ => card_forbOfDist_le P.card (cutDist2 P i t))
        _ = (Nat.log 2 P.card + 1) * (Nat.log 2 (8 * P.card) + 1) := by
            simp [Finset.sum_const, Finset.card_range]
    calc (((B1 ∪ B2).erase (dyadicBin x)) ∩ P.image dyadicBin).card
        ≤ B1.card + B2.card := le_trans h1 h2
      _ ≤ (Nat.log 2 (8 * P.card) + 1) +
            (Nat.log 2 P.card + 1) * (Nat.log 2 (8 * P.card) + 1) := Nat.add_le_add hB1 hB2
      _ = (Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1) := by ring
  · exact Nat.zero_le _

private def DistinctSubsetSumFreeNat (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ S : Finset ℕ, S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a

private lemma mem_forbBins_of_two_mul {P : Finset ℕ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P)
    (hne : dyadicBin y ≠ dyadicBin x)
    (hmem : dyadicBin y ∈ forbOfDist P.card (2 * x)) :
    dyadicBin y ∈ forbBins P x := by
  rw [forbBins, dif_pos hx, Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
  exact ⟨⟨hne, Or.inl hmem⟩, Finset.mem_image_of_mem dyadicBin hy⟩

private lemma mem_forbBins_of_cutDist2 {P : Finset ℕ} {x y t : ℕ} (hx : x ∈ P) (hy : y ∈ P)
    (hne : dyadicBin y ≠ dyadicBin x) (ht : t < Nat.log 2 P.card + 1)
    (hmem : dyadicBin y ∈
      forbOfDist P.card (cutDist2 P ((P.orderIsoOfFin rfl).symm ⟨x, hx⟩) t)) :
    dyadicBin y ∈ forbBins P x := by
  rw [forbBins, dif_pos hx, Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
  refine ⟨⟨hne, Or.inr ?_⟩, Finset.mem_image_of_mem dyadicBin hy⟩
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, hmem⟩

private lemma distinctSubsetSumFreeNat_of_forb (P : Finset ℕ) (hP : ∀ x ∈ P, 0 < x)
    (B : Finset ℕ) (hBP : B ⊆ P)
    (hforb : ∀ x ∈ B, ∀ y ∈ B, dyadicBin y ∉ forbBins P x) :
    DistinctSubsetSumFreeNat B := by
  intro x hxB S hSB hScard hsum
  have hxP : x ∈ P := hBP hxB
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set y := S.max' hS_ne
  have hyS : y ∈ S := Finset.max'_mem S hS_ne
  have hyB : y ∈ B := Finset.mem_of_mem_erase (hSB hyS)
  have hyP : y ∈ P := hBP hyB
  have hSy_card : 1 ≤ (S.erase y).card := by
    rw [Finset.card_erase_of_mem hyS]
    omega
  have hSy_ne : (S.erase y).Nonempty := Finset.card_pos.mp hSy_card
  set z := (S.erase y).max' hSy_ne
  have hzSy : z ∈ S.erase y := Finset.max'_mem (S.erase y) hSy_ne
  have hzS : z ∈ S := Finset.mem_of_mem_erase hzSy
  have hzy_ne : z ≠ y := (Finset.mem_erase.mp hzSy).1
  have hzB : z ∈ B := Finset.mem_of_mem_erase (hSB hzS)
  have hzP : z ∈ P := hBP hzB
  have hzy : z < y := lt_of_le_of_ne (Finset.le_max' S z hzS) hzy_ne
  have hz_pos : 0 < z := hP z hzP
  have hx_pos : 0 < x := hP x hxP
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨x, hxP⟩
  have hsum_split : (∑ u ∈ S.erase y, u) + y = x := by
    rw [Finset.sum_erase_add S _ hyS, hsum]
  have hz_le_sub : z ≤ x - y := by
    have h1 : z ≤ ∑ u ∈ S.erase y, u :=
      Finset.single_le_sum (f := fun u => u) (fun _ _ => Nat.zero_le _) hzSy
    omega
  have hyz_le_x : y + z ≤ x := by omega
  have hyx : y < x := by omega
  have hsub_le_Pz : x - y ≤ P.card * z := by
    have h1 : ∑ u ∈ S.erase y, u ≤ ∑ _u ∈ S.erase y, z :=
      Finset.sum_le_sum (fun u hu => Finset.le_max' (S.erase y) u hu)
    have h2 : (S.erase y).card ≤ P.card :=
      Finset.card_le_card (Finset.Subset.trans (Finset.erase_subset y S)
        (Finset.Subset.trans hSB (Finset.Subset.trans (Finset.erase_subset x B) hBP)))
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h3 : (S.erase y).card * z ≤ P.card * z := Nat.mul_le_mul_right z h2
    omega
  have hdy_le_dx : dyadicBin y ≤ dyadicBin x := Nat.log_mono_right (le_of_lt hyx)
  have hdz_le_dy : dyadicBin z ≤ dyadicBin y := Nat.log_mono_right (le_of_lt hzy)
  have h2z_le : 2 ^ dyadicBin z ≤ z := Nat.pow_log_le_self 2 (by omega)
  have hz_lt : z < 2 ^ (dyadicBin z + 1) := Nat.lt_pow_succ_log_self (by omega) z
  by_cases hcase1 : dyadicBin x = dyadicBin y
  · have hdz_ne_dx : dyadicBin z ≠ dyadicBin x := by
      intro hdz
      have h2y : 2 ^ dyadicBin x ≤ y := by
        rw [hcase1]
        exact Nat.pow_log_le_self 2 (by omega)
      have h2z : 2 ^ dyadicBin x ≤ z := by
        rw [← hdz]
        exact h2z_le
      have hx_lt : x < 2 ^ (dyadicBin x + 1) := Nat.lt_pow_succ_log_self (by omega) x
      rw [pow_succ] at hx_lt
      omega
    have hdz_ne_dy : dyadicBin z ≠ dyadicBin y := by omega
    set iy : Fin P.card := (P.orderIsoOfFin rfl).symm ⟨y, hyP⟩
    set ix : Fin P.card := (P.orderIsoOfFin rfl).symm ⟨x, hxP⟩
    have hey : P.orderEmbOfFin rfl iy = y := by
      change ((P.orderIsoOfFin rfl) ((P.orderIsoOfFin rfl).symm ⟨y, hyP⟩) : ℕ) = y
      simp
    have hex : P.orderEmbOfFin rfl ix = x := by
      change ((P.orderIsoOfFin rfl) ((P.orderIsoOfFin rfl).symm ⟨x, hxP⟩) : ℕ) = x
      simp
    have hiyx : iy < ix := by
      rw [← (P.orderEmbOfFin rfl).lt_iff_lt, hey, hex]
      exact hyx
    obtain ⟨t, htK, hcut⟩ := exists_cutDist2_approx P hiyx
    rw [hey, hex] at hcut
    rcases hcut with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hΔ_lt : cutDist2 P iy t < 8 * P.card * 2 ^ dyadicBin z := by
        rw [pow_succ] at hz_lt
        calc cutDist2 P iy t ≤ 2 * (x - y) := hhi
          _ ≤ 2 * (P.card * z) := Nat.mul_le_mul_left 2 hsub_le_Pz
          _ < 2 * (P.card * (2 ^ dyadicBin z * 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hz_lt hP_pos) (by omega)
          _ ≤ 8 * P.card * 2 ^ dyadicBin z := by nlinarith
      have hmem : dyadicBin z ∈ forbOfDist P.card (cutDist2 P iy t) :=
        mem_forbOfDist hP_pos (by omega) hΔ_lt (by omega)
      exact hforb y hyB z hzB (mem_forbBins_of_cutDist2 hyP hzP hdz_ne_dy htK hmem)
    · have hΔ_lt : cutDist2 P ix t < 8 * P.card * 2 ^ dyadicBin z := by
        rw [pow_succ] at hz_lt
        calc cutDist2 P ix t ≤ 2 * (x - y) := hhi
          _ ≤ 2 * (P.card * z) := Nat.mul_le_mul_left 2 hsub_le_Pz
          _ < 2 * (P.card * (2 ^ dyadicBin z * 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hz_lt hP_pos) (by omega)
          _ ≤ 8 * P.card * 2 ^ dyadicBin z := by nlinarith
      have hmem : dyadicBin z ∈ forbOfDist P.card (cutDist2 P ix t) :=
        mem_forbOfDist hP_pos (by omega) hΔ_lt (by omega)
      exact hforb x hxB z hzB (mem_forbBins_of_cutDist2 hxP hzP hdz_ne_dx htK hmem)
  · by_cases hcase2 : dyadicBin y + 1 = dyadicBin x
    · have hx_lt : x < 2 ^ (dyadicBin x + 1) := Nat.lt_pow_succ_log_self (by omega) x
      have h2x_lt : 2 * x < 8 * P.card * 2 ^ dyadicBin y := by
        rw [← hcase2, pow_succ, pow_succ] at hx_lt
        calc 2 * x < 8 * 2 ^ dyadicBin y := by omega
          _ = 8 * 1 * 2 ^ dyadicBin y := by ring
          _ ≤ 8 * P.card * 2 ^ dyadicBin y := by nlinarith
      have h2y_le : 2 ^ dyadicBin y ≤ 2 * x := by
        have h2y : 2 ^ dyadicBin y ≤ y := Nat.pow_log_le_self 2 (by omega)
        omega
      have hmem : dyadicBin y ∈ forbOfDist P.card (2 * x) :=
        mem_forbOfDist hP_pos (by omega) h2x_lt h2y_le
      exact hforb x hxB y hyB (mem_forbBins_of_two_mul hxP hyP (by omega) hmem)
    · have hy_lt : y < 2 ^ (dyadicBin y + 1) := Nat.lt_pow_succ_log_self (by omega) y
      have h2x_ge : 2 ^ dyadicBin x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have h2y_lt_x : 2 * y < x := by
        have hpow_le : 2 ^ (dyadicBin y + 2) ≤ 2 ^ dyadicBin x :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 * y < 2 ^ (dyadicBin y + 2) := by
          rw [pow_succ]
          omega
        omega
      have h2x_lt : 2 * x < 8 * P.card * 2 ^ dyadicBin z := by
        rw [pow_succ] at hz_lt
        calc 2 * x < 4 * (x - y) := by omega
          _ ≤ 4 * (P.card * z) := Nat.mul_le_mul_left 4 hsub_le_Pz
          _ < 4 * (P.card * (2 ^ dyadicBin z * 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hz_lt hP_pos) (by omega)
          _ = 8 * P.card * 2 ^ dyadicBin z := by ring
      have hmem : dyadicBin z ∈ forbOfDist P.card (2 * x) :=
        mem_forbOfDist hP_pos (by omega) h2x_lt (by omega)
      exact hforb x hxB z hzB (mem_forbBins_of_two_mul hxP hzP (by omega) hmem)

private lemma mul_pow_le_two_mul_pred_pow {D k : ℕ} (hD : 1 ≤ D) (hk : k ≤ 2 * D) :
    (2 * D - k) * (2 * D) ^ k ≤ 2 * D * (2 * D - 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * D - (k + 1)) * (2 * D) ≤ (2 * D - k) * (2 * D - 1) := by
      set a := 2 * D - (k + 1)
      set b := 2 * D - 1
      have ha1 : 2 * D - k = a + 1 := by omega
      have hb1 : 2 * D = b + 1 := by omega
      have ha_le : a ≤ b := by omega
      rw [ha1, hb1]
      nlinarith
    calc (2 * D - (k + 1)) * (2 * D) ^ (k + 1)
        = (2 * D - (k + 1)) * (2 * D) * (2 * D) ^ k := by ring
      _ ≤ (2 * D - k) * (2 * D - 1) * (2 * D) ^ k := Nat.mul_le_mul_right _ hstep
      _ = (2 * D - 1) * ((2 * D - k) * (2 * D) ^ k) := by ring
      _ ≤ (2 * D - 1) * (2 * D * (2 * D - 1) ^ k) :=
          Nat.mul_le_mul_left _ (ih (by omega))
      _ = 2 * D * (2 * D - 1) ^ (k + 1) := by ring

private lemma pow_le_two_mul_pred_pow {D k : ℕ} (hD : 1 ≤ D) (hk : k ≤ D) :
    (2 * D) ^ k ≤ 2 * (2 * D - 1) ^ k := by
  have h1 := mul_pow_le_two_mul_pred_pow hD (by omega : k ≤ 2 * D)
  have h2 : D * (2 * D) ^ k ≤ D * (2 * (2 * D - 1) ^ k) := by
    calc D * (2 * D) ^ k
        ≤ (2 * D - k) * (2 * D) ^ k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * D * (2 * D - 1) ^ k := h1
      _ = D * (2 * (2 * D - 1) ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma exists_retained_subset
    {α : Type*} [DecidableEq α]
    (P : Finset α) (U : Finset ℕ) (bin : α → ℕ) (forb : α → Finset ℕ) (D : ℕ)
    (hD : 1 ≤ D)
    (hbin : ∀ x ∈ P, bin x ∈ U)
    (hforb_sub : ∀ x ∈ P, forb x ⊆ U)
    (hforb_not_mem : ∀ x ∈ P, bin x ∉ forb x)
    (hforb_card : ∀ x ∈ P, (forb x).card ≤ D) :
    ∃ B ⊆ P,
      (∀ x ∈ B, ∀ y ∈ B, bin y ∉ forb x) ∧
      P.card ≤ 4 * D * B.card := by
  let Ω := U → Fin (2 * D)
  let z0 : Fin (2 * D) := ⟨0, by omega⟩
  let B : Ω → Finset α := fun f =>
    P.filter (fun x =>
      (∀ u : U, u.1 = bin x → f u = z0) ∧
      (∀ u : U, u.1 ∈ forb x → f u ≠ z0))
  let s : α → (u : U) → Finset (Fin (2 * D)) := fun x u =>
    if u.1 = bin x then {z0}
    else if u.1 ∈ forb x then Finset.univ.erase z0
    else Finset.univ
  have hmem_B : ∀ x ∈ P, ∀ f : Ω, x ∈ B f ↔ f ∈ Fintype.piFinset (s x) := by
    intro x hx f
    rw [Fintype.mem_piFinset]
    simp only [B, Finset.mem_filter, hx, true_and, s]
    constructor
    · rintro ⟨h1, h2⟩ u
      split_ifs with hu1 hu2
      · simp [h1 u hu1]
      · simp [h2 u hu2]
      · exact Finset.mem_univ _
    · intro h
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have := h u
        rw [if_pos hu] at this
        exact Finset.mem_singleton.mp this
      · have hne : u.1 ≠ bin x := fun heq => hforb_not_mem x hx (heq ▸ hu)
        have := h u
        rw [if_neg hne, if_pos hu] at this
        exact (Finset.mem_erase.mp this).1
  have hpi_bound : ∀ x ∈ P, Fintype.card Ω ≤ 4 * D * (Fintype.piFinset (s x)).card := by
    intro x hx
    rw [Fintype.card_piFinset]
    have hcard_s : ∀ u : U, (s x u).card =
        if u.1 = bin x then 1 else if u.1 ∈ forb x then 2 * D - 1 else 2 * D := by
      intro u
      simp only [s]
      split_ifs
      · simp
      · simp [Finset.card_erase_of_mem]
      · simp
    simp_rw [hcard_s]
    let u0 : U := ⟨bin x, hbin x hx⟩
    have hmul_u0 : 2 * D * ∏ u : U,
        (if u.1 = bin x then 1 else if u.1 ∈ forb x then 2 * D - 1 else 2 * D) =
        ∏ u : U, (if u.1 ∈ forb x then 2 * D - 1 else 2 * D) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u0)]
      have hu0_eq : u0.1 = bin x := rfl
      simp only [hu0_eq, ↓reduceIte, hforb_not_mem x hx, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : u.1 ≠ bin x := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
      rw [if_neg hne]
    let F : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ forb x)
    let Fc : Finset U := Finset.univ.filter (fun u : U => u.1 ∉ forb x)
    have hF_le : F.card ≤ D := by
      have himg : F.image Subtype.val = forb x := by
        ext a
        simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hu, heq⟩ => heq ▸ hu,
          fun ha => ⟨⟨a, hforb_sub x hx ha⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective F Subtype.val_injective, himg]
      exact hforb_card x hx
    have hcard_Ω : Fintype.card Ω = (2 * D) ^ F.card * (2 * D) ^ Fc.card := by
      calc Fintype.card Ω
          = ∏ _u : U, (2 * D) := by simp [Ω]
        _ = (∏ _u ∈ F, (2 * D)) * (∏ _u ∈ Fc, (2 * D)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
              (fun u : U => u.1 ∈ forb x)]
        _ = (2 * D) ^ F.card * (2 * D) ^ Fc.card := by simp
    have hprod_forb : ∏ u : U, (if u.1 ∈ forb x then 2 * D - 1 else 2 * D) =
        (2 * D - 1) ^ F.card * (2 * D) ^ Fc.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => u.1 ∈ forb x)]
      congr 1
      · calc ∏ u ∈ F, (if u.1 ∈ forb x then 2 * D - 1 else 2 * D)
            = ∏ _u ∈ F, (2 * D - 1) :=
              Finset.prod_congr rfl fun u hu => if_pos (Finset.mem_filter.mp hu).2
          _ = (2 * D - 1) ^ F.card := by simp
      · calc ∏ u ∈ Fc, (if u.1 ∈ forb x then 2 * D - 1 else 2 * D)
            = ∏ _u ∈ Fc, (2 * D) :=
              Finset.prod_congr rfl fun u hu => if_neg (Finset.mem_filter.mp hu).2
          _ = (2 * D) ^ Fc.card := by simp
    calc Fintype.card Ω
        = (2 * D) ^ F.card * (2 * D) ^ Fc.card := hcard_Ω
      _ ≤ 2 * (2 * D - 1) ^ F.card * (2 * D) ^ Fc.card :=
          Nat.mul_le_mul_right _ (pow_le_two_mul_pred_pow hD hF_le)
      _ = 2 * ((2 * D - 1) ^ F.card * (2 * D) ^ Fc.card) := by ring
      _ = 2 * (2 * D * ∏ u : U,
            (if u.1 = bin x then 1 else if u.1 ∈ forb x then 2 * D - 1 else 2 * D)) := by
          rw [← hprod_forb, hmul_u0]
      _ = 4 * D * ∏ u : U,
            (if u.1 = bin x then 1 else if u.1 ∈ forb x then 2 * D - 1 else 2 * D) := by ring
  have hsum : ∑ f : Ω, (B f).card = ∑ x ∈ P, (Fintype.piFinset (s x)).card := by
    have h1 : ∀ f : Ω, (B f).card = ∑ x ∈ P, if x ∈ B f then 1 else 0 := by
      intro f
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_filter, iff_and_self]
      exact fun hx => (Finset.mem_filter.mp hx).1
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp_rw [hmem_B x hx]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hbound : P.card * Fintype.card Ω ≤ ∑ f : Ω, 4 * D * (B f).card := by
    calc P.card * Fintype.card Ω
        = ∑ _x ∈ P, Fintype.card Ω := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ P, 4 * D * (Fintype.piFinset (s x)).card :=
          Finset.sum_le_sum fun x hx => hpi_bound x hx
      _ = 4 * D * ∑ x ∈ P, (Fintype.piFinset (s x)).card := by rw [Finset.mul_sum]
      _ = 4 * D * ∑ f : Ω, (B f).card := by rw [hsum]
      _ = ∑ f : Ω, 4 * D * (B f).card := by rw [Finset.mul_sum]
  have hne : (Finset.univ : Finset Ω).Nonempty := ⟨fun _ => z0, Finset.mem_univ _⟩
  have hex : ∃ f : Ω, P.card ≤ 4 * D * (B f).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : Ω, 4 * D * (B f).card < ∑ _f : Ω, P.card :=
      Finset.sum_lt_sum_of_nonempty hne fun f _ => h f
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_comm (Fintype.card Ω) P.card] at hlt
    omega
  rcases hex with ⟨f, hf⟩
  refine ⟨B f, Finset.filter_subset _ _, ?_, hf⟩
  intro x hx y hy hforb
  have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
  have hy_eq : f ⟨bin y, hbin y hyP⟩ = z0 :=
    (Finset.mem_filter.mp hy).2.1 ⟨bin y, hbin y hyP⟩ rfl
  have hx_ne : f ⟨bin y, hbin y hyP⟩ ≠ z0 :=
    (Finset.mem_filter.mp hx).2.2 ⟨bin y, hbin y hyP⟩ hforb
  exact hx_ne hy_eq

private lemma exists_distinctSubsetSumFreeNat_large (P : Finset ℕ) (hP : ∀ x ∈ P, 0 < x) :
    ∃ B ⊆ P, DistinctSubsetSumFreeNat B ∧
      P.card ≤ 4 * ((Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1)) * B.card := by
  set D := (Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1)
  have hD : 1 ≤ D := Nat.mul_pos (by omega) (by omega)
  obtain ⟨B, hBP, hforb, hcard⟩ :=
    exists_retained_subset P (P.image dyadicBin) dyadicBin (forbBins P) D hD
      (fun x hx => Finset.mem_image_of_mem dyadicBin hx)
      (fun x _ => forbBins_subset P x)
      (fun x _ => dyadicBin_not_mem_forbBins P x)
      (fun x _ => card_forbBins_le P x)
  exact ⟨B, hBP, distinctSubsetSumFreeNat_of_forb P hP B hBP hforb, hcard⟩

private lemma int_sign_reduction (A : Finset ℤ) :
    ∃ (P : Finset ℕ) (f : ℕ → ℤ),
      (∀ x ∈ P, 0 < x) ∧ Function.Injective f ∧ (∀ x y, f (x + y) = f x + f y) ∧
      f 0 = 0 ∧ P.image f ⊆ A ∧ A.card ≤ 2 * P.card + 1 := by
  let A_pos := A.filter (fun x : ℤ => 0 < x)
  let A_neg := A.filter (fun x : ℤ => x < 0)
  have hcover : A ⊆ A_pos ∪ A_neg ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, A_pos, A_neg]
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨hx, h⟩)
  have hcard : A.card ≤ A_pos.card + A_neg.card + 1 := by
    calc A.card
        ≤ (A_pos ∪ A_neg ∪ {0}).card := Finset.card_le_card hcover
      _ ≤ (A_pos ∪ A_neg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ A_pos.card + A_neg.card + 1 := by
          have := Finset.card_union_le A_pos A_neg
          simp only [Finset.card_singleton]
          omega
  by_cases hle : A_neg.card ≤ A_pos.card
  · refine ⟨A_pos.image Int.toNat, fun n : ℕ => (n : ℤ), ?_, ?_, ?_, rfl, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' : 0 < a := (Finset.mem_filter.mp ha).2
      omega
    · exact Nat.cast_injective
    · intro x y; push_cast; rfl
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_filter.mp ha
      have heq : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      rw [heq]
      exact ha'.1
    · have himg : (A_pos.image Int.toNat).card = A_pos.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' : 0 < a := (Finset.mem_filter.mp ha).2
        have hb' : 0 < b := (Finset.mem_filter.mp hb).2
        omega
      omega
  · refine ⟨A_neg.image (fun x : ℤ => (-x).toNat), fun n : ℕ => -(n : ℤ),
        ?_, ?_, ?_, by simp, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' : a < 0 := (Finset.mem_filter.mp ha).2
      omega
    · intro x y hxy
      dsimp only at hxy
      omega
    · intro x y
      push_cast
      ring
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_filter.mp ha
      have heq : -(((-a).toNat : ℕ) : ℤ) = a := by omega
      rw [heq]
      exact ha'.1
    · have himg : (A_neg.image (fun x : ℤ => (-x).toNat)).card = A_neg.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        dsimp only at hab
        have ha' : a < 0 := (Finset.mem_filter.mp ha).2
        have hb' : b < 0 := (Finset.mem_filter.mp hb).2
        omega
      omega

private lemma image_distinctSubsetSumFree_of_nat {B : Finset ℕ} {f : ℕ → ℤ}
    (hf_inj : Function.Injective f) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_zero : f 0 = 0) (hB : DistinctSubsetSumFreeNat B) :
    ∀ a ∈ B.image f, ∀ S : Finset ℤ,
      S ⊆ (B.image f).erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a := by
  intro a ha S hS hScard hsum
  rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
  let S_nat := B.filter (fun x => f x ∈ S)
  have hS_eq : S_nat.image f = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, S_nat]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
      exact hfx
    · intro hy
      have hy' : y ∈ B.image f := Finset.mem_of_mem_erase (hS hy)
      rcases Finset.mem_image.mp hy' with ⟨x, hxB, rfl⟩
      exact ⟨x, ⟨hxB, hy⟩, rfl⟩
  have hS_nat_sub : S_nat ⊆ B.erase b := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hfx⟩
    have hne : f x ≠ f b := (Finset.mem_erase.mp (hS hfx)).1
    exact Finset.mem_erase.mpr ⟨fun h => hne (congrArg f h), hxB⟩
  have hS_nat_card : 2 ≤ S_nat.card := by
    rwa [← Finset.card_image_of_injective S_nat hf_inj, hS_eq]
  let fHom : ℕ →+ ℤ := ⟨⟨f, hf_zero⟩, hf_add⟩
  have hsum_nat : ∑ x ∈ S, x = f (∑ x ∈ S_nat, x) := by
    rw [← hS_eq, Finset.sum_image (fun x _ y _ h => hf_inj h)]
    exact (map_sum fHom (fun x => x) S_nat).symm
  rw [hsum_nat] at hsum
  exact hB b hb S_nat hS_nat_sub hS_nat_card (hf_inj hsum)

private lemma nat_log_bound_of_le {m n : ℕ} (hmn : m ≤ n) :
    (Nat.log 2 m + 2) * (Nat.log 2 (8 * m) + 1) ≤ (Nat.log 2 n + 4) ^ 2 := by
  have h1 : Nat.log 2 m + 2 ≤ Nat.log 2 n + 4 := by
    have := Nat.log_mono_right (b := 2) hmn
    omega
  have h2 : Nat.log 2 (8 * m) + 1 ≤ Nat.log 2 n + 4 := by
    by_cases hm : m = 0
    · subst hm; simp
    · have h8m : Nat.log 2 (8 * m) = Nat.log 2 m + 3 := by
        have hm1 : 0 < m := Nat.pos_of_ne_zero hm
        calc Nat.log 2 (8 * m)
            = Nat.log 2 (m * 2 * 2 * 2) := by ring_nf
          _ = Nat.log 2 (m * 2 * 2) + 1 := Nat.log_mul_base (by norm_num) (by omega)
          _ = Nat.log 2 (m * 2) + 1 + 1 := by
              rw [Nat.log_mul_base (by norm_num) (by omega)]
          _ = Nat.log 2 m + 1 + 1 + 1 := by
              rw [Nat.log_mul_base (by norm_num) (by omega)]
          _ = Nat.log 2 m + 3 := by omega
      have := Nat.log_mono_right (b := 2) hmn
      omega
  calc (Nat.log 2 m + 2) * (Nat.log 2 (8 * m) + 1)
      ≤ (Nat.log 2 n + 4) * (Nat.log 2 n + 4) := Nat.mul_le_mul h1 h2
    _ = (Nat.log 2 n + 4) ^ 2 := by ring

private lemma exists_distinctSubsetSumFree_int (A : Finset ℤ) :
    ∃ B ⊆ A,
      (∀ a ∈ B, ∀ S : Finset ℤ,
        S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a) ∧
      (A.card - 1) / 2 / (4 * (Nat.log 2 A.card + 4) ^ 2) ≤ B.card := by
  obtain ⟨P, f, hPpos, hf_inj, hf_add, hf_zero, hPf_sub, hAcard⟩ := int_sign_reduction A
  obtain ⟨B, hBP, hBfree, hBcard⟩ := exists_distinctSubsetSumFreeNat_large P hPpos
  refine ⟨B.image f, Finset.Subset.trans (Finset.image_subset_image hBP) hPf_sub,
    image_distinctSubsetSumFree_of_nat hf_inj hf_add hf_zero hBfree, ?_⟩
  rw [Finset.card_image_of_injective B hf_inj]
  have hP_le : P.card ≤ A.card := by
    calc P.card = (P.image f).card := (Finset.card_image_of_injective P hf_inj).symm
      _ ≤ A.card := Finset.card_le_card hPf_sub
  have hD_le : (Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1) ≤
      (Nat.log 2 A.card + 4) ^ 2 := nat_log_bound_of_le hP_le
  have hdiv_le : (A.card - 1) / 2 ≤ P.card := by omega
  have hmul : (A.card - 1) / 2 ≤ 4 * (Nat.log 2 A.card + 4) ^ 2 * B.card := by
    calc (A.card - 1) / 2 ≤ P.card := hdiv_le
      _ ≤ 4 * ((Nat.log 2 P.card + 2) * (Nat.log 2 (8 * P.card) + 1)) * B.card := hBcard
      _ ≤ 4 * (Nat.log 2 A.card + 4) ^ 2 * B.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD_le)
  exact Nat.div_le_of_le_mul hmul

private lemma near_linear_of_log_sq_bound (g : ℕ → ℕ)
    (hg : ∀ n : ℕ, 5 ≤ n → (n - 1) / 2 / (4 * (Nat.log 2 n + 4) ^ 2) ≤ g n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 - ε) ≤ (g n : ℝ) := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'2_pos : 0 < ε' / 2 := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_bound :
      ∀ᶠ n : ℕ in atTop,
        Real.log (n : ℝ) ≤ (Real.log 2 / 10) * (n : ℝ) ^ (ε' / 2) := by
    have ho := (isLittleO_log_rpow_atTop hε'2_pos).bound (show 0 < Real.log 2 / 10 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_pos
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (ε' / 2) := by positivity
    simpa [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] using hn
  have h_rpow_large : ∀ᶠ n : ℕ in atTop, (40 : ℝ) ≤ (n : ℝ) ^ (ε' / 2) :=
    (tendsto_rpow_atTop hε'2_pos).comp tendsto_natCast_atTop_atTop |>.eventually
      (eventually_ge_atTop (40 : ℝ))
  filter_upwards [eventually_ge_atTop 5, h_log_bound, h_rpow_large] with n hn5 hlog hrpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
    have hle := Real.log_le_log h2pos hpow
    rw [Real.log_pow] at hle
    exact (le_div_iff₀ hlog2_pos).mpr hle
  have hsum_le : (Nat.log 2 n : ℝ) + 4 ≤ (n : ℝ) ^ (ε' / 2) / 5 := by
    have h1 : Real.log (n : ℝ) / Real.log 2 ≤ (n : ℝ) ^ (ε' / 2) / 10 := by
      rw [div_le_iff₀ hlog2_pos]
      linarith
    linarith
  have hsq_le : ((Nat.log 2 n : ℝ) + 4) ^ 2 ≤ (n : ℝ) ^ ε' / 25 := by
    have hnn : 0 ≤ (Nat.log 2 n : ℝ) + 4 := by positivity
    calc ((Nat.log 2 n : ℝ) + 4) ^ 2
        ≤ ((n : ℝ) ^ (ε' / 2) / 5) ^ 2 := by nlinarith
      _ = ((n : ℝ) ^ (ε' / 2)) ^ 2 / 25 := by ring
      _ = (n : ℝ) ^ ε' / 25 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (ε' / 2)) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have hD_le : 24 * ((Nat.log 2 n : ℝ) + 4) ^ 2 ≤ (n : ℝ) ^ ε' := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ ε' := by positivity
    linarith
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε') :=
    Real.one_le_rpow hn1 (by linarith)
  have h_mul_le :
      ((n : ℝ) ^ (1 - ε') + 1) * (4 * ((Nat.log 2 n : ℝ) + 4) ^ 2) ≤
        (((n - 1) / 2 : ℕ) : ℝ) := by
    have hdiv3 : (n : ℝ) ≤ 3 * (((n - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3 * ((n - 1) / 2) by omega)
    have hrpow_prod : (n : ℝ) ^ (1 - ε') * (n : ℝ) ^ ε' = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      simp
    have hnn_D : 0 ≤ 4 * ((Nat.log 2 n : ℝ) + 4) ^ 2 := by positivity
    calc ((n : ℝ) ^ (1 - ε') + 1) * (4 * ((Nat.log 2 n : ℝ) + 4) ^ 2)
        ≤ (2 * (n : ℝ) ^ (1 - ε')) * (4 * ((Nat.log 2 n : ℝ) + 4) ^ 2) := by
          gcongr
          linarith
      _ = (n : ℝ) ^ (1 - ε') * (24 * ((Nat.log 2 n : ℝ) + 4) ^ 2) / 3 := by ring
      _ ≤ (n : ℝ) ^ (1 - ε') * (n : ℝ) ^ ε' / 3 := by gcongr
      _ = (n : ℝ) / 3 := by rw [hrpow_prod]
      _ ≤ (((n - 1) / 2 : ℕ) : ℝ) := by linarith
  let d : ℕ := 4 * (Nat.log 2 n + 4) ^ 2
  have hd_pos : 0 < d := by positivity
  have hd_cast : (d : ℝ) = 4 * ((Nat.log 2 n : ℝ) + 4) ^ 2 := by
    push_cast [d]; ring
  have hdiv_lt :
      (((n - 1) / 2 : ℕ) : ℝ) < (d : ℝ) * ((((n - 1) / 2 / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ ((n - 1) / 2) hd_pos
  have hrpow_le_div : (n : ℝ) ^ (1 - ε') ≤ (((n - 1) / 2 / d : ℕ) : ℝ) := by
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [← hd_cast] at h_mul_le
    nlinarith
  have hdiv_le_g : (((n - 1) / 2 / d : ℕ) : ℝ) ≤ (g n : ℝ) := by
    exact_mod_cast hg n hn5
  have hrpow_mono : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - ε') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  linarith

private lemma not_exists_power_saving (g : ℕ → ℕ)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 - ε) ≤ (g n : ℝ)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (g n : ℝ) < (n : ℝ) ^ (1 - c) := by
  rintro ⟨c, hc, hlt⟩
  obtain ⟨n, h1, h2⟩ := ((hnear c hc).and hlt).exists
  linarith

end Erdos790Helpers

@[expose] public section

open Filter

namespace Erdos790

theorem erdos_790_parts_iii_proof :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (l n : ℝ) < (n : ℝ) ^ (1 - c) := by
  apply not_exists_power_saving l
  apply near_linear_of_log_sq_bound l
  intro n _
  classical
  unfold l
  refine Nat.le_findGreatest (le_trans (Nat.div_le_self _ _) (by omega)) ?_
  intro A hA
  rw [← hA]
  exact exists_distinctSubsetSumFree_int A

theorem erdos_790_variants_near_linear_proof :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - ε) ≤ (l n : ℝ) := by
  apply near_linear_of_log_sq_bound l
  intro n _
  classical
  unfold l
  refine Nat.le_findGreatest (le_trans (Nat.div_le_self _ _) (by omega)) ?_
  intro A hA
  rw [← hA]
  exact exists_distinctSubsetSumFree_int A

end Erdos790
