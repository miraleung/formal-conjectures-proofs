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
import Erdos1062.Ws43.Erdos1062LowerBridge2

/-!
# Erdős Problem 1062: Two-prime grid, upper bound, and density

Formalization of Sections 2, 3, and 5 of Kruer–Kohlmeyer (hexagon:2611.00774v1):
rectangle decomposition on the `{2, 3}`-grid, forced-loss upper bound `f(n) ≤ U(n)`,
and the limiting density `U(n) / n → c`.
-/


@[expose] public section

open Filter
open scoped Topology

namespace Erdos1062Grid

/-- A set `A` of positive integers is fork-free if no element divides two distinct
other elements of `A`. -/
def ForkFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ({b | b ∈ A \ {a} ∧ a ∣ b} : Set ℕ).Subsingleton

/-- The extremal function from Erdős problem 1062: the largest size of a fork-free subset of
`{1,...,n}`. -/
noncomputable def f (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (fun k => ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k) n

/-- The `4`-adic factor of `E`. -/
def E4 : Set ℝ := ⋃ j : ℕ, Set.Ico (2 * (4 : ℝ) ^ j) ((4 : ℝ) ^ (j + 1))

/-- The `3`-adic factor of `E`. -/
def E3 : Set ℝ := ⋃ b : ℕ, Set.Ico (2 * (3 : ℝ) ^ b) ((3 : ℝ) ^ (b + 1))

/-- The set `E` of Section 1.1. -/
def E : Set ℝ := E4 ∩ E3

/-- The `3`-adic factor of `B`. -/
def B3 : Set ℝ := ⋃ b : ℕ, Set.Ico (10 * (3 : ℝ) ^ b) (12 * (3 : ℝ) ^ b)

/-- The `4`-adic factor of `B`. -/
def B4 : Set ℝ := ⋃ j : ℕ, Set.Ico ((4 : ℝ) ^ j) (5 / 4 * (4 : ℝ) ^ j)

/-- The set `B` of Section 1.1. -/
def B : Set ℝ := B3 ∩ B4

/-- The largest size of a fork-free subset of `{2^a * 3^b ≤ x}`. -/
noncomputable def R (x : ℝ) : ℕ :=
  open scoped Classical in
  if x < 1 then 0
  else 1 + ⌊Real.logb 4 x⌋₊ + ⌊Real.logb 3 x⌋₊ + if x ∈ E then 1 else 0

/-- The upper bound sum `U(n)` from Theorem 1.1. -/
noncomputable def U (n : ℕ) : ℕ :=
  open scoped Classical in
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
    (R ((n : ℝ) / m) - if (n : ℝ) / m ∈ B then 1 else 0)

/-- The `{2, 3}`-grid `S(x)` as a set of positive integers. -/
def S (x : ℝ) : Set ℕ :=
  {n : ℕ | ∃ a b : ℕ, n = 2 ^ a * 3 ^ b ∧ (n : ℝ) ≤ x}

/-- Lattice-point representation of `S(x)`. -/
noncomputable def gridSet (x : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (⌊Real.logb 2 x⌋₊ + 1) ×ˢ Finset.range (⌊Real.logb 3 x⌋₊ + 1)).filter
    (fun p => (2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2 ≤ x)

/-- Map from lattice point `(a, b)` to `2^a * 3^b`. -/
def gridVal (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * 3 ^ p.2

/-- Coordinatewise fork-free property on a finite set of lattice points. -/
def GridForkFree (W : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ W, (W.filter (fun q => q ≠ p ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2)).card ≤ 1

/-- The box capacity function `g(w, h)` from Section 2. -/
def g (w h : ℕ) : ℕ :=
  if w = 1 ∧ h = 1 then 1 else 1 + min w h

/-! ### Basic properties of `gridVal`, `gridSet`, `E`, `B`, `R` -/

lemma gridVal_pos (p : ℕ × ℕ) : 0 < gridVal p := by
  unfold gridVal
  positivity

lemma gridVal_injective : Function.Injective gridVal := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [gridVal] at h
  have ha : a₁ = a₂ := by
    by_contra hne
    have hlt_case : ∀ x₁ y₁ x₂ y₂ : ℕ,
        2 ^ x₁ * 3 ^ y₁ = 2 ^ x₂ * 3 ^ y₂ → x₁ < x₂ → False := by
      intro x₁ y₁ x₂ y₂ heq hlt
      have hd : 2 ^ (x₁ + 1) ∣ 2 ^ x₂ * 3 ^ y₂ :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) _
      rw [← heq] at hd
      have hc : Nat.Coprime (2 ^ (x₁ + 1)) (3 ^ y₁) := (by decide : Nat.Coprime 2 3).pow _ _
      have h2 : 2 ^ (x₁ + 1) ∣ 2 ^ x₁ := hc.dvd_of_dvd_mul_right hd
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt2 : 2 ^ x₁ < 2 ^ (x₁ + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (fun heq => hlt_case a₁ b₁ a₂ b₂ heq hlt)
    · exact absurd h.symm (fun heq => hlt_case a₂ b₂ a₁ b₁ heq hlt)
  subst ha
  have hb : 3 ^ b₁ = 3 ^ b₂ := mul_left_cancel₀ (by positivity) h
  have hb' : b₁ = b₂ := Nat.pow_right_injective (by norm_num) hb
  exact Prod.ext rfl hb'

lemma gridVal_dvd_iff (p q : ℕ × ℕ) :
    gridVal p ∣ gridVal q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  constructor
  · intro hd
    have hc2 : Nat.Coprime (2 ^ p.1) (3 ^ q.2) := (by decide : Nat.Coprime 2 3).pow _ _
    have hc3 : Nat.Coprime (3 ^ p.2) (2 ^ q.1) := (by decide : Nat.Coprime 3 2).pow _ _
    have h2 : 2 ^ p.1 ∣ 2 ^ q.1 := hc2.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hd)
    have h3 : 3 ^ p.2 ∣ 3 ^ q.2 := hc3.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) hd)
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2,
      (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3⟩
  · rintro ⟨h1, h2⟩
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 h1) (Nat.pow_dvd_pow 3 h2)

lemma forkFree_image_gridVal_iff (W : Finset (ℕ × ℕ)) :
    ForkFree (gridVal '' (W : Set (ℕ × ℕ))) ↔ GridForkFree W := by
  constructor
  · intro h p hp
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    simp only [Finset.mem_filter] at hq₁ hq₂
    have hsub := h (gridVal p) ⟨p, hp, rfl⟩
    have h1 : gridVal q₁ ∈ {b | b ∈ (gridVal '' (W : Set (ℕ × ℕ))) \ {gridVal p} ∧
        gridVal p ∣ b} := by
      refine ⟨⟨⟨q₁, hq₁.1, rfl⟩, ?_⟩, (gridVal_dvd_iff p q₁).mpr hq₁.2.2⟩
      intro heq
      exact hq₁.2.1 (gridVal_injective heq)
    have h2 : gridVal q₂ ∈ {b | b ∈ (gridVal '' (W : Set (ℕ × ℕ))) \ {gridVal p} ∧
        gridVal p ∣ b} := by
      refine ⟨⟨⟨q₂, hq₂.1, rfl⟩, ?_⟩, (gridVal_dvd_iff p q₂).mpr hq₂.2.2⟩
      intro heq
      exact hq₂.2.1 (gridVal_injective heq)
    exact gridVal_injective (hsub h1 h2)
  · intro h a ha
    rcases ha with ⟨p, hp, rfl⟩
    intro b₁ hb₁ b₂ hb₂
    rcases hb₁ with ⟨⟨⟨q₁, hq₁, rfl⟩, hne₁⟩, hd₁⟩
    rcases hb₂ with ⟨⟨⟨q₂, hq₂, rfl⟩, hne₂⟩, hd₂⟩
    have hle₁ := (gridVal_dvd_iff p q₁).mp hd₁
    have hle₂ := (gridVal_dvd_iff p q₂).mp hd₂
    have hcard := h p hp
    rw [Finset.card_le_one] at hcard
    have hqeq := hcard q₁
      (Finset.mem_filter.mpr ⟨hq₁, fun heq => hne₁ (congrArg gridVal heq), hle₁⟩) q₂
      (Finset.mem_filter.mpr ⟨hq₂, fun heq => hne₂ (congrArg gridVal heq), hle₂⟩)
    exact congrArg gridVal hqeq

lemma mem_gridSet_iff {x : ℝ} {p : ℕ × ℕ} :
    p ∈ gridSet x ↔ (2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2 ≤ x := by
  unfold gridSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ (3 : ℝ) ^ p.2 := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have h2 : (2 : ℝ) ^ p.1 ≤ x := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ p.2 := one_le_pow₀ (by norm_num)
    nlinarith
  have h3 : (3 : ℝ) ^ p.2 ≤ x := by
    have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 := one_le_pow₀ (by norm_num)
    nlinarith
  constructor
  · rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.logb_nonneg (by norm_num) hx1)]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using h2
  · rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.logb_nonneg (by norm_num) hx1)]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using h3

/-! ### Section 2: Rectangle decomposition and the two-prime grid -/

lemma antichain_box_card_le {A : Finset (ℕ × ℕ)} {x₀ x₁ y₀ y₁ : ℕ}
    (hsub : A ⊆ Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁)
    (hanti : ∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q) :
    A.card ≤ min (x₁ + 1 - x₀) (y₁ + 1 - y₀) := by
  have hinj1 : Set.InjOn Prod.fst (A : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rcases le_total p.2 q.2 with h2 | h2
    · exact hanti p hp q hq (le_of_eq heq) h2
    · exact (hanti q hq p hp (le_of_eq heq.symm) h2).symm
  have hinj2 : Set.InjOn Prod.snd (A : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rcases le_total p.1 q.1 with h1 | h1
    · exact hanti p hp q hq h1 (le_of_eq heq)
    · exact (hanti q hq p hp h1 (le_of_eq heq.symm)).symm
  have hc1 : A.card ≤ x₁ + 1 - x₀ := by
    calc A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hinj1).symm
      _ ≤ (Finset.Icc x₀ x₁).card := by
        apply Finset.card_le_card
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (hsub hp)).1
      _ = x₁ + 1 - x₀ := Nat.card_Icc x₀ x₁
  have hc2 : A.card ≤ y₁ + 1 - y₀ := by
    calc A.card = (A.image Prod.snd).card := (Finset.card_image_of_injOn hinj2).symm
      _ ≤ (Finset.Icc y₀ y₁).card := by
        apply Finset.card_le_card
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (hsub hp)).2
      _ = y₁ + 1 - y₀ := Nat.card_Icc y₀ y₁
  exact le_min hc1 hc2

lemma g_le_linear (w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    2 * g w h ≤ 2 * h + w := by
  unfold g
  split_ifs <;> omega

lemma g_eq_linear_iff (w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    2 * g w h = 2 * h + w ↔ w = 2 ∧ (h = 1 ∨ h = 2) := by
  unfold g
  split_ifs <;> omega

lemma g_one_le (h : ℕ) (hh : 1 ≤ h) :
    2 * g 1 h + 1 ≤ 2 * h + 1 := by
  unfold g
  split_ifs <;> omega

lemma g_one_eq_iff (h : ℕ) (hh : 1 ≤ h) :
    2 * g 1 h + 1 = 2 * h + 1 ↔ h = 1 ∨ h = 2 := by
  unfold g
  split_ifs <;> omega

/-- Lower bound for the first coordinate of rectangle `i`. -/
def rectLoA (L : List (ℕ × ℕ)) (i : Fin L.length) : ℕ :=
  if h : 0 < i.1 then (L[i.1 - 1]'(by omega)).1 + 1 else 0

/-- Lower bound for the second coordinate of rectangle `i`. -/
def rectLoB (L : List (ℕ × ℕ)) (i : Fin L.length) : ℕ :=
  if h : i.1 + 1 < L.length then (L[i.1 + 1]'h).2 + 1 else 0

/-- Rectangle `R_i` associated to the sorted list `L` of maximal elements. -/
def rect (L : List (ℕ × ℕ)) (i : Fin L.length) : Finset (ℕ × ℕ) :=
  Finset.Icc (rectLoA L i) (L[i]).1 ×ˢ Finset.Icc (rectLoB L i) (L[i]).2

/-- Width `w_i` of rectangle `R_i`. -/
def rectW (L : List (ℕ × ℕ)) (i : Fin L.length) : ℕ :=
  (L[i]).1 + 1 - rectLoA L i

/-- Height `h_i` of rectangle `R_i`. -/
def rectH (L : List (ℕ × ℕ)) (i : Fin L.length) : ℕ :=
  (L[i]).2 + 1 - rectLoB L i

lemma rectW_pos (L : List (ℕ × ℕ))
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) (i : Fin L.length) :
    1 ≤ rectW L i := by
  unfold rectW rectLoA
  split_ifs with h
  · have hlt := (List.pairwise_iff_getElem.mp hsort) (i.1 - 1) i.1 (by omega) i.2 (by omega)
    have : (L[i.1 - 1]'(by omega)).1 < (L[i]).1 := hlt.1
    omega
  · omega

lemma rectH_pos (L : List (ℕ × ℕ))
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) (i : Fin L.length) :
    1 ≤ rectH L i := by
  unfold rectH rectLoB
  split_ifs with h
  · have hlt := (List.pairwise_iff_getElem.mp hsort) i.1 (i.1 + 1) i.2 h (by omega)
    have : (L[i.1 + 1]'h).2 < (L[i]).2 := hlt.2
    omega
  · simp

lemma sum_rectW_range (L : List (ℕ × ℕ))
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    ∀ (k : ℕ) (hk : k ≤ L.length) (hk0 : 0 < k),
      (∑ i ∈ Finset.range k,
        (if hi : i < L.length then rectW L ⟨i, hi⟩ else 0)) =
      (L[k - 1]'(by omega)).1 + 1 := by
  intro k hk hk0
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hk0' : k = 0
    · subst hk0'
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [dite_eq_left (by omega)]
      simp [rectW, rectLoA]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0'
      rw [ih (by omega) hkpos, dite_eq_left (by omega)]
      simp only [rectW, rectLoA, hkpos, ↓reduceDIte, Fin.getElem_fin, Nat.add_sub_cancel]
      have hlt := (List.pairwise_iff_getElem.mp hsort) (k - 1) k (by omega) (by omega) (by omega)
      have : (L[k - 1]'(by omega)).1 < (L[k]'(by omega)).1 := hlt.1
      omega

lemma sum_rectW (L : List (ℕ × ℕ)) (hL : 0 < L.length)
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    ∑ i : Fin L.length, rectW L i = (L[L.length - 1]' (Nat.sub_lt hL zero_lt_one)).1 + 1 := by
  have h1 := sum_rectW_range L hsort L.length le_rfl hL
  rw [← Fin.sum_univ_eq_sum_range (f := fun i =>
    if hi : i < L.length then rectW L ⟨i, hi⟩ else 0)] at h1
  convert h1 using 2 with i
  simp [i.2]

lemma sum_rectH_aux (L : List (ℕ × ℕ))
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    ∀ k (hk : k < L.length),
      ∑ i ∈ Finset.Ico k L.length,
        (if hi : i < L.length then rectH L ⟨i, hi⟩ else 0) =
      (L[k]'hk).2 + 1 := by
  intro k hk
  have hdec : ∀ d (hd : k + d = L.length),
      ∑ i ∈ Finset.Ico k L.length,
        (if hi : i < L.length then rectH L ⟨i, hi⟩ else 0) =
      (L[k]'hk).2 + 1 := by
    intro d
    induction d generalizing k with
    | zero => intro hd; omega
    | succ d ih =>
      intro hd
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [dite_eq_left hk]
      by_cases hd0 : d = 0
      · subst hd0
        have hIco : Finset.Ico (k + 1) L.length = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hIco, Finset.sum_empty, add_zero]
        simp only [rectH, rectLoB, Fin.getElem_fin]
        rw [dite_eq_right (by omega)]
        omega
      · have hk1 : k + 1 < L.length := by omega
        rw [ih (k + 1) hk1 (by omega)]
        simp only [rectH, rectLoB, hk1, ↓reduceDIte, Fin.getElem_fin]
        have hlt := (List.pairwise_iff_getElem.mp hsort) k (k + 1) hk hk1 (by omega)
        have : (L[k + 1]'hk1).2 < (L[k]'hk).2 := hlt.2
        omega
  exact hdec (L.length - k) (by omega)

lemma sum_rectH (L : List (ℕ × ℕ)) (hL : 0 < L.length)
    (hsort : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    ∑ i : Fin L.length, rectH L i = (L[0]'hL).2 + 1 := by
  have h1 := sum_rectH_aux L hsort 0 hL
  rw [Nat.Ico_zero_eq_range] at h1
  rw [← Fin.sum_univ_eq_sum_range (f := fun i =>
    if hi : i < L.length then rectH L ⟨i, hi⟩ else 0)] at h1
  convert h1 using 2 with i
  simp [i.2]

/-- **Lemma 2.1 (Rectangle decomposition)**:
Every nonempty `GridForkFree` set `W` admits a sorted list `L` of maximal elements
whose rectangles `rect L i` partition `W` into boxes of width `rectW L i` and height `rectH L i`,
with `(W ∩ rect L i).card ≤ g (rectW L i) (rectH L i)` and
`2 * W.card ≤ 2 * (L[0].2 + 1) + (L[L.length - 1].1 + 1)`. -/
theorem lemma_2_1 {W : Finset (ℕ × ℕ)} (hne : W.Nonempty) (hff : GridForkFree W) :
    ∃ (L : List (ℕ × ℕ)) (hL : 0 < L.length),
      (∀ p ∈ L, p ∈ W) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (∀ i j : Fin L.length, i ≠ j → Disjoint (rect L i) (rect L j)) ∧
      (W ⊆ Finset.univ.biUnion (rect L)) ∧
      (∀ i : Fin L.length, L[i] ∈ W ∩ rect L i) ∧
      (∀ i : Fin L.length, (W ∩ rect L i).card ≤ g (rectW L i) (rectH L i)) := by
  classical
  let M : Finset (ℕ × ℕ) := W.filter (fun p => ∀ q ∈ W, p.1 ≤ q.1 → p.2 ≤ q.2 → q = p)
  have hmax_ex : ∀ w ∈ W, ∃ m ∈ M, w.1 ≤ m.1 ∧ w.2 ≤ m.2 := by
    intro w hw
    let C := W.filter (fun q => w.1 ≤ q.1 ∧ w.2 ≤ q.2)
    have hCne : C.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl, le_rfl⟩⟩
    obtain ⟨m, hmC, hmmax⟩ := Finset.exists_max_image C (fun q => q.1 + q.2) hCne
    rcases Finset.mem_filter.mp hmC with ⟨hmW, hw1, hw2⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨hmW, ?_⟩, hw1, hw2⟩
    intro q hqW hm1 hm2
    have hqC : q ∈ C := Finset.mem_filter.mpr ⟨hqW, le_trans hw1 hm1, le_trans hw2 hm2⟩
    have hsum := hmmax q hqC
    ext <;> omega
  have hMne : M.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨m, hm, _⟩ := hmax_ex w hw
    exact ⟨m, hm⟩
  let L : List (ℕ × ℕ) := ((M.image toLex).sort (· ≤ ·)).map ofLex
  have hLmem : ∀ p, p ∈ L ↔ p ∈ M := by
    intro p
    simp only [L, List.mem_map, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨a, ha, rfl⟩, rfl⟩; exact ha
    · intro hp; exact ⟨toLex p, ⟨p, hp, rfl⟩, rfl⟩
  have hLlen : 0 < L.length := by
    obtain ⟨m, hm⟩ := hMne
    exact List.length_pos_of_mem ((hLmem m).mpr hm)
  have hLsub : ∀ p ∈ L, p ∈ W := fun p hp => (Finset.mem_filter.mp ((hLmem p).mp hp)).1
  have hLsorted : L.Pairwise (fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := by
    rw [List.pairwise_map]
    refine ((M.image toLex).pairwise_sort (· ≤ ·)).imp ?_
    intro a b hab
    simpa [Prod.Lex.le_iff] using hab
  have hLnodup : L.Nodup :=
    ((M.image toLex).sort_nodup (· ≤ ·)).map (fun a b h => by simpa using h)
  have hLpair : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
    refine List.Pairwise.imp_of_mem ?_ (hLsorted.and hLnodup)
    intro p q hp hq ⟨hpq_lex, hpqne⟩
    have hpq1 : p.1 ≤ q.1 := by rcases hpq_lex with h | ⟨h, _⟩ <;> omega
    have hpM := Finset.mem_filter.mp ((hLmem p).mp hp)
    have hqM := Finset.mem_filter.mp ((hLmem q).mp hq)
    have hnot2 : ¬ (p.2 ≤ q.2) := fun h2 => hpqne (hpM.2 q hqM.1 hpq1 h2).symm
    have hlt2 : q.2 < p.2 := lt_of_not_ge hnot2
    have hne1 : p.1 ≠ q.1 := by
      intro heq1
      exact hpqne (hqM.2 p hpM.1 (le_of_eq heq1.symm) (le_of_lt hlt2))
    exact ⟨lt_of_le_of_ne hpq1 hne1, hlt2⟩
  refine ⟨L, hLlen, hLsub, hLpair, ?_, ?_, ?_, ?_⟩
  · -- Disjointness
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [rect, Finset.mem_product, Finset.mem_Icc] at hpi hpj
    have hj0 : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hle : i.1 ≤ j.1 - 1 := Nat.le_sub_one_of_lt hlt
    have hpair := List.pairwise_iff_getElem.mp hLpair
    have hi1 : (L[i]).1 ≤ (L[j.1 - 1]'(by omega)).1 := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · simp [heq]
      · exact le_of_lt (hpair i.1 (j.1 - 1) i.2 (by omega) hlt').1
    have hlo : rectLoA L j = (L[j.1 - 1]'(by omega)).1 + 1 := by
      simp [rectLoA, hj0]
    omega
  · -- Coverage
    intro w hw
    obtain ⟨m, hmM, hw1, hw2⟩ := hmax_ex w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp ((hLmem m).mpr hmM)
    have hi' : ∃ i : Fin L.length, w.1 ≤ (L[i]).1 ∧ w.2 ≤ (L[i]).2 :=
      ⟨⟨i, hi.1⟩, by simpa [hi.2] using hw1, by simpa [hi.2] using hw2⟩
    rcases hi' with ⟨i, hwi1, hwi2⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [rect, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, hwi1⟩, ⟨?_, hwi2⟩⟩
    · unfold rectLoA
      split_ifs with hi0
      · by_contra hle
        push Not at hle
        have hlt_prev : w.1 ≤ (L[i.1 - 1]'(by omega)).1 := by omega
        have hpair := List.pairwise_iff_getElem.mp hLpair
        have hprev := hpair (i.1 - 1) i.1 (by omega) i.2 (by omega)
        have hw_lt_prev2 : w.2 < (L[i.1 - 1]'(by omega)).2 := lt_of_le_of_lt hwi2 hprev.2
        have hw_ne_i : w ≠ L[i] := by
          intro heq
          rw [heq] at hlt_prev
          simp only [Fin.getElem_fin] at hlt_prev
          omega
        have hw_ne_prev : w ≠ L[i.1 - 1]'(by omega) := by
          intro heq
          rw [heq] at hw_lt_prev2
          exact lt_irrefl _ hw_lt_prev2
        have hprev_ne_i : (L[i.1 - 1]'(by omega)) ≠ L[i] := by
          intro heq
          have : (L[i.1 - 1]'(by omega)).1 = (L[i]).1 := congrArg Prod.fst heq
          simp only [Fin.getElem_fin] at this
          omega
        have hcard := hff w hw
        rw [Finset.card_le_one] at hcard
        have heq := hcard (L[i])
          (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem _), hw_ne_i.symm, hwi1, hwi2⟩)
          (L[i.1 - 1]'(by omega))
          (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem _), hw_ne_prev.symm, hlt_prev,
            le_of_lt hw_lt_prev2⟩)
        exact hprev_ne_i heq.symm
      · exact Nat.zero_le _
    · unfold rectLoB
      split_ifs with hin
      · by_contra hle
        push Not at hle
        have hlt_next : w.2 ≤ (L[i.1 + 1]'hin).2 := by omega
        have hpair := List.pairwise_iff_getElem.mp hLpair
        have hnext := hpair i.1 (i.1 + 1) i.2 hin (by omega)
        have hw_lt_next1 : w.1 < (L[i.1 + 1]'hin).1 := lt_of_le_of_lt hwi1 hnext.1
        have hw_ne_i : w ≠ L[i] := by
          intro heq
          rw [heq] at hlt_next
          simp only [Fin.getElem_fin] at hlt_next
          omega
        have hw_ne_next : w ≠ L[i.1 + 1]'hin := by
          intro heq
          rw [heq] at hw_lt_next1
          exact lt_irrefl _ hw_lt_next1
        have hnext_ne_i : (L[i.1 + 1]'hin) ≠ L[i] := by
          intro heq
          have : (L[i.1 + 1]'hin).1 = (L[i]).1 := congrArg Prod.fst heq
          simp only [Fin.getElem_fin] at this
          omega
        have hcard := hff w hw
        rw [Finset.card_le_one] at hcard
        have heq := hcard (L[i])
          (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem _), hw_ne_i.symm, hwi1, hwi2⟩)
          (L[i.1 + 1]'hin)
          (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem _), hw_ne_next.symm,
            le_of_lt hw_lt_next1, hlt_next⟩)
        exact hnext_ne_i heq.symm
      · exact Nat.zero_le _
  · -- Corner membership
    intro i
    refine Finset.mem_inter.mpr ⟨hLsub _ (List.getElem_mem _), ?_⟩
    simp only [rect, Finset.mem_product, Finset.mem_Icc]
    have hw := rectW_pos L hLpair i
    have hh := rectH_pos L hLpair i
    unfold rectW at hw
    unfold rectH at hh
    omega
  · -- Box bound
    intro i
    let C := (W ∩ rect L i).erase (L[i])
    have hCi : L[i] ∈ W ∩ rect L i := by
      refine Finset.mem_inter.mpr ⟨hLsub _ (List.getElem_mem _), ?_⟩
      simp only [rect, Finset.mem_product, Finset.mem_Icc]
      have hw := rectW_pos L hLpair i
      have hh := rectH_pos L hLpair i
      unfold rectW at hw
      unfold rectH at hh
      omega
    have hcard_eq : (W ∩ rect L i).card = C.card + 1 :=
      (Finset.card_erase_add_one hCi).symm
    have hCsub : C ⊆ rect L i :=
        Finset.Subset.trans (Finset.erase_subset _ _) Finset.inter_subset_right
    have hCanti : ∀ p ∈ C, ∀ q ∈ C, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q := by
      intro p hp q hq hpq1 hpq2
      by_contra hne_pq
      rcases Finset.mem_erase.mp hp with ⟨hpne, hpWi⟩
      rcases Finset.mem_erase.mp hq with ⟨hqne, hqWi⟩
      have hpW := (Finset.mem_inter.mp hpWi).1
      have hqW := (Finset.mem_inter.mp hqWi).1
      have hpR := Finset.mem_product.mp (Finset.mem_inter.mp hpWi).2
      have hpi1 : p.1 ≤ (L[i]).1 := (Finset.mem_Icc.mp hpR.1).2
      have hpi2 : p.2 ≤ (L[i]).2 := (Finset.mem_Icc.mp hpR.2).2
      have hcard := hff p hpW
      rw [Finset.card_le_one] at hcard
      have heq := hcard q (Finset.mem_filter.mpr ⟨hqW, fun h => hne_pq h.symm, hpq1, hpq2⟩)
        (L[i]) (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem _), hpne.symm, hpi1, hpi2⟩)
      exact hqne heq
    have hCbox := antichain_box_card_le hCsub hCanti
    change C.card ≤ min (rectW L i) (rectH L i) at hCbox
    unfold g
    split_ifs with h11
    · have hw1 : rectLoA L i = (L[i]).1 := by
        have := h11.1; unfold rectW at this; have := rectW_pos L hLpair i; omega
      have hh1 : rectLoB L i = (L[i]).2 := by
        have := h11.2; unfold rectH at this; have := rectH_pos L hLpair i; omega
      have hCempty : C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hpne, hpWi⟩
        have hpR := Finset.mem_product.mp (Finset.mem_inter.mp hpWi).2
        have h1 := Finset.mem_Icc.mp hpR.1
        have h2 := Finset.mem_Icc.mp hpR.2
        apply hpne
        ext <;> omega
      rw [hcard_eq, hCempty, Finset.card_empty]
    · rw [hcard_eq]
      omega

lemma floor_logb_eq {b x : ℝ} {n : ℕ} (hb : 1 < b) (hx : 1 ≤ x)
    (h1 : b ^ n ≤ x) (h2 : x < b ^ (n + 1)) : ⌊Real.logb b x⌋₊ = n := by
  have hx0 : 0 < x := by linarith
  rw [Nat.floor_eq_iff (Real.logb_nonneg hb hx),
    Real.le_logb_iff_rpow_le hb hx0,
    Real.logb_lt_iff_lt_rpow hb hx0]
  refine ⟨?_, ?_⟩
  · simpa [Real.rpow_natCast] using h1
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    exact h2

lemma R_eq_formula {x : ℝ} (hx : 1 ≤ x) :
    R x = ⌊Real.logb 2 x⌋₊ / 2 + ⌊Real.logb 3 x⌋₊ + 1 +
      if ⌊Real.logb 2 x⌋₊ % 2 = 1 ∧ 2 * (3 : ℝ) ^ ⌊Real.logb 3 x⌋₊ ≤ x then 1 else 0 := by
  have hx0 : 0 < x := by linarith
  have hlog4 : ⌊Real.logb 4 x⌋₊ = ⌊Real.logb 2 x⌋₊ / 2 := by
    have hdiv : Real.logb 4 x = Real.logb 2 x / 2 := by
      rw [Real.logb, Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hle := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
    have hlt := Nat.lt_floor_add_one (Real.logb 2 x)
    rw [hdiv, Nat.floor_eq_iff (div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
      (by norm_num))]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      have : ((⌊Real.logb 2 x⌋₊ / 2 : ℕ) : ℝ) * 2 ≤ ⌊Real.logb 2 x⌋₊ := by
        exact_mod_cast Nat.div_mul_le_self _ 2
      linarith
    · rw [div_lt_iff₀ (by norm_num)]
      have : (⌊Real.logb 2 x⌋₊ : ℝ) + 1 ≤ ((⌊Real.logb 2 x⌋₊ / 2 : ℕ) + 1 : ℝ) * 2 := by
        norm_cast; omega
      linarith
  have hE4 : x ∈ E4 ↔ ⌊Real.logb 2 x⌋₊ % 2 = 1 := by
    simp only [E4, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨j, hlo, hhi⟩
      have ha : ⌊Real.logb 2 x⌋₊ = 2 * j + 1 := by
        refine floor_logb_eq (by norm_num) hx ?_ ?_
        · calc (2 : ℝ) ^ (2 * j + 1) = 2 * (4 : ℝ) ^ j := by rw [pow_succ', pow_mul]; norm_num
            _ ≤ x := hlo
        · calc x < (4 : ℝ) ^ (j + 1) := hhi
            _ = (2 : ℝ) ^ (2 * j + 1 + 1) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]; ring_nf
      omega
    · intro hmod
      refine ⟨⌊Real.logb 2 x⌋₊ / 2, ?_, ?_⟩
      · have hle := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
        rw [Real.le_logb_iff_rpow_le (by norm_num) hx0] at hle
        have hexp : ⌊Real.logb 2 x⌋₊ = 2 * (⌊Real.logb 2 x⌋₊ / 2) + 1 := by omega
        calc 2 * (4 : ℝ) ^ (⌊Real.logb 2 x⌋₊ / 2)
            = (2 : ℝ) ^ (2 * (⌊Real.logb 2 x⌋₊ / 2) + 1) := by
              rw [pow_succ', pow_mul]; norm_num
          _ = (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) := by rw [← hexp, Real.rpow_natCast]
          _ ≤ x := hle
      · have hlt := Nat.lt_floor_add_one (Real.logb 2 x)
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx0] at hlt
        have hexp : ⌊Real.logb 2 x⌋₊ + 1 = 2 * (⌊Real.logb 2 x⌋₊ / 2 + 1) := by omega
        calc x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := hlt
          _ = (2 : ℝ) ^ (2 * (⌊Real.logb 2 x⌋₊ / 2 + 1)) := by
              rw [show (⌊Real.logb 2 x⌋₊ : ℝ) + 1 = ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) by norm_cast,
                Real.rpow_natCast, hexp]
          _ = (4 : ℝ) ^ (⌊Real.logb 2 x⌋₊ / 2 + 1) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
  have hE3 : x ∈ E3 ↔ 2 * (3 : ℝ) ^ ⌊Real.logb 3 x⌋₊ ≤ x := by
    simp only [E3, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨b, hlo, hhi⟩
      have hb : ⌊Real.logb 3 x⌋₊ = b := by
        refine floor_logb_eq (by norm_num) hx ?_ hhi
        have : (3 : ℝ) ^ b ≤ 2 * (3 : ℝ) ^ b := by
          have : (0 : ℝ) ≤ (3 : ℝ) ^ b := by positivity
          linarith
        linarith
      rwa [hb]
    · intro hle
      refine ⟨⌊Real.logb 3 x⌋₊, hle, ?_⟩
      have hlt := Nat.lt_floor_add_one (Real.logb 3 x)
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3) hx0] at hlt
      rw [show (⌊Real.logb 3 x⌋₊ : ℝ) + 1 = ((⌊Real.logb 3 x⌋₊ + 1 : ℕ) : ℝ) by norm_cast,
        Real.rpow_natCast] at hlt
      exact hlt
  unfold R
  rw [ite_eq_right (not_lt_of_ge hx), hlog4]
  simp only [E, Set.mem_inter_iff, hE4, hE3]
  omega

lemma card_le_R_of_gridForkFree {x : ℝ} (hx : 1 ≤ x) {W : Finset (ℕ × ℕ)}
    (hsub : W ⊆ gridSet x) (hff : GridForkFree W) : W.card ≤ R x := by
  by_cases hne : W.Nonempty
  · obtain ⟨L, hL, hLsub, hLpair, hdisj, hcov, _, hbox⟩ := lemma_2_1 hne hff
    have hcard_sum : W.card = ∑ i : Fin L.length, (W ∩ rect L i).card := by
      have hW_eq : W = Finset.univ.biUnion (fun i : Fin L.length => W ∩ rect L i) := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
        constructor
        · intro hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hp)
          exact ⟨i, hp, hi⟩
        · rintro ⟨i, hp, _⟩; exact hp
      conv_lhs => rw [hW_eq]
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj i j hij)
    have h2card : 2 * W.card ≤
        2 * ((L[0]'hL).2 + 1) + ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
      calc 2 * W.card
          = ∑ i : Fin L.length, 2 * (W ∩ rect L i).card := by
            rw [hcard_sum, Finset.mul_sum]
        _ ≤ ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) := by
            apply Finset.sum_le_sum
            intro i _
            exact Nat.mul_le_mul_left 2 (hbox i)
        _ ≤ ∑ i : Fin L.length, (2 * rectH L i + rectW L i) := by
            apply Finset.sum_le_sum
            intro i _
            exact g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i)
        _ = 2 * ∑ i : Fin L.length, rectH L i + ∑ i : Fin L.length, rectW L i := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 2 * ((L[0]'hL).2 + 1) +
            ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
            rw [sum_rectH L hL hLpair, sum_rectW L hL hLpair]
    have hb0 : (L[0]'hL).2 ≤ ⌊Real.logb 3 x⌋₊ := by
      have hp := hsub (hLsub (L[0]'hL) (List.getElem_mem hL))
      rw [mem_gridSet_iff] at hp
      have h3 : (3 : ℝ) ^ (L[0]'hL).2 ≤ x := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (L[0]'hL).1 := one_le_pow₀ (by norm_num)
        nlinarith
      rw [Nat.le_floor_iff (Real.logb_nonneg (by norm_num) hx)]
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using h3
    have har : (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ ⌊Real.logb 2 x⌋₊ := by
      have hp := hsub (hLsub (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one))
        (List.getElem_mem (Nat.sub_lt hL zero_lt_one)))
      rw [mem_gridSet_iff] at hp
      have h2 : (2 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ x := by
        have : (1 : ℝ) ≤ (3 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).2 :=
          one_le_pow₀ (by norm_num)
        nlinarith
      rw [Nat.le_floor_iff (Real.logb_nonneg (by norm_num) hx)]
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using h2
    rw [R_eq_formula hx]
    split_ifs with hcond
    · omega
    · by_cases hmod : ⌊Real.logb 2 x⌋₊ % 2 = 0
      · omega
      · have hmod1 : ⌊Real.logb 2 x⌋₊ % 2 = 1 := by omega
        have hnot23 : ¬ (2 * (3 : ℝ) ^ ⌊Real.logb 3 x⌋₊ ≤ x) := fun h => hcond ⟨hmod1, h⟩
        by_contra hgt
        have h2eq : 2 * W.card = 2 * (⌊Real.logb 3 x⌋₊ + 1) + (⌊Real.logb 2 x⌋₊ + 1) := by
          omega
        have hb0_eq : (L[0]'hL).2 = ⌊Real.logb 3 x⌋₊ := by omega
        have hsum_eq : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) =
            ∑ i : Fin L.length, (2 * rectH L i + rectW L i) := by
          have hle1 : ∑ i : Fin L.length, 2 * (W ∩ rect L i).card ≤
              ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) :=
            Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (hbox i))
          have hle2 : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) ≤
              ∑ i : Fin L.length, (2 * rectH L i + rectW L i) :=
            Finset.sum_le_sum (fun i _ =>
              g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))
          have heq3 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
              2 * ((L[0]'hL).2 + 1) +
              ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair,
              sum_rectW L hL hLpair]
          rw [hcard_sum, Finset.mul_sum] at h2eq
          omega
        have hi0 : 2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) =
            2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩ := by
          have hle_all : ∀ i : Fin L.length,
              2 * g (rectW L i) (rectH L i) ≤ 2 * rectH L i + rectW L i :=
            fun i => g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i)
          exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle_all i)).mp hsum_eq
            ⟨0, hL⟩ (Finset.mem_univ _)
        have hw0 : rectW L ⟨0, hL⟩ = 2 :=
          ((g_eq_linear_iff _ _ (rectW_pos L hLpair ⟨0, hL⟩)
            (rectH_pos L hLpair ⟨0, hL⟩)).mp hi0).1
        have ha0 : (L[0]'hL).1 = 1 := by
          unfold rectW rectLoA at hw0
          simp only [lt_self_iff_false, ↓reduceDIte, tsub_zero, Fin.getElem_fin] at hw0
          omega
        have hp0 := hsub (hLsub (L[0]'hL) (List.getElem_mem hL))
        rw [mem_gridSet_iff, ha0, hb0_eq] at hp0
        simp only [pow_one] at hp0
        exact hnot23 hp0
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

lemma gridForkFree_singleton (p : ℕ × ℕ) : GridForkFree {p} := by
  intro q hq
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb
  rw [ha.1, hb.1]

lemma gridForkFree_pair (p q : ℕ × ℕ) : GridForkFree {p, q} := by
  intro r hr
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr ha hb
  rcases hr with rfl | rfl <;> rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
    first | rfl | exact absurd rfl ha.2.1 | exact absurd rfl hb.2.1

lemma gridForkFree_triple (a b : ℕ) :
    GridForkFree {(a, b), (a - 1, b), (a, b - 1)} := by
  intro p hp
  rw [Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp hq₁ hq₂
  rcases hp with rfl | rfl | rfl <;>
    rcases hq₁.1 with rfl | rfl | rfl <;>
    rcases hq₂.1 with rfl | rfl | rfl <;>
    (try rfl) <;>
    (have h1 := hq₁.2.2; have h2 := hq₂.2.2; dsimp only at h1 h2;
      first
      | exact absurd (Prod.ext (by omega) (by omega)) hq₁.2.1
      | exact absurd (Prod.ext (by omega) (by omega)) hq₂.2.1
      | exact Prod.ext (by omega) (by omega))

lemma exists_gridForkFree_eq_R {x : ℝ} (hx : 1 ≤ x) :
    ∃ W ⊆ gridSet x, GridForkFree W ∧ W.card = R x := by
  have hx0 : 0 < x := by linarith
  let astar := ⌊Real.logb 2 x⌋₊
  let bstar := ⌊Real.logb 3 x⌋₊
  let β : ℕ → ℕ := fun a => ⌊Real.logb 3 (x / (2 : ℝ) ^ a)⌋₊
  have h2a_le : ∀ a ≤ astar, (2 : ℝ) ^ a ≤ x := by
    intro a ha
    have hle := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hx0] at hle
    calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (astar : ℝ) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) ha
      _ ≤ x := hle
  have hbeta_astar : β astar = 0 := by
    have hpos : 0 < x / (2 : ℝ) ^ astar := by positivity
    have hge : 1 ≤ x / (2 : ℝ) ^ astar := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact h2a_le astar le_rfl
    have hlt2 : x / (2 : ℝ) ^ astar < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt := Nat.lt_floor_add_one (Real.logb 2 x)
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx0] at hlt
      calc x < (2 : ℝ) ^ ((astar : ℝ) + 1) := hlt
        _ = 2 * (2 : ℝ) ^ astar := by
          rw [show ((astar : ℝ) + 1) = ((astar + 1 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast,
            pow_succ']
    have hlt3 : x / (2 : ℝ) ^ astar < 3 := by linarith
    rw [Nat.floor_eq_zero]
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    simpa using hlt3
  have hbeta_step : ∀ a, a + 2 ≤ astar →
      β (a + 2) + 1 ≤ β a ∧ β a ≤ β (a + 2) + 2 := by
    intro a ha
    have hpos1 : 0 < x / (2 : ℝ) ^ (a + 2) := by positivity
    have hge1 : 1 ≤ x / (2 : ℝ) ^ (a + 2) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact h2a_le (a + 2) ha
    have hdiv : x / (2 : ℝ) ^ a = 4 * (x / (2 : ℝ) ^ (a + 2)) := by
      rw [pow_add]; ring
    have hlo : (3 : ℝ) ^ (β (a + 2) + 1) ≤ x / (2 : ℝ) ^ a := by
      have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hge1)
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hpos1] at hfl
      rw [hdiv, pow_succ]
      have : (3 : ℝ) ^ (β (a + 2) : ℝ) = (3 : ℝ) ^ β (a + 2) := by norm_cast
      nlinarith
    have hhi : x / (2 : ℝ) ^ a < (3 : ℝ) ^ (β (a + 2) + 3) := by
      have hfl := Nat.lt_floor_add_one (Real.logb 3 (x / (2 : ℝ) ^ (a + 2)))
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3) hpos1] at hfl
      rw [hdiv]
      have : (3 : ℝ) ^ ((β (a + 2) : ℝ) + 1) = (3 : ℝ) ^ (β (a + 2) + 1) := by norm_cast
      rw [this] at hfl
      calc 4 * (x / (2 : ℝ) ^ (a + 2)) < 4 * (3 : ℝ) ^ (β (a + 2) + 1) := by linarith
        _ = 4 * 3 * (3 : ℝ) ^ β (a + 2) := by rw [pow_succ]; ring
        _ < (3 : ℝ) ^ 3 * (3 : ℝ) ^ β (a + 2) := by
          have : (0 : ℝ) < (3 : ℝ) ^ β (a + 2) := by positivity
          nlinarith
        _ = (3 : ℝ) ^ (β (a + 2) + 3) := by rw [← pow_add]; ring_nf
    have hpos0 : 0 < x / (2 : ℝ) ^ a := by positivity
    have hge0 : 1 ≤ x / (2 : ℝ) ^ a := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (β (a + 2) + 1) := one_le_pow₀ (by norm_num)
      linarith
    constructor
    · rw [Nat.le_floor_iff (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hge0)]
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hpos0]
      exact_mod_cast hlo
    · have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hge0)
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hpos0, Real.rpow_natCast] at hfl
      have hlt3 : (3 : ℝ) ^ β a < (3 : ℝ) ^ (β (a + 2) + 3) := lt_of_le_of_lt hfl hhi
      have hlt_exp : β a < β (a + 2) + 3 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp (by exact_mod_cast hlt3)
      omega
  have hbeta_mem : ∀ a ≤ astar, (a, β a) ∈ gridSet x := by
    intro a ha
    rw [mem_gridSet_iff]
    have hge : 1 ≤ x / (2 : ℝ) ^ a := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact h2a_le a ha
    have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hge)
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) (by positivity)] at hfl
    rw [le_div_iff₀ (by positivity)] at hfl
    have : (2 : ℝ) ^ a * (3 : ℝ) ^ β a = (3 : ℝ) ^ (β a : ℝ) * (2 : ℝ) ^ a := by
      norm_cast; ring
    linarith
  have hbeta_prev_mem : ∀ a, 1 ≤ a → a ≤ astar → (a - 1, β a) ∈ gridSet x := by
    intro a ha1 ha
    rw [mem_gridSet_iff]
    have hmem := hbeta_mem a ha
    rw [mem_gridSet_iff] at hmem
    have hpow : (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ a := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a 1)
    have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ β a := by positivity
    nlinarith
  have hbeta_down_mem : ∀ a ≤ astar, 1 ≤ β a → (a, β a - 1) ∈ gridSet x := by
    intro a ha hb1
    rw [mem_gridSet_iff]
    have hmem := hbeta_mem a ha
    rw [mem_gridSet_iff] at hmem
    have hpow : (3 : ℝ) ^ (β a - 1) ≤ (3 : ℝ) ^ β a := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 1)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ a := by positivity
    nlinarith
  let r := astar / 2 + 1
  let col : ℕ → ℕ := fun k => if astar % 2 = 0 then 2 * k else 2 * k + 1
  let h : ℕ → ℕ := fun k =>
    if k + 1 < r then β (col k) - β (col (k + 1)) else 1
  have hcol_le : ∀ k < r, col k ≤ astar := by
    intro k hk
    unfold col r at *
    split_ifs <;> omega
  have h_bounds : ∀ k < r, h k = 1 ∨ h k = 2 := by
    intro k hk
    unfold h
    split_ifs with hk1
    · have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
      have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
      rw [hcol_eq]
      omega
    · left; rfl
  have hsum_h : ∑ k ∈ Finset.range r, h k = β (col 0) + 1 := by
    have hdec : ∀ d (k : ℕ), k + d = r → 0 < d →
        ∑ i ∈ Finset.Ico k r, h i = β (col k) + 1 := by
      intro d
      induction d with
      | zero => intro k _ hd; omega
      | succ d ih =>
        intro k hkd _
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        by_cases hd0 : d = 0
        · subst hd0
          have hIco : Finset.Ico (k + 1) r = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hIco, Finset.sum_empty, add_zero]
          have hcol_last : col k = astar := by unfold col r at *; split_ifs at * <;> omega
          have hnot : ¬ (k + 1 < r) := by omega
          simp only [h, hnot, ↓reduceIte, hcol_last, hbeta_astar]
        · have hk1 : k + 1 < r := by omega
          rw [ih (k + 1) (by omega) (Nat.pos_of_ne_zero hd0)]
          have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
          have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
          simp only [h, hk1, ↓reduceIte, hcol_eq]
          omega
    have h1 := hdec r 0 (zero_add r) (by omega)
    rwa [Nat.Ico_zero_eq_range] at h1
  let box : ℕ → Finset (ℕ × ℕ) := fun k =>
    if astar % 2 = 0 ∧ k = 0 then
      if h k = 2 then {(0, β 0), (0, β 0 - 1)} else {(0, β 0)}
    else
      if h k = 2 then {(col k, β (col k)), (col k - 1, β (col k)), (col k, β (col k) - 1)}
      else {(col k, β (col k)), (col k - 1, β (col k))}
  let W := (Finset.range r).biUnion box
  have hbox_sub : ∀ k < r, box k ⊆ gridSet x := by
    intro k hk p hp
    have hca : col k ≤ astar := hcol_le k hk
    unfold box at hp
    split_ifs at hp with h0 h2 h2'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hbeta_mem 0 (Nat.zero_le _)
      · have h1r : 1 < r := by
          by_contra hle
          have hnot : ¬ (0 + 1 < r) := by omega
          simp [h, h0.2, hnot] at h2
        have hstep := hbeta_step 0 (by unfold r at h1r; omega)
        exact hbeta_down_mem 0 (Nat.zero_le _) (by omega)
    · simp only [Finset.mem_singleton] at hp; rw [hp]; exact hbeta_mem 0 (Nat.zero_le _)
    · have hcol_ge1 : 1 ≤ col k := by unfold col at *; split_ifs at * <;> omega
      have hb_ge1 : 1 ≤ β (col k) := by
        have hk1 : k + 1 < r := by
          by_contra hnot; simp [h, hnot] at h2'
        have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
        have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
        simp only [h, hk1, ↓reduceIte, hcol_eq] at h2'
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hbeta_mem (col k) hca
      · exact hbeta_prev_mem (col k) hcol_ge1 hca
      · exact hbeta_down_mem (col k) hca hb_ge1
    · have hcol_ge1 : 1 ≤ col k := by unfold col at *; split_ifs at * <;> omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hbeta_mem (col k) hca
      · exact hbeta_prev_mem (col k) hcol_ge1 hca
  have hbox_coords : ∀ k < r, ∀ p ∈ box k,
      (if astar % 2 = 0 ∧ k = 0 then p.1 = 0 else p.1 = col k ∨ p.1 = col k - 1) ∧
      (β (col k) - 1 ≤ p.2 ∧ p.2 ≤ β (col k)) ∧
      (k + 1 < r → β (col (k + 1)) < p.2) := by
    intro k hk p hp
    unfold box at hp
    split_ifs at hp with h0 h2 h2'
    · have hk1 : k + 1 < r := by by_contra hnot; simp [h, hnot] at h2
      have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
      have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
      simp only [h, hk1, ↓reduceIte, hcol_eq] at h2
      have hcol0 : col k = 0 := by simp [col, h0.1, h0.2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
      · simp [h0]
      · rw [hcol0]; omega
      · intro _; rw [h0.2] at *; simp only [hcol_eq, hcol0, zero_add] at *; omega
      · simp [h0]
      · rw [hcol0]; omega
      · intro _; rw [h0.2] at *; simp only [hcol_eq, hcol0, zero_add] at *; omega
    · simp only [Finset.mem_singleton] at hp; rw [hp]
      have hcol0 : col k = 0 := by simp [col, h0.1, h0.2]
      refine ⟨by simp [h0], by rw [hcol0]; omega, ?_⟩
      intro hk1
      have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
      have hstep := hbeta_step (col k) (by unfold col r at *; (split_ifs at *; omega))
      rw [hcol_eq, hcol0] at *; omega
    · have hk1 : k + 1 < r := by by_contra hnot; simp [h, hnot] at h2'
      have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
      have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
      simp only [h, hk1, ↓reduceIte, hcol_eq] at h2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
      · simp [h0]
      · omega
      · intro _; rw [hcol_eq]; omega
      · simp [h0]
      · omega
      · intro _; rw [hcol_eq]; omega
      · simp [h0]
      · omega
      · intro _; rw [hcol_eq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
      · simp [h0]
      · omega
      · intro hk1
        have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
        have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
        rw [hcol_eq]; omega
      · simp [h0]
      · omega
      · intro hk1
        have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
        have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
        rw [hcol_eq]; omega
  have hbox_disj : ∀ k₁ ∈ Finset.range r, ∀ k₂ ∈ Finset.range r, k₁ ≠ k₂ →
      Disjoint (box k₁) (box k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hc₁ := (hbox_coords k₁ (Finset.mem_range.mp hk₁) p hp₁).1
    have hc₂ := (hbox_coords k₂ (Finset.mem_range.mp hk₂) p hp₂).1
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ hne.symm hp₂ hp₁ hc₂ hc₁
        (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    split_ifs at hc₁ hc₂ with h01 h02 h02'
    · omega
    · unfold col at hc₂; split_ifs at hc₂ <;> omega
    · omega
    · unfold col at hc₁ hc₂; split_ifs at hc₁ hc₂ <;> omega
  have hbox_card : ∀ k < r, (box k).card =
      if astar % 2 = 0 ∧ k = 0 then h k else h k + 1 := by
    intro k hk
    have hb := h_bounds k hk
    unfold box
    split_ifs with h0 h2 h2'
    · have h2_eq : h k = 2 := h2
      have hk1 : k + 1 < r := by by_contra hnot; simp [h, hnot] at h2
      have hstep := hbeta_step 0 (by unfold col r at *; split_ifs at * <;> omega)
      simp only [zero_add] at hstep
      have hcol_eq : col (k + 1) = 2 := by unfold col; simp [h0.1, h0.2]
      have hcol0 : col k = 0 := by unfold col; simp [h0.1, h0.2]
      simp only [h, hk1, ↓reduceIte, hcol_eq, hcol0] at h2
      have hne : (0, β 0) ≠ (0, β 0 - 1) := by intro heq; simp only [Prod.mk.injEq] at heq; omega
      rw [Finset.card_pair hne, h2_eq]
    · simp only [Finset.card_singleton]; omega
    · have h2_eq : h k = 2 := h2'
      have hk1 : k + 1 < r := by by_contra hnot; simp [h, hnot] at h2'
      have hcol_eq : col (k + 1) = col k + 2 := by unfold col; split_ifs <;> omega
      have hstep := hbeta_step (col k) (by unfold col r at *; split_ifs at * <;> omega)
      simp only [h, hk1, ↓reduceIte, hcol_eq] at h2'
      have hcol_ge1 : 1 ≤ col k := by unfold col at *; split_ifs at * <;> omega
      have h12 : (col k, β (col k)) ∉ ({(col k - 1, β (col k)), (col k, β (col k) - 1)} :
          Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have h23 : (col k - 1, β (col k)) ≠ (col k, β (col k) - 1) := by
        simp only [ne_eq, Prod.mk.injEq]; omega
      rw [Finset.card_insert_of_notMem h12, Finset.card_pair h23, h2_eq]
    · have hcol_ge1 : 1 ≤ col k := by unfold col at *; split_ifs at * <;> omega
      have h12 : (col k, β (col k)) ≠ (col k - 1, β (col k)) := by
        simp only [ne_eq, Prod.mk.injEq]; omega
      rw [Finset.card_pair h12]; omega
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    exact hbox_sub k (Finset.mem_range.mp hk) hpk
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    have hkr := Finset.mem_range.mp hk
    have hmono : ∀ u v : ℕ, u ≤ v → v < r → β (col v) ≤ β (col u) := by
      intro u v huv hv
      induction v with
      | zero =>
        have : u = 0 := by omega
        rw [this]
      | succ v ihv =>
        rcases eq_or_lt_of_le huv with rfl | hlt'
        · rfl
        · have hle1 : β (col (v + 1)) ≤ β (col v) := by
            have hstep := hbeta_step (col v) (by unfold col r at *; split_ifs at * <;> omega)
            have hcol_eq : col (v + 1) = col v + 2 := by unfold col; split_ifs <;> omega
            rw [hcol_eq]; omega
          exact le_trans hle1 (ihv (by omega) (by omega))
    have hsame : ∀ q ∈ W, p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ box k := by
      intro q hq hpq1 hpq2
      rcases Finset.mem_biUnion.mp hq with ⟨k₁, hk₁, hqk₁⟩
      have hk₁r := Finset.mem_range.mp hk₁
      by_cases heq : k₁ = k
      · rwa [heq] at hqk₁
      · exfalso
        have hc_p := hbox_coords k hkr p hpk
        have hc_q := hbox_coords k₁ hk₁r q hqk₁
        rcases lt_or_gt_of_ne heq with hlt | hlt
        · have hp1 := hc_p.1; have hq1 := hc_q.1
          split_ifs at hp1 hq1 with h0p h0q h0q' <;>
            (try unfold col at hp1) <;> (try unfold col at hq1) <;>
            (try split_ifs at hp1) <;> (try split_ifs at hq1) <;> omega
        · have hp2 := hc_p.2.2 (by omega : k + 1 < r)
          have hq2 : q.2 ≤ β (col (k + 1)) :=
            le_trans hc_q.2.1.2 (hmono (k + 1) k₁ (by omega) hk₁r)
          omega
    have hbox_ff : GridForkFree (box k) := by
      unfold box
      split_ifs
      · exact gridForkFree_pair _ _
      · exact gridForkFree_singleton _
      · exact gridForkFree_triple _ _
      · exact gridForkFree_pair _ _
    have hcard := hbox_ff p hpk
    rw [Finset.card_le_one] at hcard ⊢
    intro q₁ hq₁ q₂ hq₂
    simp only [Finset.mem_filter] at hq₁ hq₂
    exact hcard q₁ (Finset.mem_filter.mpr ⟨hsame q₁ hq₁.1 hq₁.2.2.1 hq₁.2.2.2, hq₁.2⟩)
      q₂ (Finset.mem_filter.mpr ⟨hsame q₂ hq₂.1 hq₂.2.2.1 hq₂.2.2.2, hq₂.2⟩)
  · -- Cardinality of W equals R x
    rw [Finset.card_biUnion hbox_disj]
    have hcongr : ∑ k ∈ Finset.range r, (box k).card =
        ∑ k ∈ Finset.range r, (if astar % 2 = 0 ∧ k = 0 then h k else h k + 1) :=
      Finset.sum_congr rfl (fun k hk => hbox_card k (Finset.mem_range.mp hk))
    rw [hcongr, R_eq_formula hx]
    by_cases heven : astar % 2 = 0
    · have hcol0 : col 0 = 0 := by simp [col, heven]
      have hbeta0 : β 0 = bstar := by simp [β, bstar]
      have hsum_even : ∑ k ∈ Finset.range r, (if astar % 2 = 0 ∧ k = 0 then h k else h k + 1) =
          (∑ k ∈ Finset.range r, h k) + (r - 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ r)]
        simp only [Finset.range_one, Finset.sum_singleton, heven, true_and, ↓reduceIte]
        have hIco : ∑ k ∈ Finset.Ico 1 r, (if k = 0 then h k else h k + 1) =
            ∑ k ∈ Finset.Ico 1 r, (h k + 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
          simp [hk0]
        rw [hIco, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
        have hsplit : ∑ k ∈ Finset.range r, h k = h 0 + ∑ k ∈ Finset.Ico 1 r, h k := by
          rw [← Finset.sum_range_add_sum_Ico h (by omega : 1 ≤ r), Finset.range_one,
            Finset.sum_singleton]
        omega
      rw [hsum_even, hsum_h, hcol0, hbeta0]
      dsimp only [r, astar, bstar] at heven ⊢
      simp only [heven, Nat.zero_ne_one, false_and, ↓reduceIte, add_zero]
      omega
    · have hmod1 : astar % 2 = 1 := by omega
      have hcol0 : col 0 = 1 := by simp [col, heven]
      have hsum_odd : ∑ k ∈ Finset.range r, (if astar % 2 = 0 ∧ k = 0 then h k else h k + 1) =
          (∑ k ∈ Finset.range r, h k) + r := by
        have : ∑ k ∈ Finset.range r, (if astar % 2 = 0 ∧ k = 0 then h k else h k + 1) =
            ∑ k ∈ Finset.range r, (h k + 1) := by
          apply Finset.sum_congr rfl
          intro k _; simp [heven]
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [hsum_odd, hsum_h, hcol0]
      have hge2 : 2 ≤ x := by
        have : 1 ≤ astar := by omega
        simpa using h2a_le 1 this
      have hbeta1 : β 1 = if 2 * (3 : ℝ) ^ bstar ≤ x then bstar else bstar - 1 := by
        have hx2_pos : 0 < x / 2 := by linarith
        have hx2_ge1 : 1 ≤ x / 2 := by linarith
        split_ifs with h23
        · have hlt : x / 2 < (3 : ℝ) ^ (bstar + 1) := by
            have hfl := Nat.lt_floor_add_one (Real.logb 3 x)
            rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3) hx0] at hfl
            have : (3 : ℝ) ^ ((bstar : ℝ) + 1) = (3 : ℝ) ^ (bstar + 1) := by norm_cast
            linarith
          have hle : (3 : ℝ) ^ bstar ≤ x / 2 := by linarith
          dsimp only [β]; rw [pow_one]
          exact floor_logb_eq (by norm_num) hx2_ge1 hle hlt
        · have hbstar1 : 1 ≤ bstar := by
            by_contra hb0
            have hb0' : bstar = 0 := by omega
            rw [hb0', pow_zero, mul_one] at h23
            exact h23 hge2
          have hle : (3 : ℝ) ^ (bstar - 1) ≤ x / 2 := by
            have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hx)
            rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hx0] at hfl
            have : (3 : ℝ) ^ (bstar : ℝ) = 3 * (3 : ℝ) ^ (bstar - 1) := by
              rw [Real.rpow_natCast, ← pow_succ', Nat.sub_add_cancel hbstar1]
            linarith
          have hlt : x / 2 < (3 : ℝ) ^ bstar := by linarith
          dsimp only [β]; rw [pow_one]
          have hlt' : x / 2 < (3 : ℝ) ^ (bstar - 1 + 1) := by
            rwa [Nat.sub_add_cancel hbstar1]
          exact floor_logb_eq (by norm_num) hx2_ge1 hle hlt'
      have hbstar_pos : ¬ (2 * (3 : ℝ) ^ bstar ≤ x) → 1 ≤ bstar := by
        intro hnot
        by_contra hb0
        have hb0' : bstar = 0 := by omega
        rw [hb0', pow_zero, mul_one] at hnot
        exact hnot hge2
      rw [hbeta1]
      dsimp only [r, astar, bstar] at hmod1 ⊢
      simp only [hmod1, true_and]
      split_ifs with h23'
      · omega
      · have := hbstar_pos h23'; omega

/-- **Theorem 2.2**: For every real `x ≥ 1`, the largest fork-free subset of `S(x)` has
`R(x)` elements. -/
theorem theorem_2_2 {x : ℝ} (hx : 1 ≤ x) :
    (∀ A ⊆ S x, ForkFree A → A.ncard ≤ R x) ∧
    (∃ A ⊆ S x, ForkFree A ∧ A.ncard = R x) := by
  constructor
  · intro A hAsub hAff
    classical
    let W := (gridSet x).filter (fun p => gridVal p ∈ A)
    have hWsub : W ⊆ gridSet x := Finset.filter_subset _ _
    have hA_eq : A = gridVal '' (W : Set (ℕ × ℕ)) := by
      ext n
      simp only [Set.mem_image, Finset.mem_coe, W, Finset.mem_filter, mem_gridSet_iff]
      constructor
      · intro hn
        obtain ⟨a, b, rfl, hle⟩ := hAsub hn
        refine ⟨(a, b), ⟨?_, hn⟩, rfl⟩
        exact_mod_cast hle
      · rintro ⟨p, ⟨_, hpA⟩, rfl⟩; exact hpA
    have hWff : GridForkFree W := by
      rw [← forkFree_image_gridVal_iff, ← hA_eq]
      exact hAff
    have hcard : A.ncard = W.card := by
      rw [hA_eq, Set.ncard_image_of_injective _ gridVal_injective, Set.ncard_coe_finset]
    rw [hcard]
    exact card_le_R_of_gridForkFree hx hWsub hWff
  · obtain ⟨W, hWsub, hWff, hWcard⟩ := exists_gridForkFree_eq_R hx
    refine ⟨gridVal '' (W : Set (ℕ × ℕ)), ?_, ?_, ?_⟩
    · intro n hn
      rcases hn with ⟨⟨a, b⟩, hab, rfl⟩
      have hmem := hWsub hab
      rw [mem_gridSet_iff] at hmem
      exact ⟨a, b, rfl, by exact_mod_cast hmem⟩
    · rwa [forkFree_image_gridVal_iff]
    · rw [Set.ncard_image_of_injective _ gridVal_injective, Set.ncard_coe_finset, hWcard]

/-! ### Section 3: Forced elements and the upper bound `f(n) ≤ U(n)` -/

lemma lemma_3_1_grid_t {t : ℝ} {b j : ℕ}
    (hb : 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b)
    (hj : (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j)
    {W : Finset (ℕ × ℕ)} (hsub : W ⊆ gridSet t) (hff : GridForkFree W)
    (hcard : W.card = R t) :
    (1, b) ∈ W ∧ (2, b) ∈ W := by
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj1 : j ≤ 1 := by omega
    have hpow : (4 : ℝ) ^ j ≤ 4 := by
      calc (4 : ℝ) ^ j ≤ (4 : ℝ) ^ 1 := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hj1
        _ = 4 := by norm_num
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    linarith
  have ht0 : 0 < t := by linarith
  have ha_star : ⌊Real.logb 2 t⌋₊ = 2 * j := by
    refine floor_logb_eq (by norm_num) ht1 ?_ ?_
    · calc (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
        _ ≤ t := hj.1
    · calc t < 5 / 4 * (4 : ℝ) ^ j := hj.2
        _ < 2 * (4 : ℝ) ^ j := by
          have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
          linarith
        _ = (2 : ℝ) ^ (2 * j + 1) := by rw [pow_succ', pow_mul]; norm_num
  have hb_star : ⌊Real.logb 3 t⌋₊ = b + 2 := by
    refine floor_logb_eq (by norm_num) ht1 ?_ ?_
    · calc (3 : ℝ) ^ (b + 2) = 9 * (3 : ℝ) ^ b := by rw [pow_add]; ring
        _ ≤ t := by linarith
    · calc t < 12 * (3 : ℝ) ^ b := hb.2
        _ < 27 * (3 : ℝ) ^ b := by
          have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
          linarith
        _ = (3 : ℝ) ^ (b + 2 + 1) := by rw [pow_add]; ring
  have hnot23 : ¬ (2 * (3 : ℝ) ^ (b + 2) ≤ t) := by
    rw [pow_add]
    have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    linarith
  have hRt : R t = j + b + 3 := by
    rw [R_eq_formula ht1, ha_star, hb_star]
    simp only [Nat.mul_mod_right, Nat.zero_ne_one, false_and, ↓reduceIte, add_zero]
    omega
  rw [hRt] at hcard
  have hne : W.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨L, hL, hLsub, hLpair, hdisj, hcov, _, hbox⟩ := lemma_2_1 hne hff
  have hcard_sum : W.card = ∑ i : Fin L.length, (W ∩ rect L i).card := by
    have hW_eq : W = Finset.univ.biUnion (fun i : Fin L.length => W ∩ rect L i) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      constructor
      · intro hp; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hp); exact ⟨i, hp, hi⟩
      · rintro ⟨i, hp, _⟩; exact hp
    conv_lhs => rw [hW_eq]
    rw [Finset.card_biUnion]
    intro i _ j' _ hij
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj i j' hij)
  have hb0_le : (L[0]'hL).2 ≤ b + 2 := by
    have hp := hsub (hLsub (L[0]'hL) (List.getElem_mem hL))
    rw [mem_gridSet_iff] at hp
    have h3 : (3 : ℝ) ^ (L[0]'hL).2 ≤ t := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (L[0]'hL).1 := one_le_pow₀ (by norm_num)
      nlinarith
    rw [← hb_star, Nat.le_floor_iff (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) ht1),
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) ht0]
    simpa [Real.rpow_natCast] using h3
  have har_le : (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ 2 * j := by
    have hp := hsub (hLsub (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one))
      (List.getElem_mem (Nat.sub_lt hL zero_lt_one)))
    rw [mem_gridSet_iff] at hp
    have h2 : (2 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ t := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).2 :=
        one_le_pow₀ (by norm_num)
      nlinarith
    rw [← ha_star, Nat.le_floor_iff (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ht1),
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) ht0]
    simpa [Real.rpow_natCast] using h2
  have h2sum_le : 2 * W.card ≤
      2 * ((L[0]'hL).2 + 1) + ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
    calc 2 * W.card
        = ∑ i : Fin L.length, 2 * (W ∩ rect L i).card := by rw [hcard_sum, Finset.mul_sum]
      _ ≤ ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) :=
          Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (hbox i))
      _ ≤ ∑ i : Fin L.length, (2 * rectH L i + rectW L i) :=
          Finset.sum_le_sum (fun i _ =>
            g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))
      _ = 2 * ((L[0]'hL).2 + 1) +
          ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair,
            sum_rectW L hL hLpair]
  have hb0_eq : (L[0]'hL).2 = b + 2 := by omega
  have ha0_eq : (L[0]'hL).1 = 0 := by
    by_contra hne0
    have ha0_ge1 : 1 ≤ (L[0]'hL).1 := Nat.pos_of_ne_zero hne0
    have hp := hsub (hLsub (L[0]'hL) (List.getElem_mem hL))
    rw [mem_gridSet_iff, hb0_eq] at hp
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (L[0]'hL).1 := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) ha0_ge1
    have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (b + 2) := by positivity
    have h23 : 2 * (3 : ℝ) ^ (b + 2) ≤ t := by nlinarith
    exact hnot23 h23
  have hw0_eq : rectW L ⟨0, hL⟩ = 1 := by
    unfold rectW rectLoA
    simp only [lt_self_iff_false, ↓reduceDIte, tsub_zero, Fin.getElem_fin, ha0_eq]
  have hsum_tight : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) + 1 ≤
      ∑ i : Fin L.length, (2 * rectH L i + rectW L i) := by
    have h0 := g_one_le (rectH L ⟨0, hL⟩) (rectH_pos L hLpair ⟨0, hL⟩)
    rw [← hw0_eq] at h0
    have hsplit1 : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) =
        2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hsplit2 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
        (2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) ≤
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) :=
      Finset.sum_le_sum (fun i _ =>
        g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))
    omega
  have har_eq : (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 = 2 * j := by
    have heq3 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
        2 * ((L[0]'hL).2 + 1) +
        ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair, sum_rectW L hL hLpair]
    have hle1 : ∑ i : Fin L.length, 2 * (W ∩ rect L i).card ≤
        ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (hbox i))
    rw [← Finset.mul_sum, ← hcard_sum] at hle1
    omega
  have hLlen2 : 1 < L.length := by
    by_contra hle1
    have hlen1 : L.length = 1 := by omega
    have h0eq : (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 = (L[0]'hL).1 := by
      congr 2; omega
    omega
  have htight_all : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) + 1 =
      ∑ i : Fin L.length, (2 * rectH L i + rectW L i) := by
    have heq3 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
        2 * ((L[0]'hL).2 + 1) +
        ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair, sum_rectW L hL hLpair]
    have hle1 : ∑ i : Fin L.length, 2 * (W ∩ rect L i).card ≤
        ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (hbox i))
    rw [← Finset.mul_sum, ← hcard_sum] at hle1
    omega
  have hi0_eq : 2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) + 1 =
      2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩ := by
    have h0 := g_one_le (rectH L ⟨0, hL⟩) (rectH_pos L hLpair ⟨0, hL⟩)
    rw [← hw0_eq] at h0
    have hsplit1 : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) =
        2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hsplit2 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
        (2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) ≤
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) :=
      Finset.sum_le_sum (fun i _ =>
        g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))
    omega
  have hi1_eq : 2 * g (rectW L ⟨1, hLlen2⟩) (rectH L ⟨1, hLlen2⟩) =
      2 * rectH L ⟨1, hLlen2⟩ + rectW L ⟨1, hLlen2⟩ := by
    have hsplit1 : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) =
        2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hsplit2 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
        (2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest_eq : ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, 2 * g (rectW L i) (rectH L i) =
        ∑ i ∈ Finset.univ.erase ⟨0, hL⟩, (2 * rectH L i + rectW L i) := by omega
    have hne10 : (⟨1, hLlen2⟩ : Fin L.length) ∈ Finset.univ.erase ⟨0, hL⟩ := by
      simp [Fin.ext_iff]
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ =>
      g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))).mp hrest_eq _ hne10
  have h1_box : (W ∩ rect L ⟨1, hLlen2⟩).card = g (rectW L ⟨1, hLlen2⟩) (rectH L ⟨1, hLlen2⟩) := by
    have hle1 : ∀ i : Fin L.length, 2 * (W ∩ rect L i).card ≤ 2 * g (rectW L i) (rectH L i) :=
      fun i => Nat.mul_le_mul_left 2 (hbox i)
    have hsum_eq : ∑ i : Fin L.length, 2 * (W ∩ rect L i).card =
        ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) := by
      rw [← Finset.mul_sum, ← hcard_sum]
      have heq3 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
          2 * ((L[0]'hL).2 + 1) +
          ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair, sum_rectW L hL hLpair]
      omega
    have h2 := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle1 i)).mp hsum_eq ⟨1, hLlen2⟩
      (Finset.mem_univ _)
    omega
  have hh0 : rectH L ⟨0, hL⟩ = 1 ∨ rectH L ⟨0, hL⟩ = 2 := by
    rw [hw0_eq] at hi0_eq
    exact (g_one_eq_iff (rectH L ⟨0, hL⟩) (rectH_pos L hLpair ⟨0, hL⟩)).mp hi0_eq
  have hw1_hh1 : rectW L ⟨1, hLlen2⟩ = 2 ∧
      (rectH L ⟨1, hLlen2⟩ = 1 ∨ rectH L ⟨1, hLlen2⟩ = 2) :=
    (g_eq_linear_iff _ _ (rectW_pos L hLpair ⟨1, hLlen2⟩)
      (rectH_pos L hLpair ⟨1, hLlen2⟩)).mp hi1_eq
  have ha1_eq : (L[1]'hLlen2).1 = 2 := by
    have hw1 := hw1_hh1.1
    unfold rectW rectLoA at hw1
    simp only [Nat.one_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.getElem_fin, ha0_eq,
      zero_add] at hw1
    omega
  have hb1_eq : (L[1]'hLlen2).2 = b := by
    have hh0' : (L[0]'hL).2 + 1 - ((L[1]'hLlen2).2 + 1) = 1 ∨
        (L[0]'hL).2 + 1 - ((L[1]'hLlen2).2 + 1) = 2 := by
      simpa [rectH, rectLoB, hLlen2] using hh0
    have hpair := List.pairwise_iff_getElem.mp hLpair
    have hlt2 := (hpair 0 1 hL hLlen2 (by omega)).2
    have hb1_ge : b ≤ (L[1]'hLlen2).2 := by omega
    have hp1 := hsub (hLsub (L[1]'hLlen2) (List.getElem_mem hLlen2))
    rw [mem_gridSet_iff, ha1_eq] at hp1
    by_contra hne_b
    have hb1_ge1 : b + 1 ≤ (L[1]'hLlen2).2 := by omega
    have hpow : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ (L[1]'hLlen2).2 := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) hb1_ge1
    have h12 : 12 * (3 : ℝ) ^ b ≤ t := by
      calc 12 * (3 : ℝ) ^ b = (2 : ℝ) ^ 2 * (3 : ℝ) ^ (b + 1) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ 2 * (3 : ℝ) ^ (L[1]'hLlen2).2 := by linarith
        _ ≤ t := hp1
    linarith [hb.2]
  have h2b_mem : (2, b) ∈ W := by
    rw [← ha1_eq, ← hb1_eq]
    exact hLsub (L[1]'hLlen2) (List.getElem_mem hLlen2)
  refine ⟨?_, h2b_mem⟩
  -- Show `(1, b) ∈ W`
  have h1b_mem : (1, b) ∈ W := by
    have hR1 : ∀ p ∈ W ∩ rect L ⟨1, hLlen2⟩, (p.1 = 1 ∨ p.1 = 2) ∧
        (rectLoB L ⟨1, hLlen2⟩ ≤ p.2 ∧ p.2 ≤ b) := by
      intro p hp
      have hpR := (Finset.mem_inter.mp hp).2
      simp only [rect, Finset.mem_product, Finset.mem_Icc, rectLoA, Nat.one_pos, ↓reduceDIte,
        Fin.getElem_fin, ha0_eq, zero_add, ha1_eq, hb1_eq] at hpR
      omega
    rcases hw1_hh1.2 with hh1 | hh1
    · have hloB : rectLoB L ⟨1, hLlen2⟩ = b := by
        unfold rectH at hh1
        have := rectH_pos L hLpair ⟨1, hLlen2⟩
        simp only [Fin.getElem_fin, hb1_eq] at hh1 ⊢
        omega
      have hsub_pair : W ∩ rect L ⟨1, hLlen2⟩ ⊆ {(1, b), (2, b)} := by
        intro p hp
        have hc := hR1 p hp
        rw [hloB] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
      have hcard_ge2 : (W ∩ rect L ⟨1, hLlen2⟩).card = 2 := by
        rw [h1_box, hw1_hh1.1, hh1]; decide
      have hcard_le2 : ({(1, b), (2, b)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
      have heq_set : W ∩ rect L ⟨1, hLlen2⟩ = {(1, b), (2, b)} :=
        Finset.eq_of_subset_of_card_le hsub_pair (by omega)
      have : (1, b) ∈ W ∩ rect L ⟨1, hLlen2⟩ := by rw [heq_set]; simp
      exact (Finset.mem_inter.mp this).1
    · have hloB : rectLoB L ⟨1, hLlen2⟩ = b - 1 ∧ 1 ≤ b := by
        unfold rectH at hh1
        have := rectH_pos L hLpair ⟨1, hLlen2⟩
        simp only [Fin.getElem_fin, hb1_eq] at hh1 ⊢
        omega
      have hcard_eq3 : (W ∩ rect L ⟨1, hLlen2⟩).card = 3 := by
        rw [h1_box, hw1_hh1.1, hh1]; decide
      by_contra hnot1b
      have hsub3 : W ∩ rect L ⟨1, hLlen2⟩ ⊆ {(1, b - 1), (2, b - 1), (2, b)} := by
        intro p hp
        have hc := hR1 p hp
        rw [hloB.1] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        rcases hc.1 with h1 | h2
        · left; refine ⟨h1, ?_⟩
          have : p.2 ≠ b := fun hpb => hnot1b (by
            have hpW := (Finset.mem_inter.mp hp).1
            rwa [show p = (1, b) from Prod.ext h1 hpb] at hpW)
          omega
        · right; omega
      have hcard_eq : W ∩ rect L ⟨1, hLlen2⟩ = {(1, b - 1), (2, b - 1), (2, b)} := by
        refine Finset.eq_of_subset_of_card_le hsub3 ?_
        have : ({(1, b - 1), (2, b - 1), (2, b)} : Finset (ℕ × ℕ)).card ≤ 3 :=
          Finset.card_le_three
        omega
      have h1b1_mem : (1, b - 1) ∈ W := by
        have : (1, b - 1) ∈ W ∩ rect L ⟨1, hLlen2⟩ := by rw [hcard_eq]; simp
        exact (Finset.mem_inter.mp this).1
      have h2b1_mem : (2, b - 1) ∈ W := by
        have : (2, b - 1) ∈ W ∩ rect L ⟨1, hLlen2⟩ := by rw [hcard_eq]; simp
        exact (Finset.mem_inter.mp this).1
      have hcard_ff := hff (1, b - 1) h1b1_mem
      rw [Finset.card_le_one] at hcard_ff
      have heq := hcard_ff (2, b - 1)
        (Finset.mem_filter.mpr ⟨h2b1_mem, by simp [Prod.ext_iff], by omega, by omega⟩)
        (2, b)
        (Finset.mem_filter.mpr ⟨h2b_mem, by simp [Prod.ext_iff], by omega, by omega⟩)
      simp only [Prod.mk.injEq] at heq
      omega
  exact h1b_mem

lemma lemma_3_1_grid_u {t : ℝ} {b j : ℕ}
    (hb : 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b)
    (hj : (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j)
    {W' : Finset (ℕ × ℕ)} (hsub : W' ⊆ gridSet (t / 5)) (hff : GridForkFree W')
    (hcard : W'.card = R (t / 5)) :
    (1, b) ∈ W' := by
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj1 : j ≤ 1 := by omega
    have hpow : (4 : ℝ) ^ j ≤ 4 := by
      calc (4 : ℝ) ^ j ≤ (4 : ℝ) ^ 1 := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hj1
        _ = 4 := by norm_num
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    linarith
  let u := t / 5
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    dsimp only [u]; linarith
  have hu0 : 0 < u := by linarith
  have ha_star : ⌊Real.logb 2 u⌋₊ = 2 * j - 3 := by
    refine floor_logb_eq (by norm_num) hu1 ?_ ?_
    · have hj_pos : 3 ≤ 2 * j := by omega
      calc (2 : ℝ) ^ (2 * j - 3) = (4 : ℝ) ^ j / 8 := by
            have : (2 : ℝ) ^ (2 * j - 3) * 8 = (4 : ℝ) ^ j := by
              calc (2 : ℝ) ^ (2 * j - 3) * 8 = (2 : ℝ) ^ (2 * j - 3) * (2 : ℝ) ^ 3 := by norm_num
                _ = (2 : ℝ) ^ (2 * j - 3 + 3) := by rw [← pow_add]
                _ = (2 : ℝ) ^ (2 * j) := by rw [Nat.sub_add_cancel hj_pos]
                _ = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
            linarith
        _ ≤ t / 5 := by
          have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
          linarith [hj.1]
        _ = u := rfl
    · have hj_pos : 3 ≤ 2 * j := by omega
      calc u = t / 5 := rfl
        _ < (5 / 4 * (4 : ℝ) ^ j) / 5 := by linarith [hj.2]
        _ = (4 : ℝ) ^ j / 4 := by ring
        _ = (2 : ℝ) ^ (2 * j - 3 + 1) := by
            have : (2 : ℝ) ^ (2 * j - 3 + 1) * 4 = (4 : ℝ) ^ j := by
              calc (2 : ℝ) ^ (2 * j - 3 + 1) * 4
                  = (2 : ℝ) ^ (2 * j - 3 + 1) * (2 : ℝ) ^ 2 := by norm_num
                _ = (2 : ℝ) ^ (2 * j - 3 + 1 + 2) := by rw [← pow_add]
                _ = (2 : ℝ) ^ (2 * j) := by congr 1; omega
                _ = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
            linarith
  have hb_star : ⌊Real.logb 3 u⌋₊ = b := by
    refine floor_logb_eq (by norm_num) hu1 ?_ ?_
    · dsimp only [u]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith [hb.1]
    · dsimp only [u]
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith [hb.2]
  have h23 : 2 * (3 : ℝ) ^ b ≤ u := by dsimp only [u]; linarith [hb.1]
  have hRu : R u = j + b := by
    rw [R_eq_formula hu1, ha_star, hb_star]
    have hmod : (2 * j - 3) % 2 = 1 := by omega
    simp only [hmod, h23, and_self, ↓reduceIte]
    omega
  rw [hRu] at hcard
  have hne : W'.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨L, hL, hLsub, hLpair, hdisj, hcov, _, hbox⟩ := lemma_2_1 hne hff
  have hcard_sum : W'.card = ∑ i : Fin L.length, (W' ∩ rect L i).card := by
    have hW_eq : W' = Finset.univ.biUnion (fun i : Fin L.length => W' ∩ rect L i) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      constructor
      · intro hp; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hp); exact ⟨i, hp, hi⟩
      · rintro ⟨i, hp, _⟩; exact hp
    conv_lhs => rw [hW_eq]
    rw [Finset.card_biUnion]
    intro i _ j' _ hij
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj i j' hij)
  have hb0_le : (L[0]'hL).2 ≤ b := by
    have hp := hsub (hLsub (L[0]'hL) (List.getElem_mem hL))
    rw [mem_gridSet_iff] at hp
    have h3 : (3 : ℝ) ^ (L[0]'hL).2 ≤ u := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (L[0]'hL).1 := one_le_pow₀ (by norm_num)
      dsimp only [u]
      nlinarith
    rw [← hb_star, Nat.le_floor_iff (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hu1),
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hu0]
    simpa [Real.rpow_natCast] using h3
  have har_le : (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ 2 * j - 3 := by
    have hp := hsub (hLsub (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one))
      (List.getElem_mem (Nat.sub_lt hL zero_lt_one)))
    rw [mem_gridSet_iff] at hp
    have h2 : (2 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 ≤ u := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).2 :=
        one_le_pow₀ (by norm_num)
      dsimp only [u]
      nlinarith
    rw [← ha_star, Nat.le_floor_iff (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hu1),
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hu0]
    simpa [Real.rpow_natCast] using h2
  have heq3 : ∑ i : Fin L.length, (2 * rectH L i + rectW L i) =
      2 * ((L[0]'hL).2 + 1) +
      ((L[L.length - 1]'(Nat.sub_lt hL zero_lt_one)).1 + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rectH L hL hLpair, sum_rectW L hL hLpair]
  have hle1 : ∑ i : Fin L.length, 2 * (W' ∩ rect L i).card ≤
      ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) :=
    Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (hbox i))
  have hle2 : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) ≤
      ∑ i : Fin L.length, (2 * rectH L i + rectW L i) :=
    Finset.sum_le_sum (fun i _ =>
      g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))
  have h2eq : 2 * W'.card = 2 * (b + 1) + (2 * j - 3 + 1) := by omega
  rw [hcard_sum, Finset.mul_sum] at h2eq
  have hb0_eq : (L[0]'hL).2 = b := by omega
  have hsum_eq : ∑ i : Fin L.length, 2 * g (rectW L i) (rectH L i) =
      ∑ i : Fin L.length, (2 * rectH L i + rectW L i) := by omega
  have hi0 : 2 * g (rectW L ⟨0, hL⟩) (rectH L ⟨0, hL⟩) =
      2 * rectH L ⟨0, hL⟩ + rectW L ⟨0, hL⟩ :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ =>
      g_le_linear _ _ (rectW_pos L hLpair i) (rectH_pos L hLpair i))).mp hsum_eq
      ⟨0, hL⟩ (Finset.mem_univ _)
  have hw0 : rectW L ⟨0, hL⟩ = 2 :=
    ((g_eq_linear_iff _ _ (rectW_pos L hLpair ⟨0, hL⟩)
      (rectH_pos L hLpair ⟨0, hL⟩)).mp hi0).1
  have ha0_eq : (L[0]'hL).1 = 1 := by
    unfold rectW rectLoA at hw0
    simp only [lt_self_iff_false, ↓reduceDIte, tsub_zero, Fin.getElem_fin] at hw0
    omega
  rw [← ha0_eq, ← hb0_eq]
  exact hLsub (L[0]'hL) (List.getElem_mem hL)

/-- **Lemma 3.1 (Forced elements)**: For `t ∈ B`, any fork-free subset of `S(t) ∪ 5 * S(t/5)`
has at most `R(t) + R(t/5) - 1` elements. -/
theorem lemma_3_1 {t : ℝ} (ht : t ∈ B) {A : Set ℕ}
    (hsub : A ⊆ S t ∪ (fun x => 5 * x) '' S (t / 5)) (hff : ForkFree A) :
    A.ncard ≤ R t + R (t / 5) - 1 := by
  classical
  rcases ht with ⟨ht3, ht4⟩
  rcases Set.mem_iUnion.mp ht3 with ⟨b, hb⟩
  rcases Set.mem_iUnion.mp ht4 with ⟨j, hj⟩
  let A1 := A ∩ S t
  let A2 := A ∩ ((fun x => 5 * x) '' S (t / 5))
  have hA_eq : A = A1 ∪ A2 := by
    ext x; simp only [A1, A2, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hx; rcases hsub hx with h1 | h2
      · left; exact ⟨hx, h1⟩
      · right; exact ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint A1 A2 := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1.2 with ⟨a1, b1, rfl, _⟩
    rcases hx2.2 with ⟨y, _, hy⟩
    have h5 : 5 ∣ 2 ^ a1 * 3 ^ b1 := ⟨y, hy.symm⟩
    have hc : Nat.Coprime 5 (2 ^ a1 * 3 ^ b1) :=
      ((by decide : Nat.Coprime 5 2).pow_right a1).mul_right
        ((by decide : Nat.Coprime 5 3).pow_right b1)
    have : 5 ∣ 1 := by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl h5
    omega
  have hA1_fin : A1.Finite := by
    refine (Finset.image gridVal (gridSet t)).finite_toSet.subset ?_
    intro x hx
    rcases hx.2 with ⟨a1, b1, rfl, hle⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a1, b1),
        mem_gridSet_iff.mpr (by exact_mod_cast hle), rfl⟩)
  have hA2_fin : A2.Finite := by
    refine (Finset.image (fun p => 5 * gridVal p) (gridSet (t / 5))).finite_toSet.subset ?_
    intro x hx
    rcases hx.2 with ⟨y, ⟨a2, b2, rfl, hle⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a2, b2),
        mem_gridSet_iff.mpr (by exact_mod_cast hle), rfl⟩)
  have hncard : A.ncard = A1.ncard + A2.ncard := by
    rw [hA_eq, Set.ncard_union_eq hdisj hA1_fin hA2_fin]
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    linarith [hb.1]
  have hu1 : 1 ≤ t / 5 := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    linarith [hb.1]
  let W1 := (gridSet t).filter (fun p => gridVal p ∈ A1)
  have hW1_eq : A1 = gridVal '' (W1 : Set (ℕ × ℕ)) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, W1, Finset.mem_filter, mem_gridSet_iff]
    constructor
    · intro hx
      rcases hx.2 with ⟨a1, b1, rfl, hle⟩
      exact ⟨(a1, b1), ⟨by exact_mod_cast hle, hx⟩, rfl⟩
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
  have hW1_ff : GridForkFree W1 := by
    rw [← forkFree_image_gridVal_iff, ← hW1_eq]
    exact fun a ha b1 hb1 b2 hb2 => hff a ha.1 ⟨⟨hb1.1.1.1, hb1.1.2⟩, hb1.2⟩ ⟨⟨hb2.1.1.1,
        hb2.1.2⟩, hb2.2⟩
  have hW1_card : A1.ncard = W1.card := by
    rw [hW1_eq, Set.ncard_image_of_injective _ gridVal_injective, Set.ncard_coe_finset]
  have hW1_le : W1.card ≤ R t := card_le_R_of_gridForkFree ht1 (Finset.filter_subset _ _) hW1_ff
  let A2' := {y : ℕ | 5 * y ∈ A2}
  have hA2_eq : A2 = (fun y => 5 * y) '' A2' := by
    ext x
    simp only [A2', Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases hx.2 with ⟨y, _, rfl⟩
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hA2'_sub : A2' ⊆ S (t / 5) := by
    intro y hy
    rcases hy.2 with ⟨z, hz, hzy⟩
    have : y = z := Nat.mul_left_cancel (by decide : 0 < 5) hzy.symm
    rwa [this]
  have hA2'_ff : ForkFree A2' := by
    intro a ha b1 hb1 b2 hb2
    have hsub_ff := hff (5 * a) ha.1
    have h1 : 5 * b1 ∈ {x | x ∈ A \ {5 * a} ∧ 5 * a ∣ x} :=
      ⟨⟨hb1.1.1.1, fun h => hb1.1.2 (Nat.mul_left_cancel (by decide : 0 < 5) h)⟩,
        Nat.mul_dvd_mul_left 5 hb1.2⟩
    have h2 : 5 * b2 ∈ {x | x ∈ A \ {5 * a} ∧ 5 * a ∣ x} :=
      ⟨⟨hb2.1.1.1, fun h => hb2.1.2 (Nat.mul_left_cancel (by decide : 0 < 5) h)⟩,
        Nat.mul_dvd_mul_left 5 hb2.2⟩
    have := hsub_ff h1 h2
    omega
  let W2 := (gridSet (t / 5)).filter (fun p => gridVal p ∈ A2')
  have hW2_eq : A2' = gridVal '' (W2 : Set (ℕ × ℕ)) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, W2, Finset.mem_filter, mem_gridSet_iff]
    constructor
    · intro hx
      rcases hA2'_sub hx with ⟨a2, b2, rfl, hle⟩
      exact ⟨(a2, b2), ⟨by exact_mod_cast hle, hx⟩, rfl⟩
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
  have hW2_ff : GridForkFree W2 := by
    rw [← forkFree_image_gridVal_iff, ← hW2_eq]; exact hA2'_ff
  have hW2_card : A2.ncard = W2.card := by
    rw [hA2_eq, Set.ncard_image_of_injective _ (fun x y h => by omega),
      hW2_eq, Set.ncard_image_of_injective _ gridVal_injective, Set.ncard_coe_finset]
  have hW2_le : W2.card ≤ R (t / 5) :=
      card_le_R_of_gridForkFree hu1 (Finset.filter_subset _ _) hW2_ff
  rw [hncard, hW1_card, hW2_card]
  by_contra hgt
  have hW1_eq_R : W1.card = R t := by omega
  have hW2_eq_R : W2.card = R (t / 5) := by omega
  obtain ⟨h1b_1, h2b_1⟩ := lemma_3_1_grid_t hb hj (Finset.filter_subset _ _) hW1_ff hW1_eq_R
  have h1b_2 := lemma_3_1_grid_u hb hj (Finset.filter_subset _ _) hW2_ff hW2_eq_R
  have hm1 : 2 * 3 ^ b ∈ A := ((Finset.mem_filter.mp h1b_1).2).1
  have hm2 : 4 * 3 ^ b ∈ A := by
    have h := ((Finset.mem_filter.mp h2b_1).2).1
    simpa [gridVal] using h
  have hm3 : 5 * (2 * 3 ^ b) ∈ A := (((Finset.mem_filter.mp h1b_2).2).1)
  have hsub_ff := hff (2 * 3 ^ b) hm1
  have hdvd1 : 2 * 3 ^ b ∣ 4 * 3 ^ b := ⟨2, by ring⟩
  have hdvd2 : 2 * 3 ^ b ∣ 5 * (2 * 3 ^ b) := ⟨5, by ring⟩
  have hne1 : 4 * 3 ^ b ≠ 2 * 3 ^ b := by
    have : 0 < 3 ^ b := by positivity
    omega
  have hne2 : 5 * (2 * 3 ^ b) ≠ 2 * 3 ^ b := by
    have : 0 < 3 ^ b := by positivity
    omega
  have heq := hsub_ff ⟨⟨hm2, hne1⟩, hdvd1⟩ ⟨⟨hm3, hne2⟩, hdvd2⟩
  have hpos : 0 < 3 ^ b := by positivity
  omega

/-- **Lemma 3.2**: `B ∩ 5B = ∅`. -/
theorem lemma_3_2 : Disjoint B ((fun x : ℝ => 5 * x) '' B) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨y, hy, rfl⟩
  have hx4 : (5 * y) ∈ B4 := hx.2
  have hy4 : y ∈ B4 := hy.2
  rcases Set.mem_iUnion.mp hx4 with ⟨j, hj⟩
  rcases Set.mem_iUnion.mp hy4 with ⟨k, hk⟩
  rcases hj with ⟨hj1, hj2⟩
  rcases hk with ⟨hk1, hk2⟩
  by_cases hjk : j ≤ k + 1
  · have hpow : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (k + 1) := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) hjk
    have hle : 5 / 4 * (4 : ℝ) ^ j ≤ 5 * (4 : ℝ) ^ k := by
      calc 5 / 4 * (4 : ℝ) ^ j ≤ 5 / 4 * (4 : ℝ) ^ (k + 1) := by linarith
        _ = 5 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    linarith
  · have hjk' : k + 2 ≤ j := by omega
    have hpow : (4 : ℝ) ^ (k + 2) ≤ (4 : ℝ) ^ j := by
      norm_cast; exact Nat.pow_le_pow_right (by norm_num) hjk'
    have hlt : 5 * (5 / 4 * (4 : ℝ) ^ k) < (4 : ℝ) ^ j := by
      have : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      calc 5 * (5 / 4 * (4 : ℝ) ^ k) = 25 / 4 * (4 : ℝ) ^ k := by ring
        _ < 16 * (4 : ℝ) ^ k := by linarith
        _ = (4 : ℝ) ^ (k + 2) := by rw [pow_add]; ring
        _ ≤ (4 : ℝ) ^ j := hpow
    linarith

lemma exists_factor_coprime6 (x : ℕ) (hx : 0 < x) :
    ∃ m a b : ℕ, Nat.Coprime m 6 ∧ x = m * (2 ^ a * 3 ^ b) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h2 : 2 ∣ x
    · rcases h2 with ⟨y, rfl⟩
      have hy : 0 < y := by omega
      obtain ⟨m, a, b, hcop, heq⟩ := ih y (by omega) hy
      refine ⟨m, a + 1, b, hcop, ?_⟩
      calc 2 * y = 2 * (m * (2 ^ a * 3 ^ b)) := by rw [heq]
        _ = m * (2 ^ (a + 1) * 3 ^ b) := by rw [pow_succ]; ring
    · by_cases h3 : 3 ∣ x
      · rcases h3 with ⟨y, rfl⟩
        have hy : 0 < y := by omega
        obtain ⟨m, a, b, hcop, heq⟩ := ih y (by omega) hy
        refine ⟨m, a, b + 1, hcop, ?_⟩
        calc 3 * y = 3 * (m * (2 ^ a * 3 ^ b)) := by rw [heq]
          _ = m * (2 ^ a * 3 ^ (b + 1)) := by rw [pow_succ]; ring
      · refine ⟨x, 0, 0, ?_, by simp⟩
        rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.coprime_mul_iff_right]
        exact ⟨((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2).symm,
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm⟩

lemma factor_coprime6_unique {m₁ a₁ b₁ m₂ a₂ b₂ : ℕ}
    (hc1 : Nat.Coprime m₁ 6) (hc2 : Nat.Coprime m₂ 6)
    (heq : m₁ * (2 ^ a₁ * 3 ^ b₁) = m₂ * (2 ^ a₂ * 3 ^ b₂)) :
    m₁ = m₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hc1_6 : Nat.Coprime m₁ (2 ^ a₂ * 3 ^ b₂) :=
    ((hc1.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right a₂).mul_right
      ((hc1.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right b₂)
  have hc2_6 : Nat.Coprime m₂ (2 ^ a₁ * 3 ^ b₁) :=
    ((hc2.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right a₁).mul_right
      ((hc2.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right b₁)
  have hm12 : m₁ ∣ m₂ := hc1_6.dvd_of_dvd_mul_right ⟨2 ^ a₁ * 3 ^ b₁, heq.symm⟩
  have hm21 : m₂ ∣ m₁ := hc2_6.dvd_of_dvd_mul_right ⟨2 ^ a₂ * 3 ^ b₂, heq⟩
  have hm : m₁ = m₂ := Nat.dvd_antisymm hm12 hm21
  subst hm
  have hm0 : 0 < m₁ := by
    by_contra hm0'
    have : m₁ = 0 := by omega
    subst this
    simp at hc1
  have hgrid : gridVal (a₁, b₁) = gridVal (a₂, b₂) := Nat.mul_left_cancel hm0 heq
  have hp := gridVal_injective hgrid
  exact ⟨rfl, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- **Proposition 3.3**: For every positive integer `n`, `f(n) ≤ U(n)`. -/
theorem proposition_3_3 {n : ℕ} (hn : 1 ≤ n) : f n ≤ U n := by
  classical
  by_cases hf0 : f n = 0
  · rw [hf0]; exact Nat.zero_le _
  have hf_le : f n ≤ n := Nat.findGreatest_le n
  have hf_spec : ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = f n :=
    Nat.findGreatest_spec (P := fun k => ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k)
      (Nat.zero_le n) ⟨∅, Set.empty_subset _, fun _ ha => False.elim ha, Set.ncard_empty _⟩
  rcases hf_spec with ⟨A, hAsub, hAff, hAcard⟩
  rw [← hAcard]
  set M : Finset ℕ := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
  set A_fin : Finset ℕ := (Finset.Icc 1 n).filter (fun x => x ∈ A)
  have hA_eq_fin : A = (A_fin : Set ℕ) := by
    ext x; simp only [A_fin, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hx => ⟨hAsub hx, hx⟩, fun hx => hx.2⟩
  rw [hA_eq_fin, Set.ncard_coe_finset]
  set piece : ℕ → Finset ℕ :=
    fun m => A_fin.filter (fun x => ∃ p ∈ gridSet ((n : ℝ) / m), x = m * gridVal p)
  have hpiece_disj : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → Disjoint (piece m₁) (piece m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [piece, Finset.mem_filter] at hx1 hx2
    rcases hx1.2 with ⟨p₁, _, rfl⟩
    rcases hx2.2 with ⟨p₂, _, heq⟩
    have hc1 := (Finset.mem_filter.mp hm₁).2
    have hc2 := (Finset.mem_filter.mp hm₂).2
    exact hne (factor_coprime6_unique hc1 hc2 heq).1
  have hA_eq_union : A_fin = M.biUnion piece := by
    ext x
    constructor
    · intro hx
      have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      obtain ⟨m, a, b, hcop, rfl⟩ := exists_factor_coprime6 x hxIcc.1
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        have := hxIcc.1
        omega
      have hpow1 : 1 ≤ 2 ^ a * 3 ^ b := by
        have : 0 < 2 ^ a * 3 ^ b := by positivity
        omega
      have hmn : m ≤ n := le_trans (Nat.le_mul_of_pos_right m hpow1) hxIcc.2
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmn⟩,
          hcop⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, (a, b), ?_, rfl⟩
      rw [mem_gridSet_iff, le_div_iff₀ (by exact_mod_cast hm1)]
      have hle' : 2 ^ a * 3 ^ b * m ≤ n := by linarith [hxIcc.2]
      exact_mod_cast hle'
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨m, _, hxm⟩
      exact (Finset.mem_filter.mp hxm).1
  have hcard_sum : A_fin.card = ∑ m ∈ M, (piece m).card := by
    rw [hA_eq_union, Finset.card_biUnion hpiece_disj]
  rw [hcard_sum]
  have hpiece_le : ∀ m ∈ M, (piece m).card ≤ R ((n : ℝ) / m) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
    let Sm := {y : ℕ | m * y ∈ (piece m : Set ℕ)}
    have hSm_sub : Sm ⊆ S ((n : ℝ) / m) := by
      intro y hy
      simp only [Sm, Set.mem_ofPred_eq, Finset.mem_coe, piece, Finset.mem_filter] at hy
      rcases hy.2 with ⟨⟨a, b⟩, hab, heq⟩
      rw [mem_gridSet_iff] at hab
      have hy_eq : y = gridVal (a, b) := Nat.mul_left_cancel hm1 heq
      exact ⟨a, b, hy_eq, by simpa [gridVal, hy_eq] using hab⟩
    have hSm_ff : ForkFree Sm := by
      intro a ha b1 hb1 b2 hb2
      have ha' : m * a ∈ piece m := ha
      have hb1' : m * b1 ∈ piece m := hb1.1.1
      have hb2' : m * b2 ∈ piece m := hb2.1.1
      have hfa : m * a ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2
      have hfb1 : m * b1 ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1').1).2
      have hfb2 : m * b2 ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hb2').1).2
      have hsub_ff := hAff (m * a) hfa
      have h1 : m * b1 ∈ {z | z ∈ A \ {m * a} ∧ m * a ∣ z} :=
        ⟨⟨hfb1, fun h => hb1.1.2 (Nat.mul_left_cancel hm1 h)⟩, Nat.mul_dvd_mul_left m hb1.2⟩
      have h2 : m * b2 ∈ {z | z ∈ A \ {m * a} ∧ m * a ∣ z} :=
        ⟨⟨hfb2, fun h => hb2.1.2 (Nat.mul_left_cancel hm1 h)⟩, Nat.mul_dvd_mul_left m hb2.2⟩
      exact Nat.mul_left_cancel hm1 (hsub_ff h1 h2)
    have hpiece_eq : (piece m : Set ℕ) = (fun y => m * y) '' Sm := by
      ext z
      simp only [Sm, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, piece, Finset.mem_filter]
      constructor
      · rintro ⟨hz, p, hp, rfl⟩; exact ⟨gridVal p, ⟨hz, p, hp, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    have hcard_eq : (piece m).card = Sm.ncard := by
      rw [← Set.ncard_coe_finset, hpiece_eq,
        Set.ncard_image_of_injective _ (fun x y h => Nat.mul_left_cancel hm1 h)]
    rw [hcard_eq]
    exact (theorem_2_2 hnm1).1 Sm hSm_sub hSm_ff
  set MB : Finset ℕ := M.filter (fun (m : ℕ) => (n : ℝ) / m ∈ B)
  have h5_mem : ∀ m ∈ MB, 5 * m ∈ M := by
    intro m hm
    have hmM := (Finset.mem_filter.mp hm).1
    have hmB := (Finset.mem_filter.mp hm).2
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    have hc6 := (Finset.mem_filter.mp hmM).2
    have ht10 : 10 ≤ (n : ℝ) / m := by
      rcases Set.mem_iUnion.mp hmB.1 with ⟨b, hb⟩
      have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
      linarith [hb.1]
    have h5mn : 5 * m ≤ n := by
      have : (5 : ℝ) * m ≤ n := by
        rw [le_div_iff₀ (by exact_mod_cast hm1)] at ht10; linarith
      exact_mod_cast this
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h5mn⟩, ?_⟩
    exact (by decide : Nat.Coprime 5 6).mul_left hc6
  have hMB_disj : Disjoint MB (MB.image (5 * ·)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm2 with ⟨m', hm', rfl⟩
    have hmB1 := (Finset.mem_filter.mp hm1).2
    have hmB2 := (Finset.mem_filter.mp hm').2
    have hm'_pos : 0 < m' :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).1).1
    have heq5 : (n : ℝ) / m' = 5 * ((n : ℝ) / (5 * m')) := by
      field_simp
    rw [heq5] at hmB2
    have hmB1' : (n : ℝ) / (5 * (m' : ℝ)) ∈ B := by simpa [Nat.cast_mul] using hmB1
    exact (Set.disjoint_left.mp lemma_3_2) hmB2 ⟨(n : ℝ) / (5 * m'), hmB1', rfl⟩
  have hpair_le : ∀ m ∈ MB, (piece m).card + (piece (5 * m)).card ≤
      R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m)) - 1 := by
    intro m hm
    have hmM := (Finset.mem_filter.mp hm).1
    have hmB := (Finset.mem_filter.mp hm).2
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    let C := {y : ℕ | m * y ∈ (piece m : Set ℕ) ∪ (piece (5 * m) : Set ℕ)}
    have hC_sub : C ⊆ S ((n : ℝ) / m) ∪ (fun z => 5 * z) '' S ((n : ℝ) / m / 5) := by
      intro y hy
      simp only [C, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, piece,
          Finset.mem_filter] at hy
      rcases hy with ⟨_, p, hp, heq⟩ | ⟨_, p, hp, heq⟩
      · left
        have hy_eq : y = gridVal p := Nat.mul_left_cancel hm1 heq
        rw [mem_gridSet_iff] at hp
        exact ⟨p.1, p.2, hy_eq, by simpa [gridVal, hy_eq] using hp⟩
      · right
        have hy_eq : y = 5 * gridVal p := by
          have : m * y = m * (5 * gridVal p) := by rw [heq]; ring
          exact Nat.mul_left_cancel hm1 this
        rw [mem_gridSet_iff] at hp
        refine ⟨gridVal p, ⟨p.1, p.2, rfl, ?_⟩, hy_eq.symm⟩
        have : (n : ℝ) / m / 5 = (n : ℝ) / (5 * m) := by ring
        rw [this]
        exact_mod_cast hp
    have hC_ff : ForkFree C := by
      intro a ha b1 hb1 b2 hb2
      have hmemA : ∀ z ∈ C, m * z ∈ A := by
        intro z hz
        rcases hz with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2
      have hsub_ff := hAff (m * a) (hmemA a ha)
      have h1 : m * b1 ∈ {z | z ∈ A \ {m * a} ∧ m * a ∣ z} :=
        ⟨⟨hmemA b1 hb1.1.1, fun h => hb1.1.2 (Nat.mul_left_cancel hm1 h)⟩,
          Nat.mul_dvd_mul_left m hb1.2⟩
      have h2 : m * b2 ∈ {z | z ∈ A \ {m * a} ∧ m * a ∣ z} :=
        ⟨⟨hmemA b2 hb2.1.1, fun h => hb2.1.2 (Nat.mul_left_cancel hm1 h)⟩,
          Nat.mul_dvd_mul_left m hb2.2⟩
      exact Nat.mul_left_cancel hm1 (hsub_ff h1 h2)
    have hC_eq : (piece m : Set ℕ) ∪ (piece (5 * m) : Set ℕ) = (fun y => m * y) '' C := by
      ext z
      simp only [C, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, piece,
        Finset.mem_filter]
      constructor
      · rintro (⟨hz, p, hp, rfl⟩ | ⟨hz, p, hp, heq⟩)
        · exact ⟨gridVal p, Or.inl ⟨hz, p, hp, rfl⟩, rfl⟩
        · refine ⟨5 * gridVal p, Or.inr ?_, by rw [heq]; ring⟩
          have hzm : m * (5 * gridVal p) = z := by rw [heq]; ring
          rw [hzm]
          exact ⟨hz, p, hp, heq⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    have hdisj_pm : Disjoint (piece m) (piece (5 * m)) :=
      hpiece_disj m hmM (5 * m) (h5_mem m hm) (by omega)
    have hC_card : (piece m).card + (piece (5 * m)).card = C.ncard := by
      rw [← Finset.card_union_of_disjoint hdisj_pm, ← Set.ncard_coe_finset,
        Finset.coe_union, hC_eq,
        Set.ncard_image_of_injective _ (fun x y h => Nat.mul_left_cancel hm1 h)]
    have h31 := lemma_3_1 hmB hC_sub hC_ff
    have hdiv5 : (n : ℝ) / m / 5 = (n : ℝ) / (5 * m) := by ring
    rw [hC_card]
    rw [hdiv5] at h31
    exact h31
  -- Split `M` into `MB`, `MB.image (5 * ·)`, and `M \ (MB ∪ MB.image (5 * ·))`
  set MB5 := MB.image (5 * ·)
  set Mrest := M \ (MB ∪ MB5)
  have hM_sub : MB ∪ MB5 ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; exact h5_mem m hm)
  have hM_eq : M = (MB ∪ MB5) ∪ Mrest := (Finset.union_sdiff_of_subset hM_sub).symm
  have hdisj_rest : Disjoint (MB ∪ MB5) Mrest := disjoint_sdiff_self_right
  have hsum_split : ∑ m ∈ M, (piece m).card =
      ∑ m ∈ MB, ((piece m).card + (piece (5 * m)).card) + ∑ m ∈ Mrest, (piece m).card := by
    conv_lhs => rw [hM_eq, Finset.sum_union hdisj_rest, Finset.sum_union hMB_disj]
    have himg : ∑ m ∈ MB5, (piece m).card = ∑ m ∈ MB, (piece (5 * m)).card :=
      Finset.sum_image (fun a _ b _ h => by omega)
    rw [himg, ← Finset.sum_add_distrib]
  have hR_split : ∑ m ∈ M, R ((n : ℝ) / m) =
      ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m))) + ∑ m ∈ Mrest, R ((n : ℝ) / m) := by
    conv_lhs => rw [hM_eq, Finset.sum_union hdisj_rest, Finset.sum_union hMB_disj]
    have himg : ∑ m ∈ MB5, R ((n : ℝ) / m) = ∑ m ∈ MB, R ((n : ℝ) / (5 * m)) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl
      intro m _
      simp [Nat.cast_mul]
    rw [himg, ← Finset.sum_add_distrib]
  have hR_ge1 : ∀ m ∈ MB, 1 ≤ R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m)) := by
    intro m hm
    have hmM := (Finset.mem_filter.mp hm).1
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).2
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
    have hR1 : 1 ≤ R ((n : ℝ) / m) := by
      unfold R; rw [ite_eq_right (not_lt_of_ge hnm1)]; omega
    omega
  have hU_eq : U n = ∑ m ∈ M, R ((n : ℝ) / m) - MB.card := by
    unfold U
    change ∑ m ∈ M, (R ((n : ℝ) / m) - if (n : ℝ) / m ∈ B then 1 else 0) = _
    have hR_ge : ∀ m ∈ M, (if (n : ℝ) / m ∈ B then 1 else 0) ≤ R ((n : ℝ) / m) := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
      have hR1 : 1 ≤ R ((n : ℝ) / m) := by
        unfold R; rw [ite_eq_right (not_lt_of_ge hnm1)]; omega
      split_ifs <;> omega
    have hsum_sub : ∑ m ∈ M, (R ((n : ℝ) / m) - if (n : ℝ) / m ∈ B then 1 else 0) +
        ∑ m ∈ M, (if (n : ℝ) / m ∈ B then 1 else 0) = ∑ m ∈ M, R ((n : ℝ) / m) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      exact Nat.sub_add_cancel (hR_ge m hm)
    have hMB_card : ∑ m ∈ M, (if (n : ℝ) / m ∈ B then 1 else 0) = MB.card := by
      rw [← Finset.sum_filter]
      simp [MB]
    omega
  have hsum_le : ∑ m ∈ MB, ((piece m).card + (piece (5 * m)).card) +
      ∑ m ∈ Mrest, (piece m).card ≤
      ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m)) - 1) +
      ∑ m ∈ Mrest, R ((n : ℝ) / m) := by
    refine Nat.add_le_add (Finset.sum_le_sum hpair_le) ?_
    refine Finset.sum_le_sum (fun m hm => hpiece_le m (Finset.sdiff_subset hm))
  have hsum_sub_B : ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m)) - 1) + MB.card =
      ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m))) := by
    have h1 : ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m)) - 1) +
        ∑ m ∈ MB, 1 = ∑ m ∈ MB, (R ((n : ℝ) / m) + R ((n : ℝ) / (5 * m))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      exact Nat.sub_add_cancel (hR_ge1 m hm)
    simpa using h1
  omega

/-! ### Section 5: The density `c` and the coefficient series (Theorem 1.2) -/

/-- Mantissa `[x]_b = x / b ^ ⌊log_b x⌋ ∈ [1, b)` for `x > 0` and `b > 1`. -/
noncomputable def mantissa (b x : ℝ) : ℝ := x / b ^ ⌊Real.logb b x⌋

/-- The step function `φ` on `[1, 3)` from Table 1. -/
noncomputable def φ (t : ℝ) : ℝ :=
  30 * (if t < 3 / 2 then 1 else 0) - 60 * (if 2 ≤ t then 1 else 0) -
  60 * (if 10 / 9 ≤ t ∧ t < 4 / 3 then 1 else 0) +
  48 * (if t < 16 / 15 ∨ 8 / 3 ≤ t then 1 else 0)

/-- The step function `ψ` on `[1, 4)` from Table 1. -/
noncomputable def ψ (s : ℝ) : ℝ :=
  30 * (if s < 2 then 1 else 0) - 60 * (if 2 ≤ s then 1 else 0) -
  6 * (if 8 / 5 ≤ s ∧ s < 2 then 1 else 0) +
  5 * (if 4 / 3 ≤ s ∧ s < 5 / 3 then 1 else 0)

/-- The limiting density `c` of `U(n) / n`. -/
noncomputable def c : ℝ :=
  (32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
    ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ))) / 180

theorem c_formula :
    180 * c = 32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
      ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
  unfold c; ring

lemma mantissa_pow_bounds {b : ℝ} (hb : 1 < b) (x : ℝ) (hx : 1 ≤ x) :
    let m := ⌊Real.logb b x⌋₊
    b ^ m ≤ x ∧ x < b ^ (m + 1) ∧ mantissa b x = x / b ^ m := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.logb b x := Real.logb_nonneg hb hx
  have hm_eq : ⌊Real.logb b x⌋ = (⌊Real.logb b x⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor hlog0).symm
  have h1 : b ^ ⌊Real.logb b x⌋₊ ≤ x := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hb hx0]
    exact Nat.floor_le hlog0
  have h2 : x < b ^ (⌊Real.logb b x⌋₊ + 1) := by
    rw [← Real.rpow_natCast b (⌊Real.logb b x⌋₊ + 1), ← Real.logb_lt_iff_lt_rpow hb hx0]
    push_cast
    exact Nat.lt_floor_add_one _
  refine ⟨h1, h2, ?_⟩
  unfold mantissa
  rw [hm_eq, zpow_natCast]

lemma mem_E3_two_pow4 (k : ℕ) :
    2 * (4 : ℝ) ^ k ∈ E3 ↔ mantissa 3 ((4 : ℝ) ^ k) < 3 / 2 := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, div_lt_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    by_cases hbm : b ≤ m
    · have hbm' : b = m := by
        by_contra hne
        have hlt : b + 1 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hbm'
      rw [pow_succ] at hb2
      linarith
    · have hlt : m + 1 ≤ b := by omega
      have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ b := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hlt
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · linarith
    · rw [pow_succ]; linarith

lemma mem_E3_pow4 (k : ℕ) :
    (4 : ℝ) ^ k ∈ E3 ↔ 2 ≤ mantissa 3 ((4 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    by_cases hbm : b ≤ m
    · have hbm' : b = m := by
        by_contra hne
        have hlt : b + 1 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hbm'; exact hb1
    · have hlt : m + 1 ≤ b := by omega
      have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ b := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hle
    refine Set.mem_iUnion.mpr ⟨m, hle, h2⟩

lemma mem_B3_pow4 (k : ℕ) :
    (4 : ℝ) ^ k ∈ B3 ↔ 10 / 9 ≤ mantissa 3 ((4 : ℝ) ^ k) ∧
      mantissa 3 ((4 : ℝ) ^ k) < 4 / 3 := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h3pos, div_lt_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    have hbm : m = b + 2 := by
      have hlo : (3 : ℝ) ^ (b + 2) ≤ (4 : ℝ) ^ k := by
        rw [pow_add]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num
        linarith
      have hhi : (4 : ℝ) ^ k < (3 : ℝ) ^ (b + 3) := by
        rw [pow_add]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num
        linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 2) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      · have hp : (3 : ℝ) ^ (b + 3) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
        linarith
    rw [hbm, pow_add]
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with hm0 | hm1'
      · have hk0 : (4 : ℝ) ^ k < 3 := by simpa [hm0] using h2
        have h4k : k = 0 := by
          by_contra hk0'
          have : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
            calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
              _ ≤ (4 : ℝ) ^ k := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk0')
          linarith
        subst h4k; norm_num [hm0] at hlo
      · have hk1 : (4 : ℝ) ^ k < 9 := by
          have : (3 : ℝ) ^ (m + 1) = 9 := by rw [hm1']; norm_num
          linarith
        have h4k : k ≤ 1 := by
          by_contra hk2
          have : (16 : ℝ) ≤ (4 : ℝ) ^ k := by
            calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
              _ ≤ (4 : ℝ) ^ k := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          linarith
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4k with hk0 | hk1'
        · subst hk0; norm_num [hm1'] at h1
        · subst hk1'; norm_num [hm1'] at hhi
    refine Set.mem_iUnion.mpr ⟨m - 2, ?_, ?_⟩
    · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
        calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
          _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
      linarith
    · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
        calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
          _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
      linarith

lemma mem_B3_five_fourths_pow4 {k : ℕ} (hk : 1 ≤ k) :
    5 / 4 * (4 : ℝ) ^ k ∈ B3 ↔ mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨
      8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    have : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
        _ ≤ (4 : ℝ) ^ k := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hk
    have : (3 : ℝ) ^ (m + 1) = 3 := by rw [hm0]; norm_num
    linarith
  rw [hm_eq, div_lt_iff₀ h3pos, le_div_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    have h4lo : 8 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ k := by linarith
    have h4hi : (4 : ℝ) ^ k < 48 / 5 * (3 : ℝ) ^ b := by linarith
    by_cases hbm : m ≤ b + 1
    · have hbm' : m = b + 1 := by
        by_contra hne
        have hlt : m + 1 ≤ b + 1 := by omega
        have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        rw [pow_succ] at hp
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        exfalso
        have hp' : (3 : ℝ) ^ (m + 1) ≤ 3 * (3 : ℝ) ^ b := by
          calc (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 1) := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
            _ = 3 * (3 : ℝ) ^ b := by rw [pow_succ]; ring
        linarith
      right; rw [hbm', pow_succ]; linarith
    · have hbm' : m = b + 2 := by
        by_contra hne
        have hlt : b + 3 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 3) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        rw [pow_add] at hp
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num at hp; linarith
      left; rw [hbm', pow_add]; norm_num at *; linarith
  · rintro (hlt | hle)
    · have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm_eq1 : m = 1 := by omega
        have h4k_le : (4 : ℝ) ^ k < 16 / 5 := by
          have : (3 : ℝ) ^ m = 3 := by rw [hm_eq1]; norm_num
          linarith
        have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
          calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
            _ ≤ (4 : ℝ) ^ k := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hk
        linarith
      refine Set.mem_iUnion.mpr ⟨m - 2, ?_, ?_⟩
      · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
            _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
        linarith
      · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
            _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
        linarith
    · refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
      · have heq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
            _ = 3 * (3 : ℝ) ^ (m - 1) := by rw [pow_succ]; ring
        linarith
      · have heq : (3 : ℝ) ^ (m + 1) = 9 * (3 : ℝ) ^ (m - 1) := by
          calc (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ (m - 1 + 2) := by congr 1; omega
            _ = 9 * (3 : ℝ) ^ (m - 1) := by rw [pow_add]; ring
        linarith

lemma mem_E4_two_pow3 (k : ℕ) :
    2 * (3 : ℝ) ^ k ∈ E4 ↔ mantissa 4 ((3 : ℝ) ^ k) < 2 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    by_cases hjm : j ≤ m
    · have hjm' : j = m := by
        by_contra hne
        have hlt : j + 1 ≤ m := by omega
        have hp : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hjm'; rw [pow_succ] at hj2; linarith
    · have hlt : m + 1 ≤ j := by omega
      have hp : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ j := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hlt
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · linarith
    · rw [pow_succ]; linarith

lemma mem_E4_pow3 (k : ℕ) :
    (3 : ℝ) ^ k ∈ E4 ↔ 2 ≤ mantissa 4 ((3 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    by_cases hjm : j ≤ m
    · have hjm' : j = m := by
        by_contra hne
        have hlt : j + 1 ≤ m := by omega
        have hp : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hjm'; exact hj1
    · have hlt : m + 1 ≤ j := by omega
      have hp : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ j := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hle
    exact Set.mem_iUnion.mpr ⟨m, hle, h2⟩

lemma mem_B4_ten_pow3 (k : ℕ) :
    10 * (3 : ℝ) ^ k ∈ B4 ↔ 8 / 5 ≤ mantissa 4 ((3 : ℝ) ^ k) ∧
      mantissa 4 ((3 : ℝ) ^ k) < 2 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    have hjm : j = m + 2 := by
      have h4j_lo : (4 : ℝ) ^ (m + 1) < (4 : ℝ) ^ j := by
        have : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
        linarith
      have h4j_lo_nat : m + 1 < j := by
        by_contra hle
        have hp : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (m + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      have h4j_hi : (4 : ℝ) ^ j < (4 : ℝ) ^ (m + 3) := by
        have h64 : (4 : ℝ) ^ (m + 3) = 16 * (4 : ℝ) ^ (m + 1) := by
          rw [pow_add, pow_add]; ring
        linarith
      have hlt : j < m + 3 := by
        by_contra hge
        have hp : (4 : ℝ) ^ (m + 3) ≤ (4 : ℝ) ^ j := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      omega
    subst hjm
    rw [pow_add] at hj1 hj2
    norm_num at hj1 hj2
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine Set.mem_iUnion.mpr ⟨m + 2, ?_, ?_⟩
    · rw [pow_add]; norm_num; linarith
    · rw [pow_add]; norm_num; linarith

lemma mem_B4_twelve_pow3 (k : ℕ) :
    12 * (3 : ℝ) ^ k ∈ B4 ↔ 4 / 3 ≤ mantissa 4 ((3 : ℝ) ^ k) ∧
      mantissa 4 ((3 : ℝ) ^ k) < 5 / 3 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    have hjm : j = m + 2 := by
      have h4j_lo : (4 : ℝ) ^ (m + 1) < (4 : ℝ) ^ j := by
        have : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
        linarith
      have h4j_lo_nat : m + 1 < j := by
        by_contra hle
        have hp : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (m + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      have h4j_hi : (4 : ℝ) ^ j < (4 : ℝ) ^ (m + 3) := by
        have h64 : (4 : ℝ) ^ (m + 3) = 16 * (4 : ℝ) ^ (m + 1) := by
          rw [pow_add, pow_add]; ring
        linarith
      have hlt : j < m + 3 := by
        by_contra hge
        have hp : (4 : ℝ) ^ (m + 3) ≤ (4 : ℝ) ^ j := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      omega
    subst hjm
    rw [pow_add] at hj1 hj2
    norm_num at hj1 hj2
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine Set.mem_iUnion.mpr ⟨m + 2, ?_, ?_⟩
    · rw [pow_add]; norm_num; linarith
    · rw [pow_add]; norm_num; linarith

/-- Number of positive integers `≤ y` coprime to `6`. -/
noncomputable def N6 (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card

lemma N6_zero_of_lt_one {y : ℝ} (hy : y < 1) : N6 y = 0 := by
  unfold N6
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  rw [hfl]
  simp

lemma N6_le_self {y : ℝ} (hy : 0 ≤ y) : (N6 y : ℝ) ≤ y := by
  unfold N6
  have h1 : ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card ≤
      (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc 1 ⌊y⌋₊).card = ⌊y⌋₊ := by simp
  have h3 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h12 : ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card ≤ ⌊y⌋₊ := by omega
  have h12r : (((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card : ℝ) ≤ ⌊y⌋₊ := by
    exact_mod_cast h12
  linarith

lemma count_coprime6_six_block (q : ℕ) :
    ((Finset.Icc (6 * q + 1) (6 * q + 6)).filter (fun m => Nat.Coprime m 6)).card = 2 := by
  have hset : (Finset.Icc (6 * q + 1) (6 * q + 6)).filter (fun m => Nat.Coprime m 6) =
      {6 * q + 1, 6 * q + 5} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have hcop_mod : ∀ r, r ≤ 6 → (Nat.Coprime (6 * q + r) 6 ↔ r = 1 ∨ r = 5) := by
      intro r hr
      rw [add_comm, mul_comm 6 q, Nat.coprime_add_mul_right_left]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · rintro ⟨⟨hle1, hle2⟩, hcop⟩
      have hm_eq : m = 6 * q + (m - 6 * q) := by omega
      have hr : m - 6 * q ≤ 6 := by omega
      have hcop' := hcop
      rw [hm_eq] at hcop'
      rcases (hcop_mod (m - 6 * q) hr).mp hcop' with h1 | h5
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · refine ⟨⟨by omega, by omega⟩, (hcop_mod 1 (by omega)).mpr (Or.inl rfl)⟩
      · refine ⟨⟨by omega, by omega⟩, (hcop_mod 5 (by omega)).mpr (Or.inr rfl)⟩
  rw [hset, Finset.card_pair (by omega)]

lemma count_coprime6_mul6 (q : ℕ) :
    ((Finset.Icc 1 (6 * q)).filter (fun m => Nat.Coprime m 6)).card = 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (6 * (q + 1)) =
        Finset.Icc 1 (6 * q) ∪ Finset.Icc (6 * q + 1) (6 * q + 6) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (6 * q)) (Finset.Icc (6 * q + 1) (6 * q + 6)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), ih,
      count_coprime6_six_block q]
    ring

lemma N6_approx {y : ℝ} (hy : 0 ≤ y) : |(N6 y : ℝ) - y / 3| ≤ 2 := by
  set N := ⌊y⌋₊
  set q := N / 6
  have hlo_nat : 2 * q ≤ N6 y := by
    unfold N6
    rw [← count_coprime6_mul6 q]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hhi_nat : N6 y ≤ 2 * (q + 1) := by
    unfold N6
    rw [← count_coprime6_mul6 (q + 1)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hlo : 2 * (q : ℝ) ≤ (N6 y : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (N6 y : ℝ) ≤ 2 * ((q : ℝ) + 1) := by exact_mod_cast hhi_nat
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have h6q_le : 6 * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 6
  have hN_lt : (N : ℝ) ≤ 6 * (q : ℝ) + 5 := by
    have : N ≤ 6 * q + 5 := by omega
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

lemma tendsto_N6_div {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ => (N6 ((n : ℝ) / x) : ℝ) / n)
      Filter.atTop (nhds (1 / (3 * x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max K 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right K 1) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hK_lt : 2 / ε < n := lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hn)
  have happrox := N6_approx (div_nonneg hn0.le hx.le)
  have hdiff : |(N6 ((n : ℝ) / x) : ℝ) / n - 1 / (3 * x)| =
      |(N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3| / n := by
    have h1 : (N6 ((n : ℝ) / x) : ℝ) / n - 1 / (3 * x) =
        ((N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3) / n := by field_simp
    rw [h1, abs_div, abs_of_pos hn0]
  rw [Real.dist_eq, hdiff]
  calc |(N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3| / n
      ≤ 2 / n := div_le_div_of_nonneg_right happrox hn0.le
    _ < ε := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hε] at hK_lt; linarith

lemma card_filter_le_div {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    (((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).filter
      (fun (m : ℕ) => x ≤ (n : ℝ) / m)).card = N6 ((n : ℝ) / x) := by
  unfold N6
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hx0 : 0 < x := by linarith
  constructor
  · rintro ⟨⟨⟨hm1, _⟩, hcop⟩, hle⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hle' : (m : ℝ) ≤ (n : ℝ) / x := by
      rw [le_div_iff₀ hx0]
      rw [le_div_iff₀ hm0] at hle
      linarith
    exact ⟨⟨hm1, Nat.le_floor hle'⟩, hcop⟩
  · rintro ⟨⟨hm1, hmfl⟩, hcop⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hle' : (m : ℝ) ≤ (n : ℝ) / x :=
      le_trans (by exact_mod_cast hmfl) (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hx0.le))
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by
        calc (m : ℝ) ≤ (n : ℝ) / x := hle'
          _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hx
          _ = n := by ring
      exact_mod_cast this
    refine ⟨⟨⟨hm1, hmn⟩, hcop⟩, ?_⟩
    rw [le_div_iff₀ hm0]
    rw [le_div_iff₀ hx0] at hle'
    linarith

lemma sum_filter_const_le_div {n : ℕ} {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
      (if x ≤ (n : ℝ) / m then v else 0) = v * (N6 ((n : ℝ) / x) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_le_div hx, mul_comm]

lemma sum_floor_logb_eq {n b : ℕ} (hb : 1 < b) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
      (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) =
    ∑ k ∈ Finset.Icc 1 n, (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) := by
  let M := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
  have h1 : ∀ m ∈ M, (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (if (b : ℝ) ^ k ≤ (n : ℝ) / m then (1 : ℝ) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
    have hbR : (1 : ℝ) < b := by exact_mod_cast hb
    have hnm0 : (0 : ℝ) < (n : ℝ) / m := by linarith
    have hfl_le : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ ≤ n := by
      have hpow : (b : ℝ) ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ ≤ (n : ℝ) / m := by
        rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hbR hnm0]
        exact Nat.floor_le (Real.logb_nonneg hbR hnm1)
      have h2k : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ <
          (b : ℝ) ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
        have h2le : (2 : ℕ) ≤ b := hb
        have hnat : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ <
            b ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
          calc ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊
              < 2 ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := Nat.lt_two_pow_self
            _ ≤ b ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := Nat.pow_le_pow_left h2le _
        exact_mod_cast hnat
      have hle_n : (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) ≤ n := by
        have : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        linarith
      exact_mod_cast hle_n
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun (k : ℕ) => (b : ℝ) ^ k ≤ (n : ℝ) / m) =
        Finset.Icc 1 ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hiff : (b : ℝ) ^ k ≤ (n : ℝ) / m ↔ k ≤ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
        rw [Nat.le_floor_iff (Real.logb_nonneg hbR hnm1),
          Real.le_logb_iff_rpow_le hbR hnm0, Real.rpow_natCast]
      rw [hiff]
      constructor
      · rintro ⟨⟨hk1, _⟩, hkle⟩; exact ⟨hk1, hkle⟩
      · rintro ⟨hk1, hkle⟩; exact ⟨⟨hk1, le_trans hkle hfl_le⟩, hkle⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast le_of_lt hb)
  simpa using sum_filter_const_le_div hb1 1

lemma tendsto_sum_floor_logb_div {b : ℕ} (hb : 1 < b) :
    Filter.Tendsto
      (fun n : ℕ => (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
        (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ)) / n)
      Filter.atTop (nhds (1 / (3 * ((b : ℝ) - 1)))) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hsum_geom : Summable (fun k : ℕ => if 1 ≤ k then (b : ℝ) ^ (-(k : ℤ)) else 0) := by
    have hs : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)
    refine hs.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
    split_ifs
    · rw [zpow_neg, zpow_natCast, inv_pow]
    · positivity
  have hlim : ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ => if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0)
      Filter.atTop (nhds (if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0)) := by
    intro k
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact tendsto_N6_div (by positivity)
    · simp only [hk, ↓reduceIte, tendsto_const_nhds]
  have hbound : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ k : ℕ,
      ‖if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0‖ ≤
        if 1 ≤ k then (b : ℝ) ^ (-(k : ℤ)) else 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun (n : ℕ) hn k => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    split_ifs with hk
    · rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn0.le)]
      have hle := N6_le_self (div_nonneg hn0.le (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ k))
      calc (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n
          ≤ ((n : ℝ) / (b : ℝ) ^ k) / n := div_le_div_of_nonneg_right hle hn0.le
        _ = (b : ℝ) ^ (-(k : ℤ)) := by
            rw [zpow_neg, zpow_natCast]; field_simp
    · simp
  have ht := tendsto_tsum_of_dominated_convergence hsum_geom hlim hbound
  have heq_fn : ∀ᶠ n in Filter.atTop,
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
        (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ)) / n =
      ∑' k : ℕ, if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    rw [sum_floor_logb_eq hb, Finset.sum_div]
    symm
    rw [tsum_eq_sum (s := Finset.Icc 1 n)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [hk1]
    · intro k hk
      by_cases hk1 : 1 ≤ k
      · have hnk : n < k := by
          simp only [Finset.mem_Icc, not_and, not_le] at hk
          exact hk hk1
        have hlt1 : (n : ℝ) / (b : ℝ) ^ k < 1 := by
          rw [div_lt_one (by positivity)]
          have h2k : (k : ℝ) < (b : ℝ) ^ k := by
            have : k < b ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb k)
            exact_mod_cast this
          have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
          linarith
        simp [hk1, N6_zero_of_lt_one hlt1]
      · simp [hk1]
  have hlim_eq : (∑' k : ℕ, if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
      1 / (3 * ((b : ℝ) - 1)) := by
    have hsplit : (∑' k : ℕ, if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
        (1 / 3 : ℝ) * ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + 1) := by
      have h1 : ∀ k : ℕ, (if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
          (1 / 3 : ℝ) * (if 1 ≤ k then ((b : ℝ)⁻¹) ^ k else 0) := by
        intro k; split_ifs
        · rw [inv_pow]; ring
        · ring
      simp_rw [h1, tsum_mul_left]
      congr 1
      have hs : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)
      have hs' : Summable (fun k : ℕ => if 1 ≤ k then ((b : ℝ)⁻¹) ^ k else 0) :=
        hs.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity)
      rw [Summable.tsum_eq_zero_add hs']
      simp
    rw [hsplit]
    have hgeom : ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + 1) = (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹ := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)]
    rw [hgeom]
    have hb0 : (b : ℝ) ≠ 0 := by linarith
    have hb1' : (b : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← hlim_eq]
  exact ht.congr' (heq_fn.mono fun _ h => h.symm)

lemma indicator_inter_intervals {u v w z t : ℝ}
    (huv : u < v) (hwz : w < z) (hvz : v ≠ z) (huz : u ≠ z) (hvw : v ≠ w) :
    (if u ≤ t ∧ t < v ∧ w ≤ t ∧ t < z then (1 : ℝ) else 0) =
      (if u ≤ t then (if w ≤ u ∧ u < z then 1 else 0) else 0) -
      (if v ≤ t then (if w ≤ v ∧ v < z then 1 else 0) else 0) +
      (if w ≤ t then (if u ≤ w ∧ w < v then 1 else 0) else 0) -
      (if z ≤ t then (if u ≤ z ∧ z < v then 1 else 0) else 0) -
      (if u = w ∧ u ≤ t then 1 else 0) := by
  by_cases htu : u ≤ t <;> by_cases htv : v ≤ t <;>
    by_cases htw : w ≤ t <;> by_cases htz : z ≤ t
  all_goals
    try simp only [htu, htv, htw, htz, ↓reduceIte, and_true, and_false, false_and, true_and,
      not_lt_of_ge]
  all_goals
    try (exfalso; linarith)
  all_goals
    by_cases huw : u = w
    · subst huw
      try simp only [↓reduceIte, le_rfl, true_and]
      try simp_rw [ite_and]
      (try split_ifs) <;> first | (norm_num; done) | linarith | (exfalso; exact hvz (by linarith))
    · try simp only [huw, ↓reduceIte]
      try simp_rw [ite_and]
      (try split_ifs) <;> first | (norm_num; done) | linarith | (exfalso; exact huw (by linarith)) |
        (exfalso; exact hvz (by linarith)) | (exfalso; exact huz (by linarith)) |
        (exfalso; exact hvw (by linarith))

open Classical in
lemma E4_ind_eq {t : ℝ} {J : ℕ} (ht1 : 1 ≤ t) (htJ : t < (4 : ℝ) ^ (J + 1)) :
    (if t ∈ E4 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (J + 1),
        ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) := by
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Set.Ico (2 * (4 : ℝ) ^ j₁) ((4 : ℝ) ^ (j₁ + 1)))
        (Set.Ico (2 * (4 : ℝ) ^ j₂) ((4 : ℝ) ^ (j₂ + 1))) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (4 : ℝ) ^ (j₁ + 1) ≤ (4 : ℝ) ^ j₂ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (4 : ℝ) ^ j₂ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : (4 : ℝ) ^ (j₂ + 1) ≤ (4 : ℝ) ^ j₁ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (4 : ℝ) ^ j₁ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ j : ℕ,
      (if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0) =
      if 2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1) then 1 else 0 := by
    intro j
    have hlt : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    rw [ite_and]
    split_ifs <;> (try norm_num) <;> linarith
  simp_rw [hterm]
  by_cases htE4 : t ∈ E4
  · rw [ite_eq_left htE4]
    rcases Set.mem_iUnion.mp htE4 with ⟨j₀, hj₀⟩
    have hj₀_lt : j₀ < J + 1 := by
      by_contra hge
      have hp : (4 : ℝ) ^ (J + 1) ≤ (4 : ℝ) ^ j₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hj₀.1]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀.1, hj₀.2]
    · intro j _ hne
      have hnot : ¬ (2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1)) :=
        fun h => (Set.disjoint_left.mp (hdisj j j₀ hne)) h hj₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
  · rw [ite_eq_right htE4]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ (2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1)) :=
      fun h => htE4 (Set.mem_iUnion.mpr ⟨j, h⟩)
    simp [hnot]

open Classical in
lemma E3_ind_eq {t : ℝ} {B_max : ℕ} (ht1 : 1 ≤ t) (htB : t < (3 : ℝ) ^ (B_max + 1)) :
    (if t ∈ E3 then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range (B_max + 1),
        ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) := by
  have hdisj : ∀ b₁ b₂ : ℕ, b₁ ≠ b₂ →
      Disjoint (Set.Ico (2 * (3 : ℝ) ^ b₁) ((3 : ℝ) ^ (b₁ + 1)))
        (Set.Ico (2 * (3 : ℝ) ^ b₂) ((3 : ℝ) ^ (b₂ + 1))) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (3 : ℝ) ^ (b₁ + 1) ≤ (3 : ℝ) ^ b₂ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (3 : ℝ) ^ b₂ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : (3 : ℝ) ^ (b₂ + 1) ≤ (3 : ℝ) ^ b₁ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (3 : ℝ) ^ b₁ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ b : ℕ,
      (if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0) =
      if 2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1) then 1 else 0 := by
    intro b
    have hlt : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    rw [ite_and]
    split_ifs <;> (try norm_num) <;> linarith
  simp_rw [hterm]
  by_cases htE3 : t ∈ E3
  · rw [ite_eq_left htE3]
    rcases Set.mem_iUnion.mp htE3 with ⟨b₀, hb₀⟩
    have hb₀_lt : b₀ < B_max + 1 := by
      by_contra hge
      have hp : (3 : ℝ) ^ (B_max + 1) ≤ (3 : ℝ) ^ b₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hb₀.1]
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀.1, hb₀.2]
    · intro b _ hne
      have hnot : ¬ (2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1)) :=
        fun h => (Set.disjoint_left.mp (hdisj b b₀ hne)) h hb₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hb₀_lt))
  · rw [ite_eq_right htE3]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1)) :=
      fun h => htE3 (Set.mem_iUnion.mpr ⟨b, h⟩)
    simp [hnot]

open Classical in
lemma B3_ind_eq {t : ℝ} {B_max : ℕ} (_ht1 : 1 ≤ t) (htB : t < 10 * (3 : ℝ) ^ B_max) :
    (if t ∈ B3 then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range B_max,
        ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) := by
  have hdisj : ∀ b₁ b₂ : ℕ, b₁ ≠ b₂ →
      Disjoint (Set.Ico (10 * (3 : ℝ) ^ b₁) (12 * (3 : ℝ) ^ b₁))
        (Set.Ico (10 * (3 : ℝ) ^ b₂) (12 * (3 : ℝ) ^ b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 3 * (3 : ℝ) ^ b₁ ≤ (3 : ℝ) ^ b₂ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (3 : ℝ) ^ b₁ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : 3 * (3 : ℝ) ^ b₂ ≤ (3 : ℝ) ^ b₁ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (3 : ℝ) ^ b₂ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ b : ℕ,
      (if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0) =
      if 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b then 1 else 0 := by
    intro b
    have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    rw [ite_and]
    split_ifs <;> linarith
  simp_rw [hterm]
  by_cases htB3 : t ∈ B3
  · rw [ite_eq_left htB3]
    rcases Set.mem_iUnion.mp htB3 with ⟨b₀, hb₀⟩
    have hb₀_lt : b₀ < B_max := by
      by_contra hge
      have hp : (3 : ℝ) ^ B_max ≤ (3 : ℝ) ^ b₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hb₀.1]
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀.1, hb₀.2]
    · intro b _ hne
      have hnot : ¬ (10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b) :=
        fun h => (Set.disjoint_left.mp (hdisj b b₀ hne)) h hb₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hb₀_lt))
  · rw [ite_eq_right htB3]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b) :=
      fun h => htB3 (Set.mem_iUnion.mpr ⟨b, h⟩)
    simp [hnot]

open Classical in
lemma B4_ind_eq {t : ℝ} {J : ℕ} (ht1 : 1 ≤ t) (htJ : t < (4 : ℝ) ^ J) :
    (if t ∈ B4 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range J,
        ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) := by
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Set.Ico ((4 : ℝ) ^ j₁) (5 / 4 * (4 : ℝ) ^ j₁))
        (Set.Ico ((4 : ℝ) ^ j₂) (5 / 4 * (4 : ℝ) ^ j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 4 * (4 : ℝ) ^ j₁ ≤ (4 : ℝ) ^ j₂ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (4 : ℝ) ^ j₁ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : 4 * (4 : ℝ) ^ j₂ ≤ (4 : ℝ) ^ j₁ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (4 : ℝ) ^ j₂ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ j : ℕ,
      (if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0) =
      if (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
    intro j
    have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    rw [ite_and]
    split_ifs <;> linarith
  simp_rw [hterm]
  by_cases htB4 : t ∈ B4
  · rw [ite_eq_left htB4]
    rcases Set.mem_iUnion.mp htB4 with ⟨j₀, hj₀⟩
    have hj₀_lt : j₀ < J := by
      by_contra hge
      have hp : (4 : ℝ) ^ J ≤ (4 : ℝ) ^ j₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hj₀.1]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀.1, hj₀.2]
    · intro j _ hne
      have hnot : ¬ ((4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j) :=
        fun h => (Set.disjoint_left.mp (hdisj j j₀ hne)) h hj₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
  · rw [ite_eq_right htB4]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ ((4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j) :=
      fun h => htB4 (Set.mem_iUnion.mpr ⟨j, h⟩)
    simp [hnot]

lemma pow4_ne_pow3 (a b : ℕ) (ha : 0 < a ∨ 0 < b) : (4 : ℝ) ^ a ≠ (3 : ℝ) ^ b := by
  intro h
  have hnat : 4 ^ a = 3 ^ b := by exact_mod_cast h
  have hcop : Nat.Coprime (4 ^ a) (3 ^ b) :=
    ((by decide : Nat.Coprime 4 3).pow_left a).pow_right b
  rw [hnat, Nat.coprime_self] at hcop
  rcases ha with ha0 | hb0
  · have : 1 < 4 ^ a := one_lt_pow₀ (by norm_num) (by omega)
    omega
  · have : 1 < 3 ^ b := one_lt_pow₀ (by norm_num) (by omega)
    omega

open Classical in
lemma E_ind_decomp {t : ℝ} {N : ℕ} (ht1 : 1 ≤ t) (ht4 : t < (4 : ℝ) ^ (N + 1))
    (ht3 : t < (3 : ℝ) ^ (N + 1)) :
    (if t ∈ E then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        ((if 2 * (4 : ℝ) ^ j ≤ t then (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ t then (if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0) else 0)) +
      ∑ b ∈ Finset.range (N + 1),
        ((if 2 * (3 : ℝ) ^ b ≤ t then (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ t then (if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0) else 0)) -
      (if 2 ≤ t then 1 else 0) := by
  classical
  have hmul : (if t ∈ E then (1 : ℝ) else 0) =
      (if t ∈ E4 then (1 : ℝ) else 0) * (if t ∈ E3 then (1 : ℝ) else 0) := by
    by_cases h4 : t ∈ E4 <;> by_cases h3 : t ∈ E3 <;> simp [E, h4, h3]
  rw [hmul, E4_ind_eq ht1 ht4, E3_ind_eq ht1 ht3, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j b : ℕ,
      ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) *
      ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) =
      (if 2 * (4 : ℝ) ^ j ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) -
      (if (4 : ℝ) ^ (j + 1) ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          1 else 0) else 0) +
      (if 2 * (3 : ℝ) ^ b ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          1 else 0) else 0) -
      (if (3 : ℝ) ^ (b + 1) ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          1 else 0) else 0) -
      (if 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ∧ 2 * (4 : ℝ) ^ j ≤ t then 1 else 0) := by
    intro j b
    have huv : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    have hwz : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    have hvz : (4 : ℝ) ^ (j + 1) ≠ (3 : ℝ) ^ (b + 1) := pow4_ne_pow3 (j + 1) (b + 1) (by omega)
    have huz : 2 * (4 : ℝ) ^ j ≠ (3 : ℝ) ^ (b + 1) := by
      intro h
      have hnat : 2 * 4 ^ j = 3 ^ (b + 1) := by exact_mod_cast h
      have h2 : 2 ∣ 3 ^ (b + 1) := ⟨4 ^ j, by linarith⟩
      have hcop : Nat.Coprime 2 (3 ^ (b + 1)) := (by decide : Nat.Coprime 2 3).pow_right _
      have hd := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hcop] at hd
      omega
    have hvw : (4 : ℝ) ^ (j + 1) ≠ 2 * (3 : ℝ) ^ b := by
      intro h
      have hnat : 4 ^ (j + 1) = 2 * 3 ^ b := by exact_mod_cast h
      have h4 : 4 ∣ 2 * 3 ^ b := ⟨4 ^ j, by rw [pow_succ'] at hnat; linarith⟩
      have h2 : 2 ∣ 3 ^ b := by
        rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hcop : Nat.Coprime 2 (3 ^ b) := (by decide : Nat.Coprime 2 3).pow_right _
      have hd := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hcop] at hd
      omega
    have hprod : ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) *
        ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) =
        if 2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1) ∧
          2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1) then 1 else 0 := by
      simp_rw [ite_and]
      split_ifs <;> linarith
    rw [hprod, indicator_inter_intervals huv hwz hvz huz hvw]
  simp_rw [hterm]
  -- Now pull the sums apart and collapse `b` and `j` sums
  have hE3_2 : ∀ j : ℕ, 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (N + 1) →
      (∑ b ∈ Finset.range (N + 1),
        if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) = if 2 * (4 : ℝ) ^ j ∈ E3 then 1 else 0 := by
    intro j hjN
    have h := E3_ind_eq (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ 2 * (4 : ℝ) ^ j then 1 else 0) =
        if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b +
            1) then 1 else 0 := by
      intro b
      have : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE3_4 : ∀ j : ℕ, (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (N + 1) →
      (∑ b ∈ Finset.range (N + 1),
        if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) = if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0 := by
    intro j hjN
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have h := E3_ind_eq (by linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ (4 : ℝ) ^ (j + 1) then 1 else 0) =
        if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b +
            1) then 1 else 0 := by
      intro b
      have : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE4_2 : ∀ b : ℕ, 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (N + 1) →
      (∑ j ∈ Finset.range (N + 1),
        if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) = if 2 * (3 : ℝ) ^ b ∈ E4 then 1 else 0 := by
    intro b hbN
    have h := E4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ 2 * (3 : ℝ) ^ b then 1 else 0) =
        if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j +
            1) then 1 else 0 := by
      intro j
      have : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE4_3 : ∀ b : ℕ, (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (N + 1) →
      (∑ j ∈ Finset.range (N + 1),
        if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) = if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0 := by
    intro b hbN
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
    have h := E4_ind_eq (by linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ (b + 1) then 1 else 0) =
        if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j +
            1) then 1 else 0 := by
      intro j
      have : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hdiag : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ∧ 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) =
      if 2 ≤ t then 1 else 0 := by
    have heq0 : ∀ j b : ℕ, 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ↔ j = 0 ∧ b = 0 := by
      intro j b
      constructor
      · intro h
        have h43 : (4 : ℝ) ^ j = (3 : ℝ) ^ b := by linarith
        by_contra hne
        have hne' : 0 < j ∨ 0 < b := by omega
        exact pow4_ne_pow3 j b hne' h43
      · rintro ⟨rfl, rfl⟩; norm_num
    simp_rw [heq0]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [hb0]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
    · intro j _ hj0
      apply Finset.sum_eq_zero
      intro b _
      simp [hj0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hdiag]
  have hS1 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (4 : ℝ) ^ j ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        (if 2 * (4 : ℝ) ^ j ≤ t then (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 2 * (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]
      exact hE3_2 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS2 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if (4 : ℝ) ^ (j + 1) ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        (if (4 : ℝ) ^ (j + 1) ≤ t then (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (4 : ℝ) ^ (j + 1) ≤ t
    · simp only [hj, ↓reduceIte]
      exact hE3_4 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS3 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (3 : ℝ) ^ b ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range (N + 1),
        (if 2 * (3 : ℝ) ^ b ≤ t then (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : 2 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]
      exact hE4_2 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS4 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if (3 : ℝ) ^ (b + 1) ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range (N + 1),
        (if (3 : ℝ) ^ (b + 1) ≤ t then (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (3 : ℝ) ^ (b + 1) ≤ t
    · simp only [hb, ↓reduceIte]
      exact hE4_3 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  rw [hS1, hS2, hS3, hS4]
  ring

open Classical in
lemma B_ind_decomp {t : ℝ} {N : ℕ} (ht1 : 1 ≤ t) (ht4 : t < (4 : ℝ) ^ N)
    (ht3 : t < 10 * (3 : ℝ) ^ N) :
    (if t ∈ B then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range N,
        ((if 10 * (3 : ℝ) ^ b ≤ t then (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ t then (if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0) else 0)) +
      ∑ j ∈ Finset.range N,
        ((if (4 : ℝ) ^ j ≤ t then (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ t then (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0) else 0))
              := by
  classical
  have hmul : (if t ∈ B then (1 : ℝ) else 0) =
      (if t ∈ B3 then (1 : ℝ) else 0) * (if t ∈ B4 then (1 : ℝ) else 0) := by
    by_cases h3 : t ∈ B3 <;> by_cases h4 : t ∈ B4 <;> simp [B, h3, h4]
  rw [hmul, B3_ind_eq ht1 ht3, B4_ind_eq ht1 ht4, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hne_10_4 : ∀ b j : ℕ, 10 * (3 : ℝ) ^ b ≠ (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 10 * 3 ^ b = 4 ^ j := by exact_mod_cast h
    have h5 : 5 ∣ 4 ^ j := ⟨2 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 5 (4 ^ j) := (by decide : Nat.Coprime 5 4).pow_right j
    have hd := Nat.dvd_gcd (dvd_refl 5) h5
    rw [hcop] at hd
    omega
  have hne_10_54 : ∀ b j : ℕ, 10 * (3 : ℝ) ^ b ≠ 5 / 4 * (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 40 * 3 ^ b = 5 * 4 ^ j := by
      have : 40 * (3 : ℝ) ^ b = 5 * (4 : ℝ) ^ j := by linarith
      exact_mod_cast this
    have h8 : 8 * 3 ^ b = 4 ^ j := by omega
    by_cases hj : j ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
        omega
      · have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
        omega
    · have h3 : 3 ^ b = 2 ^ (2 * j - 3) := by
        have h2j : 4 ^ j = 2 ^ (2 * j) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have h23 : 8 * 2 ^ (2 * j - 3) = 2 ^ (2 * j) := by
          calc 8 * 2 ^ (2 * j - 3) = 2 ^ 3 * 2 ^ (2 * j - 3) := by norm_num
            _ = 2 ^ (3 + (2 * j - 3)) := by rw [← pow_add]
            _ = 2 ^ (2 * j) := by congr 1; omega
        omega
      have hcop : Nat.Coprime (3 ^ b) (2 ^ (2 * j - 3)) :=
        ((by decide : Nat.Coprime 3 2).pow_left b).pow_right _
      rw [← h3, Nat.coprime_self] at hcop
      have h1 : 1 < 2 ^ (2 * j - 3) := one_lt_pow₀ (by norm_num) (by omega)
      omega
  have hne_12_4 : ∀ b j : ℕ, 12 * (3 : ℝ) ^ b ≠ (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 12 * 3 ^ b = 4 ^ j := by exact_mod_cast h
    have h3 : 3 ∣ 4 ^ j := ⟨4 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 3 (4 ^ j) := (by decide : Nat.Coprime 3 4).pow_right j
    have hd := Nat.dvd_gcd (dvd_refl 3) h3
    rw [hcop] at hd
    omega
  have hne_12_54 : ∀ b j : ℕ, 12 * (3 : ℝ) ^ b ≠ 5 / 4 * (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 48 * 3 ^ b = 5 * 4 ^ j := by
      have : 48 * (3 : ℝ) ^ b = 5 * (4 : ℝ) ^ j := by linarith
      exact_mod_cast this
    have h3 : 3 ∣ 5 * 4 ^ j := ⟨16 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 3 (5 * 4 ^ j) :=
      (by decide : Nat.Coprime 3 5).mul_right ((by decide : Nat.Coprime 3 4).pow_right j)
    have hd := Nat.dvd_gcd (dvd_refl 3) h3
    rw [hcop] at hd
    omega
  have hterm : ∀ b j : ℕ,
      ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) *
      ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) =
      (if 10 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) -
      (if 12 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          1 else 0) else 0) +
      (if (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0) else 0) -
      (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0) else 0) := by
    intro b j
    have huv : 10 * (3 : ℝ) ^ b < 12 * (3 : ℝ) ^ b := by
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    have hwz : (4 : ℝ) ^ j < 5 / 4 * (4 : ℝ) ^ j := by
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    have hprod : ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) *
        ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) =
        if 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b ∧
          (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      simp_rw [ite_and]
      split_ifs <;> linarith
    have h_ii := indicator_inter_intervals (t := t) huv hwz (hne_12_54 b j) (hne_10_54 b j)
      (hne_12_4 b j)
    have h0 : (if 10 * (3 : ℝ) ^ b = (4 : ℝ) ^ j ∧ 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) =
        0 := by
      simp [hne_10_4 b j]
    rw [hprod, h_ii, h0, sub_zero]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hB4_10 : ∀ b : ℕ, 10 * (3 : ℝ) ^ b < (4 : ℝ) ^ N →
      (∑ j ∈ Finset.range N,
        if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) = if 10 * (3 : ℝ) ^ b ∈ B4 then 1 else 0 := by
    intro b hbN
    have h := B4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b then 1 else 0) =
        if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧
            10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      intro j
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB4_12 : ∀ b : ℕ, 12 * (3 : ℝ) ^ b < (4 : ℝ) ^ N →
      (∑ j ∈ Finset.range N,
        if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) = if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0 := by
    intro b hbN
    have h := B4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b then 1 else 0) =
        if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧
            12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      intro j
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB3_4 : ∀ j : ℕ, (4 : ℝ) ^ j < 10 * (3 : ℝ) ^ N →
      (∑ b ∈ Finset.range N,
        if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) = if (4 : ℝ) ^ j ∈ B3 then 1 else 0 := by
    intro j hjN
    have h := B3_ind_eq (one_le_pow₀ (by norm_num)) hjN
    have hterm' : ∀ b : ℕ,
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j then 1 else 0) =
        if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then 1 else 0 := by
      intro b
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB3_54 : ∀ j : ℕ, 5 / 4 * (4 : ℝ) ^ j < 10 * (3 : ℝ) ^ N →
      (∑ b ∈ Finset.range N,
        if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) = if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0 := by
    intro j hjN
    have h := B3_ind_eq (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j then 1 else 0) =
        if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0 := by
      intro b
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hS1 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 10 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range N,
        (if 10 * (3 : ℝ) ^ b ≤ t then (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : 10 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]; exact hB4_10 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS2 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 12 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range N,
        (if 12 * (3 : ℝ) ^ b ≤ t then (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : 12 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]; exact hB4_12 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS3 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range N,
        (if (4 : ℝ) ^ j ≤ t then (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]; exact hB3_4 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS4 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range N,
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : 5 / 4 * (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]; exact hB3_54 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  rw [hS1, hS2, hS3, hS4]
  ring

lemma tendsto_tsum_N6_series {a : ℕ → ℝ} {r : ℝ} (hr1 : 1 < r) (ha_bdd : ∀ k, |a k| ≤ 1)
    {x0 : ℝ} (hx0 : 0 < x0) :
    Filter.Tendsto
      (fun n : ℕ => ∑' k : ℕ, a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n)
      Filter.atTop (nhds (∑' k : ℕ, a k / (3 * (x0 * r ^ k)))) := by
  have hsum : Summable (fun k : ℕ => (x0⁻¹) * (r⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left _
  have hlim : ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ => a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n)
      Filter.atTop (nhds (a k / (3 * (x0 * r ^ k)))) := by
    intro k
    have hx : 0 < x0 * r ^ k := by positivity
    have h := (tendsto_N6_div hx).const_mul (a k)
    convert h using 2 <;> ring
  have hbound : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ k : ℕ,
      ‖a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n‖ ≤ x0⁻¹ * (r⁻¹) ^ k := by
    refine Filter.eventually_atTop.mpr ⟨1, fun (n : ℕ) hn k => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hxk : 0 < x0 * r ^ k := by positivity
    have hN6_nn : (0 : ℝ) ≤ N6 ((n : ℝ) / (x0 * r ^ k)) := Nat.cast_nonneg _
    have hN6_le := N6_le_self (div_nonneg hn0.le hxk.le)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn0, abs_of_nonneg hN6_nn]
    calc |a k| * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n
        ≤ 1 * ((n : ℝ) / (x0 * r ^ k)) / n := by
          gcongr; exact ha_bdd k
      _ = x0⁻¹ * (r⁻¹) ^ k := by rw [inv_pow]; field_simp
  exact tendsto_tsum_of_dominated_convergence hsum hlim hbound

/-- **Theorem 1.2**: `U(n) / n → c` where `180 * c = 32 + Σ_4 + Σ_3`. -/
theorem theorem_1_2 :
    Filter.Tendsto (fun n : ℕ => (U n : ℝ) / n) Filter.atTop (nhds c) := by
  classical
  have h_U_decomp : ∀ n : ℕ, 1 ≤ n →
      (U n : ℝ) / n =
        (N6 n : ℝ) / n +
        (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
          (⌊Real.logb 4 ((n : ℝ) / m)⌋₊ : ℝ)) / n +
        (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
          (⌊Real.logb 3 ((n : ℝ) / m)⌋₊ : ℝ)) / n +
        (∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (N6 ((n : ℝ) / 2) : ℝ) / n -
        (∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n) +
        (∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n) := by
    intro n hn
    let M := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
    have hU_R : (U n : ℝ) = ∑ m ∈ M, ((R ((n : ℝ) / m) : ℝ) -
        (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0)) := by
      unfold U
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
      have hR1 : 1 ≤ R ((n : ℝ) / m) := by
        unfold R; rw [ite_eq_right (not_lt_of_ge hnm1)]; omega
      split_ifs <;> simp [Nat.cast_sub (by omega : _ ≤ R ((n : ℝ) / m))]
    have hR_m : ∀ m ∈ M, (R ((n : ℝ) / m) : ℝ) = 1 +
        (⌊Real.logb 4 ((n : ℝ) / m)⌋₊ : ℝ) + (⌊Real.logb 3 ((n : ℝ) / m)⌋₊ : ℝ) +
        (if (n : ℝ) / m ∈ E then 1 else 0) := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
      unfold R
      rw [ite_eq_right (not_lt_of_ge hnm1)]
      push_cast
      norm_cast
    have hE_sum : (∑ m ∈ M, (if (n : ℝ) / m ∈ E then (1 : ℝ) else 0)) / n =
        (∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (N6 ((n : ℝ) / 2) : ℝ) / n := by
      have hn4 : (n : ℝ) < (4 : ℝ) ^ (n + 1) := by
        have : n < 4 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hn3 : (n : ℝ) < (3 : ℝ) ^ (n + 1) := by
        have : n < 3 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hEm : ∀ m ∈ M, (if (n : ℝ) / m ∈ E then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range (n + 1),
            ((if 2 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) -
             (if (4 : ℝ) ^ (j + 1) ≤ (n : ℝ) / m then
              (if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0) else 0)) +
          ∑ b ∈ Finset.range (n + 1),
            ((if 2 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) -
             (if (3 : ℝ) ^ (b + 1) ≤ (n : ℝ) / m then
              (if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0) else 0)) -
          (if 2 ≤ (n : ℝ) / m then 1 else 0) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
          rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
        have hle_n : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        exact E_ind_decomp hnm1 (lt_of_le_of_lt hle_n hn4) (lt_of_le_of_lt hle_n hn3)
      rw [Finset.sum_congr rfl hEm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [Finset.sum_comm (s := M)]
      have hswap1 : ∀ j : ℕ, (∑ m ∈ M, if 2 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) =
          (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap2 : ∀ j : ℕ, (∑ m ∈ M, if (4 : ℝ) ^ (j + 1) ≤ (n : ℝ) / m then
          (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) else 0) =
          (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have heq : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [heq]
        exact sum_filter_const_le_div
          (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) _
      have hswap3 : ∀ b : ℕ, (∑ m ∈ M, if 2 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) =
          (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap4 : ∀ b : ℕ, (∑ m ∈ M, if (3 : ℝ) ^ (b + 1) ≤ (n : ℝ) / m then
          (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) else 0) =
          (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have heq : (3 : ℝ) ^ (b + 1) = 3 * (3 : ℝ) ^ b := by rw [pow_succ]; ring
        rw [heq]
        exact sum_filter_const_le_div
          (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) _
      have hswap5 : ∑ m ∈ M, (if 2 ≤ (n : ℝ) / m then (1 : ℝ) else 0) = (N6 ((n : ℝ) / 2) : ℝ) := by
        simpa using sum_filter_const_le_div (by norm_num : (1 : ℝ) ≤ 2) 1
      simp_rw [hswap1, hswap2, hswap3, hswap4, hswap5]
      have htsum1 : ∑ j ∈ Finset.range (n + 1), (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (2 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum2 : ∑ j ∈ Finset.range (n + 1), (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (4 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum3 : ∑ b ∈ Finset.range (n + 1), (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (2 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum4 : ∑ b ∈ Finset.range (n + 1), (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (3 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      simp only [sub_div, add_div, Finset.sum_div]
      rw [htsum1, htsum2, htsum3, htsum4]
      ring
    have hB_sum : (∑ m ∈ M, (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0)) / n =
        (∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n) +
        (∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n) := by
      have hn4 : (n : ℝ) < (4 : ℝ) ^ (n + 1) := by
        have : n < 4 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hn3 : (n : ℝ) < 10 * (3 : ℝ) ^ (n + 1) := by
        have : n < 3 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        have : (n : ℝ) < (3 : ℝ) ^ (n + 1) := by exact_mod_cast this
        linarith
      have hBm : ∀ m ∈ M, (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0) =
          ∑ b ∈ Finset.range (n + 1),
            ((if 10 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) -
             (if 12 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0) else 0)) +
          ∑ j ∈ Finset.range (n + 1),
            ((if (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) -
             (if 5 / 4 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0) else 0)) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
          rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
        have hle_n : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        exact B_ind_decomp hnm1 (lt_of_le_of_lt hle_n hn4) (lt_of_le_of_lt hle_n hn3)
      rw [Finset.sum_congr rfl hBm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [Finset.sum_comm (s := M)]
      have hswap1 : ∀ b : ℕ, (∑ m ∈ M, if 10 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) =
          (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap2 : ∀ b : ℕ, (∑ m ∈ M, if 12 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) =
          (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap3 : ∀ j : ℕ, (∑ m ∈ M, if (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) =
          (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j; rw [one_mul]; exact sum_filter_const_le_div (one_le_pow₀ (by norm_num)) _
      have hswap4 : ∀ j : ℕ, (∑ m ∈ M, if 5 / 4 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) =
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      simp_rw [hswap1, hswap2, hswap3, hswap4]
      have htsum1 : ∑ b ∈ Finset.range (n + 1), (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (10 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum2 : ∑ b ∈ Finset.range (n + 1), (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (12 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum3 : ∑ j ∈ Finset.range (n + 1), (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (1 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum4 : ∑ j ∈ Finset.range (n + 1), (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (5 / 4 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      simp only [sub_div, add_div, Finset.sum_div]
      rw [htsum1, htsum2, htsum3, htsum4]
      ring
    have hM_card : (∑ m ∈ M, (1 : ℝ)) / n = (N6 n : ℝ) / n := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : M.card = N6 n := by
        unfold N6 M
        have : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
        rw [this]
      rw [this]
    rw [hU_R, Finset.sum_sub_distrib, Finset.sum_congr rfl hR_m]
    simp_rw [Finset.sum_add_distrib]
    rw [sub_div, add_div, add_div, add_div, hM_card, hE_sum, hB_sum]
    ring
  -- Now take limits of each of the 12 terms
  have ht1 := tendsto_N6_div (by norm_num : (0 : ℝ) < 1)
  simp only [div_one, mul_one] at ht1
  have ht2 := tendsto_sum_floor_logb_div (by norm_num : 1 < 4)
  have ht3 := tendsto_sum_floor_logb_div (by norm_num : 1 < 3)
  have ht4 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 2)
  have ht5 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 4)
  have ht6 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 2)
  have ht7 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 3)
  have ht8 := tendsto_N6_div (by norm_num : (0 : ℝ) < 2)
  have ht9 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 10)
  have ht10 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 12)
  have ht11 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 1)
  have ht12 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 5 / 4)
  have hcomb := (((((((((((ht1.add ht2).add ht3).add ht4).sub ht5).add ht6).sub ht7).sub ht8).sub
    ht9).add ht10).sub ht11).add ht12)
  have heq_lim : 1 / 3 + 1 / (3 * ((4 : ℝ) - 1)) + 1 / (3 * ((3 : ℝ) - 1)) +
      (∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (4 : ℝ) ^ (k + 1) ∈ E3 then (1 : ℝ) else 0) / (3 * (4 * (4 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) / (3 * (3 * (3 : ℝ) ^ k))) -
      1 / (3 * 2) -
      (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) /
        (3 * (5 / 4 * (4 : ℝ) ^ k))) = c := by
    have h4_shift : (∑' k : ℕ, (if (4 : ℝ) ^ (k + 1) ∈ E3 then (1 : ℝ) else 0) /
        (3 * (4 * (4 : ℝ) ^ k))) =
        ∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k) := by
      have hs : Summable (fun k : ℕ =>
          (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      simp_rw [← pow_succ']
      rw [Summable.tsum_eq_zero_add hs]
      have h1_not_E3 : (4 : ℝ) ^ 0 ∉ E3 := by
        rintro ⟨_, ⟨b, rfl⟩, hb1, _⟩
        have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        norm_num at hb1; linarith
      simp only [h1_not_E3, ↓reduceIte, zero_div, zero_add]
    have h3_shift : (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) /
        (3 * (3 * (3 : ℝ) ^ k))) =
        ∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k) := by
      have hs : Summable (fun k : ℕ =>
          (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      have h_eq : (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) /
          (3 * (3 * (3 : ℝ) ^ k))) =
          ∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ (k + 1)) := by
        congr 1; ext k; rw [pow_succ']
      rw [h_eq, Summable.tsum_eq_zero_add hs]
      have h1_not_E4 : (3 : ℝ) ^ 0 ∉ E4 := by
        rintro ⟨_, ⟨j, rfl⟩, hj1, _⟩
        have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        norm_num at hj1; linarith
      simp only [h1_not_E4, ↓reduceIte, zero_div, zero_add]
    have h54_shift : (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) /
        (3 * (5 / 4 * (4 : ℝ) ^ k))) =
        (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) - 4 / 15 := by
      have hs1 : Summable (fun k : ℕ =>
          (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      have hs2 : Summable (fun k : ℕ =>
          (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
            then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      rw [Summable.tsum_eq_zero_add hs1, Summable.tsum_eq_zero_add hs2]
      have h0_not_B3 : 5 / 4 * (4 : ℝ) ^ 0 ∉ B3 := by
        rintro ⟨_, ⟨b, rfl⟩, hb1, _⟩
        have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        norm_num at hb1; linarith
      have hm0 : mantissa 3 ((4 : ℝ) ^ 0) = 1 := by
        unfold mantissa; norm_num [Real.logb_one]
      have htail : (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ (k + 1) ∈ B3 then (1 : ℝ) else 0) /
          (3 * (5 / 4 * (4 : ℝ) ^ (k + 1)))) =
          ∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ (k + 1)) < 16 / 15 ∨
            8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ (k + 1)) then (1 : ℝ) else 0) /
            (3 * (5 / 4 * (4 : ℝ) ^ (k + 1))) := by
        apply tsum_congr; intro k
        simp only [mem_B3_five_fourths_pow4 (by omega : 1 ≤ k + 1)]
      rw [htail]
      simp only [h0_not_B3, ↓reduceIte, zero_div, zero_add, hm0]
      simp only [pow_zero, mul_one]
      have h16 : (1 : ℝ) < 16 / 15 ∨ 8 / 3 ≤ (1 : ℝ) := Or.inl (by norm_num)
      simp only [h16, ↓reduceIte]
      ring
    rw [h4_shift, h3_shift, h54_shift]
    -- Multiply both sides by 180 and match `φ` and `ψ`
    apply mul_left_cancel₀ (by norm_num : (180 : ℝ) ≠ 0)
    rw [c_formula]
    have h4_sum1 : Summable (fun k : ℕ =>
        (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum2 : Summable (fun k : ℕ =>
        (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum3 : Summable (fun k : ℕ =>
        (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum4 : Summable (fun k : ℕ =>
        (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum1 : Summable (fun k : ℕ =>
        (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum2 : Summable (fun k : ℕ =>
        (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum3 : Summable (fun k : ℕ =>
        (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum4 : Summable (fun k : ℕ =>
        (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have hS4 : 180 * ((∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) /
          (3 * (2 * (4 : ℝ) ^ k))) -
        (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) -
        (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
        (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k)))) =
        ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) := by
      rw [mul_add, mul_sub, mul_sub, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← tsum_mul_left]
      rw [← (h4_sum1.mul_left 180).tsum_sub (h4_sum2.mul_left 180)]
      rw [← ((h4_sum1.mul_left 180).sub (h4_sum2.mul_left 180)).tsum_sub (h4_sum3.mul_left 180)]
      rw [← (((h4_sum1.mul_left 180).sub (h4_sum2.mul_left 180)).sub
        (h4_sum3.mul_left 180)).tsum_add (h4_sum4.mul_left 180)]
      apply tsum_congr; intro k
      rw [mem_E3_two_pow4 k, mem_E3_pow4 k, mem_B3_pow4 k]
      unfold φ
      rw [zpow_neg, zpow_natCast]
      field_simp; ring
    have hS3 : 180 * ((∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) /
          (3 * (2 * (3 : ℝ) ^ k))) -
        (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
        (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
        (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
          (3 * (12 * (3 : ℝ) ^ k)))) =
        ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
      rw [mul_add, mul_sub, mul_sub, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← tsum_mul_left]
      rw [← (h3_sum1.mul_left 180).tsum_sub (h3_sum2.mul_left 180)]
      rw [← ((h3_sum1.mul_left 180).sub (h3_sum2.mul_left 180)).tsum_sub (h3_sum3.mul_left 180)]
      rw [← (((h3_sum1.mul_left 180).sub (h3_sum2.mul_left 180)).sub
        (h3_sum3.mul_left 180)).tsum_add (h3_sum4.mul_left 180)]
      apply tsum_congr; intro k
      rw [mem_E4_two_pow3 k, mem_E4_pow3 k, mem_B4_ten_pow3 k, mem_B4_twelve_pow3 k]
      unfold ψ
      rw [zpow_neg, zpow_natCast]
      field_simp; ring
    calc 180 * (1 / 3 + 1 / (3 * ((4 : ℝ) - 1)) + 1 / (3 * ((3 : ℝ) - 1)) +
          (∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) +
          (∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
          1 / (3 * 2) -
          (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
          (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
          ((∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
            then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) - 4 / 15))
        = 32 + 180 * ((∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) /
              (3 * (2 * (4 : ℝ) ^ k))) -
            (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) -
            (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
            (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨
              8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k) then (1 : ℝ) else 0) /
              (3 * (5 / 4 * (4 : ℝ) ^ k)))) +
          180 * ((∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) /
              (3 * (2 * (3 : ℝ) ^ k))) -
            (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
            (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
              (3 * (10 * (3 : ℝ) ^ k))) +
            (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
              (3 * (12 * (3 : ℝ) ^ k)))) := by ring
      _ = 32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
          ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
          rw [hS4, hS3]
  simp only [Nat.cast_ofNat] at hcomb
  rw [heq_lim] at hcomb
  exact hcomb.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (h_U_decomp n hn).symm⟩)

end Erdos1062Grid

