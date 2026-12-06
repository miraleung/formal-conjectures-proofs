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

/-!
# Upper bound for Erdős Problem 1183 (Part iii)

Proves that for every $\varepsilon > 0$ and all sufficiently large $n$, there exists a
$2$-colouring of $\mathcal{P}(\mathrm{Fin}\ n)$ in which every monochromatic union-closed
family has cardinality strictly less than $(1 + \varepsilon)^n$.

The colouring is the periodic cardinality-band colouring $c_M(A) = \mathrm{decide}(|A| \bmod 2M < M)$.
Any monochromatic union-closed family $\mathcal{F}$ has VC-dimension at most
$\lfloor n / (M - 1) \rfloor + (M - 1)$, and the Sauer–Shelah lemma together with the elementary
binomial estimate $\sum_{i \le d} \binom{n}{i} \le x^{-d}(1 + x)^n$ yields the result.
-/

@[expose] public section

open Filter Topology

namespace Erdos1183Upper

/-- Periodic cardinality-band $2$-colouring with band width `M`. -/
def bandColor (M n : ℕ) (A : Finset (Fin n)) : Bool :=
  decide (A.card % (2 * M) < M)

/-- Helper: `a % (2 * M) = (a / M % 2) * M + a % M`. -/
lemma mod_two_mul_eq (M a : ℕ) (hM : 0 < M) :
    a % (2 * M) = (a / M % 2) * M + a % M := by
  have h1 : a = 2 * M * (a / M / 2) + ((a / M % 2) * M + a % M) := by
    have hdiv1 := Nat.div_add_mod a M
    have hdiv2 := Nat.div_add_mod (a / M) 2
    nlinarith
  have hlt : (a / M % 2) * M + a % M < 2 * M := by
    have hr : a % M < M := Nat.mod_lt a hM
    have hp : a / M % 2 ≤ 1 := by omega
    nlinarith
  conv_lhs => rw [h1]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Two integers differing by at most `M` with the same band colour lie in the same `M`-band. -/
lemma div_eq_of_bandColor_eq {M a b : ℕ} (hM : 0 < M) (hlt : a < b) (hle : b ≤ a + M)
    (hc : decide (a % (2 * M) < M) = decide (b % (2 * M) < M)) :
    a / M = b / M := by
  have hca : a % (2 * M) < M ↔ a / M % 2 = 0 := by
    rw [mod_two_mul_eq M a hM]
    have hr : a % M < M := Nat.mod_lt a hM
    rcases (by omega : a / M % 2 = 0 ∨ a / M % 2 = 1) with h0 | h1
    · simp [h0, hr]
    · simp [h1]
  have hcb : b % (2 * M) < M ↔ b / M % 2 = 0 := by
    rw [mod_two_mul_eq M b hM]
    have hr : b % M < M := Nat.mod_lt b hM
    rcases (by omega : b / M % 2 = 0 ∨ b / M % 2 = 1) with h0 | h1
    · simp [h0, hr]
    · simp [h1]
  have hiff : a % (2 * M) < M ↔ b % (2 * M) < M := by
    simpa [decide_eq_decide] using hc
  have hpar : a / M % 2 = 0 ↔ b / M % 2 = 0 := hca.symm.trans (hiff.trans hcb)
  have hda : a / M * M ≤ a := Nat.div_mul_le_self a M
  have hda' : a < (a / M + 1) * M := by
    have := Nat.div_add_mod a M
    have := Nat.mod_lt a hM
    nlinarith
  have hdb : b / M * M ≤ b := Nat.div_mul_le_self b M
  have hdb' : b < (b / M + 1) * M := by
    have := Nat.div_add_mod b M
    have := Nat.mod_lt b hM
    nlinarith
  have hge : a / M ≤ b / M := Nat.div_le_div_right (le_of_lt hlt)
  have hle' : b / M ≤ a / M + 1 := by
    by_contra hgt
    push Not at hgt
    have : (a / M + 2) * M ≤ b / M * M := Nat.mul_le_mul_right M hgt
    nlinarith
  omega

/-- A `SupClosed` family of `Finset`s is closed under finite unions with a base set. -/
lemma supClosed_union_biUnion_mem {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsup : SupClosed (ℱ : Set (Finset (Fin n))))
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ ℱ)
    {A : Fin n → Finset (Fin n)} {I : Finset (Fin n)}
    (hA : ∀ x ∈ I, A x ∈ ℱ) :
    B₀ ∪ I.biUnion A ∈ ℱ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hB₀
  | @insert x s hx ih =>
    have hmem1 : B₀ ∪ s.biUnion A ∈ ℱ := ih (fun y hy => hA y (Finset.mem_insert_of_mem hy))
    have hmem2 : A x ∈ ℱ := hA x (Finset.mem_insert_self x s)
    have hEq : B₀ ∪ (insert x s).biUnion A = (B₀ ∪ s.biUnion A) ⊔ A x := by
      ext u
      simp [Finset.mem_union, Finset.mem_biUnion, or_comm]
    rw [hEq]
    exact hsup hmem1 hmem2

/-- VC-dimension bound for any monochromatic union-closed family under `bandColor M n`. -/
lemma shattered_card_le {M n : ℕ} (hM : 2 ≤ M) {ℱ : Finset (Finset (Fin n))}
    {col : Bool} (hmono : ∀ A ∈ ℱ, bandColor M n A = col)
    (hsup : SupClosed (ℱ : Set (Finset (Fin n))))
    {X : Finset (Fin n)} (hshat : ℱ.Shatters X) :
    X.card ≤ n / (M - 1) + (M - 1) := by
  classical
  obtain ⟨B₀, hB₀, hXB₀⟩ := hshat (Finset.empty_subset X)
  have hsingle : ∀ x : Fin n, x ∈ X → ∃ A ∈ ℱ, X ∩ A = {x} :=
    fun x hx => hshat.exists_inter_eq_singleton hx
  let A : Fin n → Finset (Fin n) := fun x =>
    if hx : x ∈ X then Classical.choose (hsingle x hx) else ∅
  have hA_mem : ∀ x ∈ X, A x ∈ ℱ := fun x hx => by
    simp only [A, dite_eq_left, hx]
    exact (Classical.choose_spec (hsingle x hx)).1
  have hA_inter : ∀ x ∈ X, X ∩ A x = {x} := fun x hx => by
    simp only [A, dite_eq_left, hx]
    exact (Classical.choose_spec (hsingle x hx)).2
  let D : Fin n → Finset (Fin n) := fun x => (A x \ B₀).erase x
  let B : Finset (Fin n) → Finset (Fin n) := fun I => B₀ ∪ I.biUnion A
  have hB_mem : ∀ I ⊆ X, B I ∈ ℱ := fun I hI =>
    supClosed_union_biUnion_mem hsup hB₀ (fun x hx => hA_mem x (hI hx))
  have hD_disj_X : ∀ x ∈ X, Disjoint (D x) X := by
    intro x hx
    rw [Finset.disjoint_left]
    intro u hu huX
    have hu1 : u ≠ x ∧ u ∈ A x \ B₀ := Finset.mem_erase.mp hu
    have hu2 : u ∈ X ∩ A x := Finset.mem_inter.mpr ⟨huX, (Finset.mem_sdiff.mp hu1.2).1⟩
    rw [hA_inter x hx, Finset.mem_singleton] at hu2
    exact hu1.1 hu2
  have hD_disj_B₀ : ∀ x, Disjoint (D x) B₀ := by
    intro x
    rw [Finset.disjoint_left]
    intro u hu huB₀
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).2 huB₀
  have hB₀_disj_X : Disjoint B₀ X := by
    rw [Finset.disjoint_left]
    intro u huB₀ huX
    have : u ∈ X ∩ B₀ := Finset.mem_inter.mpr ⟨huX, huB₀⟩
    rw [hXB₀] at this
    exact Finset.notMem_empty u this
  have hB_card : ∀ I ⊆ X, (B I).card = B₀.card + I.card + (I.biUnion D).card := by
    intro I hI
    have hEq : B I = (B₀ ∪ I) ∪ I.biUnion D := by
      ext u
      simp only [B, Finset.mem_union, Finset.mem_biUnion, D, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (huB₀ | ⟨x, hxI, huAx⟩)
        · exact Or.inl (Or.inl huB₀)
        · by_cases h1 : u ∈ B₀
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : u = x
            · subst h2; exact Or.inl (Or.inr hxI)
            · exact Or.inr ⟨x, hxI, h2, huAx, h1⟩
      · rintro ((huB₀ | huI) | ⟨x, hxI, _, huAx, _⟩)
        · exact Or.inl huB₀
        · right
          refine ⟨u, huI, ?_⟩
          have : u ∈ X ∩ A u := by rw [hA_inter u (hI huI)]; exact Finset.mem_singleton_self u
          exact (Finset.mem_inter.mp this).2
        · exact Or.inr ⟨x, hxI, huAx⟩
    have hd1 : Disjoint B₀ I := hB₀_disj_X.mono_right hI
    have hd2 : Disjoint (B₀ ∪ I) (I.biUnion D) := by
      rw [Finset.disjoint_right]
      intro u hu huBI
      obtain ⟨x, hxI, hux⟩ := Finset.mem_biUnion.mp hu
      rcases Finset.mem_union.mp huBI with huB₀ | huI
      · exact Finset.disjoint_left.mp (hD_disj_B₀ x) hux huB₀
      · exact Finset.disjoint_left.mp (hD_disj_X x (hI hxI)) hux (hI huI)
    rw [hEq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Choose `J ⊆ X` maximizing `score J = |(J.biUnion D)| - (M - 1) * |J|`.
  let score : Finset (Fin n) → ℤ := fun J =>
    ((J.biUnion D).card : ℤ) - ((M - 1 : ℕ) : ℤ) * (J.card : ℤ)
  have hne : X.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset X⟩
  obtain ⟨J, hJpow, hJmax⟩ := Finset.exists_max_image X.powerset score hne
  have hJX : J ⊆ X := Finset.mem_powerset.mp hJpow
  have hJ_card : J.card ≤ n / (M - 1) := by
    have h0 : score ∅ ≤ score J := hJmax ∅ (Finset.empty_mem_powerset X)
    have h0' : (0 : ℤ) ≤ ((J.biUnion D).card : ℤ) - ((M - 1 : ℕ) : ℤ) * (J.card : ℤ) := by
      simpa [score] using h0
    have hmul : (M - 1) * J.card ≤ (J.biUnion D).card := by omega
    have hle_n : (J.biUnion D).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (J.biUnion D)
    have hM1 : 0 < M - 1 := by omega
    exact (Nat.le_div_iff_mul_le hM1).mpr (by rw [mul_comm]; exact hmul.trans hle_n)
  have hstep_bound : ∀ y ∈ X \ J, (D y \ J.biUnion D).card ≤ M - 1 := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_sdiff.mp hy).1
    have hyJ : y ∉ J := (Finset.mem_sdiff.mp hy).2
    have hins : insert y J ∈ X.powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset hyX hJX)
    have hle := hJmax (insert y J) hins
    have hcard_ins : (insert y J).card = J.card + 1 := Finset.card_insert_of_notMem hyJ
    have hunion : (insert y J).biUnion D = J.biUnion D ∪ (D y \ J.biUnion D) := by
      rw [Finset.biUnion_insert, Finset.union_comm, Finset.union_sdiff_self_eq_union]
    have hcard_u : ((insert y J).biUnion D).card =
        (J.biUnion D).card + (D y \ J.biUnion D).card := by
      rw [hunion, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    simp only [score, hcard_ins, hcard_u] at hle
    push_cast at hle
    have : ((D y \ J.biUnion D).card : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  -- Adding elements of `R = X \ J` one by one never crosses a band gap.
  let R := X \ J
  have hR_ind : ∀ S ⊆ R,
      (B (J ∪ S)).card / M = (B J).card / M ∧ (B J).card + S.card ≤ (B (J ∪ S)).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert y s hy ih =>
      intro hys
      have hyR : y ∈ R := hys (Finset.mem_insert_self y s)
      have hsR : s ⊆ R := (Finset.subset_insert y s).trans hys
      obtain ⟨hdiv_s, hcard_s⟩ := ih hsR
      have hJsX : J ∪ s ⊆ X := Finset.union_subset hJX (hsR.trans Finset.sdiff_subset)
      have hJysX : J ∪ insert y s ⊆ X :=
        Finset.union_subset hJX (hys.trans Finset.sdiff_subset)
      have hyJs : y ∉ J ∪ s := by
        rw [Finset.mem_union]
        exact not_or.mpr ⟨(Finset.mem_sdiff.mp hyR).2, hy⟩
      have hEqU : J ∪ insert y s = insert y (J ∪ s) := by
        ext u; simp [Finset.mem_union, Finset.mem_insert]
      have h1 : (B (J ∪ s)).card = B₀.card + (J ∪ s).card + ((J ∪ s).biUnion D).card :=
        hB_card (J ∪ s) hJsX
      have h2 : (B (J ∪ insert y s)).card =
          B₀.card + (J ∪ insert y s).card + ((J ∪ insert y s).biUnion D).card :=
        hB_card (J ∪ insert y s) hJysX
      have hcard_I : (J ∪ insert y s).card = (J ∪ s).card + 1 := by
        rw [hEqU, Finset.card_insert_of_notMem hyJs]
      have hunion_D : (J ∪ insert y s).biUnion D =
          (J ∪ s).biUnion D ∪ (D y \ (J ∪ s).biUnion D) := by
        rw [hEqU, Finset.biUnion_insert, Finset.union_comm, Finset.union_sdiff_self_eq_union]
      have hcard_D : ((J ∪ insert y s).biUnion D).card =
          ((J ∪ s).biUnion D).card + (D y \ (J ∪ s).biUnion D).card := by
        rw [hunion_D, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have hsub_D : D y \ (J ∪ s).biUnion D ⊆ D y \ J.biUnion D :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.biUnion_subset_biUnion_of_subset_left D
          Finset.subset_union_left)
      have hdiff_le : (D y \ (J ∪ s).biUnion D).card ≤ M - 1 :=
        (Finset.card_le_card hsub_D).trans (hstep_bound y hyR)
      have hlt : (B (J ∪ s)).card < (B (J ∪ insert y s)).card := by omega
      have hle : (B (J ∪ insert y s)).card ≤ (B (J ∪ s)).card + M := by omega
      have hcol : bandColor M n (B (J ∪ s)) = bandColor M n (B (J ∪ insert y s)) := by
        rw [hmono _ (hB_mem _ hJsX), hmono _ (hB_mem _ hJysX)]
      have hdiv_step : (B (J ∪ s)).card / M = (B (J ∪ insert y s)).card / M :=
        div_eq_of_bandColor_eq (by omega) hlt hle hcol
      refine ⟨hdiv_step.symm.trans hdiv_s, ?_⟩
      rw [Finset.card_insert_of_notMem hy]
      omega
  obtain ⟨hdiv_R, hcard_R⟩ := hR_ind R Finset.Subset.rfl
  have hR_le : R.card ≤ M - 1 := by
    have hM0 : 0 < M := by omega
    have h1 := Nat.div_add_mod (B J).card M
    have h2 := Nat.div_add_mod (B (J ∪ R)).card M
    rw [hdiv_R] at h2
    have hmod2 : (B (J ∪ R)).card % M < M := Nat.mod_lt _ hM0
    omega
  have hX_eq : X.card = J.card + R.card := by
    have : J ∪ R = X := Finset.union_sdiff_of_subset hJX
    rw [← this, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  omega

/-- Elementary binomial tail bound: $\sum_{i \le d} \binom{n}{i} \le x^{-d} (1 + x)^n$ for
$0 < x \le 1$. -/
lemma sum_choose_le_inv_pow_mul {n d : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (∑ i ∈ Finset.Iic d, (n.choose i : ℝ)) ≤ (x ^ d)⁻¹ * (1 + x) ^ n := by
  have hxd : 0 < x ^ d := pow_pos hx0 d
  rw [inv_mul_eq_div, le_div_iff₀ hxd, mul_comm, Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.Iic d, x ^ d * (n.choose i : ℝ) ≤
      ∑ i ∈ Finset.Iic d, x ^ i * (n.choose i : ℝ) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hid : i ≤ d := Finset.mem_Iic.mp hi
    have hpow : x ^ d ≤ x ^ i := pow_le_pow_of_le_one hx0.le hx1 hid
    exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
  refine h1.trans ?_
  have h2 : ∑ i ∈ Finset.Iic d, x ^ i * (n.choose i : ℝ) =
      ∑ i ∈ (Finset.range (n + 1)).filter (· ≤ d), x ^ i * (n.choose i : ℝ) := by
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl).symm
    · intro i hi
      exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_filter, Finset.mem_range,
        not_and] at hi
      have hgt : n < i := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [h2]
  have h3 : ∑ i ∈ (Finset.range (n + 1)).filter (· ≤ d), x ^ i * (n.choose i : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i * (n.choose i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => mul_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _)
  refine h3.trans ?_
  have hbin := add_pow x 1 n
  simp only [one_pow, mul_one, add_comm x 1] at hbin
  rw [hbin]

/-- Explicit exponential upper bound for any monochromatic union-closed family under
`bandColor M n`. -/
lemma card_le_of_bandColor {M n : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {ℱ : Finset (Finset (Fin n))} {col : Bool}
    (hmono : ∀ A ∈ ℱ, bandColor M n A = col)
    (hsup : SupClosed (ℱ : Set (Finset (Fin n)))) :
    (ℱ.card : ℝ) ≤
      (x ^ (M - 1))⁻¹ * (x ^ (-(1 : ℝ) / ((M - 1 : ℕ) : ℝ)) * (1 + x)) ^ n := by
  let d := n / (M - 1) + (M - 1)
  have hvc : ℱ.vcDim ≤ d := by
    unfold Finset.vcDim
    refine Finset.sup_le fun X hX => ?_
    exact shattered_card_le hM hmono hsup (Finset.mem_shatterer.mp hX)
  have hcard : ℱ.card ≤ ∑ i ∈ Finset.Iic d, n.choose i := by
    calc ℱ.card ≤ ℱ.shatterer.card := Finset.card_le_card_shatterer ℱ
      _ ≤ ∑ i ∈ Finset.Iic ℱ.vcDim, (Fintype.card (Fin n)).choose i :=
        Finset.card_shatterer_le_sum_vcDim
      _ = ∑ i ∈ Finset.Iic ℱ.vcDim, n.choose i := by simp
      _ ≤ ∑ i ∈ Finset.Iic d, n.choose i :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
  have hreal : (ℱ.card : ℝ) ≤ (x ^ d)⁻¹ * (1 + x) ^ n := by
    calc (ℱ.card : ℝ) ≤ ((∑ i ∈ Finset.Iic d, n.choose i : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ∑ i ∈ Finset.Iic d, (n.choose i : ℝ) := by push_cast; rfl
      _ ≤ (x ^ d)⁻¹ * (1 + x) ^ n := sum_choose_le_inv_pow_mul hx0 hx1
  refine hreal.trans ?_
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) n)
  have hd_le : (d : ℝ) ≤ (n : ℝ) / ((M - 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) := by
    have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : ((n / (M - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((M - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hM1]
      exact_mod_cast Nat.div_mul_le_self n (M - 1)
    simp only [d, Nat.cast_add]
    linarith
  have hinv_ge : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hrpow1 : (x ^ d)⁻¹ = x ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have hrpow2 : (x ^ (M - 1))⁻¹ * (x ^ (-(1 : ℝ) / ((M - 1 : ℕ) : ℝ))) ^ n =
      x ^ (-(((n : ℝ) / ((M - 1 : ℕ) : ℝ)) + ((M - 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast x (M - 1), ← Real.rpow_neg hx0.le,
        ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1
    ring
  rw [hrpow1, hrpow2]
  exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)

/-- Main upper bound for `Erdos1183.erdos_1183.parts.iii`: for every $\varepsilon > 0$ and all
sufficiently large $n$, there is a $2$-colouring of $\mathcal{P}(\mathrm{Fin}\ n)$ in which
every monochromatic union-closed family has size $< (1 + \varepsilon)^n$. -/
theorem exists_coloring_card_lt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Finset (Fin n) → Bool,
      ∀ ℱ : Finset (Finset (Fin n)),
        (∃ b : Bool, ∀ A ∈ ℱ, c A = b) →
        SupClosed (ℱ : Set (Finset (Fin n))) →
        (ℱ.card : ℝ) < (1 + ε) ^ n := by
  let x : ℝ := min 1 (ε / 2)
  have hx0 : 0 < x := lt_min zero_lt_one (half_pos hε)
  have hx1 : x ≤ 1 := min_le_left 1 (ε / 2)
  have hxε : 1 + x < 1 + 3 * ε / 4 := by
    have : x ≤ ε / 2 := min_le_right 1 (ε / 2)
    linarith
  -- Choose `K ≥ 1` so that `x ^ (-1 / K) * (1 + x) < 1 + 3 * ε / 4`.
  have htend : Tendsto (fun K : ℕ => x ^ (-(1 : ℝ) / (K : ℝ)) * (1 + x)) atTop (𝓝 (1 + x)) := by
    have h0 : Tendsto (fun K : ℕ => -(1 : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun K : ℕ => x ^ (-(1 : ℝ) / (K : ℝ))) atTop (𝓝 (x ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hx0.ne').tendsto.comp h0
    simpa [Real.rpow_zero] using hpow.mul_const (1 + x)
  have hevK : ∀ᶠ K : ℕ in atTop, x ^ (-(1 : ℝ) / (K : ℝ)) * (1 + x) < 1 + 3 * ε / 4 :=
    htend.eventually (gt_mem_nhds hxε)
  obtain ⟨K, hK1, hKlt⟩ := (eventually_ge_atTop 1 |>.and hevK).exists
  let M : ℕ := K + 1
  have hM : 2 ≤ M := by omega
  let r : ℝ := (1 + 3 * ε / 4) / (1 + ε)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have htend_r : Tendsto (fun n : ℕ => (x ^ K)⁻¹ * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (x ^ K)⁻¹
  have hevn : ∀ᶠ n : ℕ in atTop, (x ^ K)⁻¹ * r ^ n < 1 :=
    htend_r.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hevn] with n hn
  refine ⟨bandColor M n, fun ℱ ⟨b, hb⟩ hsup => ?_⟩
  have hbound := card_le_of_bandColor hM hx0 hx1 hb hsup
  have hMK : M - 1 = K := by omega
  rw [hMK] at hbound
  have hbase_nn : 0 ≤ x ^ (-(1 : ℝ) / (K : ℝ)) * (1 + x) := by positivity
  have hpow_le : (x ^ (-(1 : ℝ) / (K : ℝ)) * (1 + x)) ^ n ≤ (1 + 3 * ε / 4) ^ n :=
    pow_le_pow_left₀ hbase_nn hKlt.le n
  have h1 : (ℱ.card : ℝ) ≤ (x ^ K)⁻¹ * (1 + 3 * ε / 4) ^ n :=
    hbound.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have h2 : (x ^ K)⁻¹ * (1 + 3 * ε / 4) ^ n < (1 + ε) ^ n := by
    have hpos : 0 < (1 + ε) ^ n := by positivity
    rw [← div_lt_one hpos, mul_div_assoc, ← div_pow]
    exact hn
  exact h1.trans_lt h2

end Erdos1183Upper
