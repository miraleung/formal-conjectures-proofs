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
public import Erdos390.PNT
public import Erdos390.Stage4Stride
public import Erdos390.Stage5

/-!
# Stage 4.2 Clipped Top Micro-Shell Peeling (`s_Y = microShell Y`)

This self-contained module peels the single partially-clipped top micro-shell
`s_Y = Erdos390Stage4Stride.microShell ⌊n ^ (13 / 20)⌋₊` with zero remainder and zero perturbation to
Band 1 (`≤ n / Y`) or Band 3 above `k_split + 7`, pairing `Q = (microPrimes s_Y).filter (· ≤ Y)`
against the 5 transition micro-shells `P = ⋃_{j ∈ [k_split + 3, k_split + 7]} microPrimes j` via
`Erdos390Stage5.pair_chunks_with_primes_in_shell`.
-/

@[expose] public section

open Finset Filter Asymptotics Topology Erdos390Stage4Stride

namespace Erdos390Stage4TopPeel

/-! ### Section 1: Public Definitions -/

/-- The clipped top micro-shell primes `Q = (microPrimes (microShell Y)).filter (· ≤ Y)`
for `Y = ⌊n ^ (13 / 20)⌋₊`. -/
noncomputable def topPeelQ (n : ℕ) : Finset ℕ :=
  let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  (microPrimes (microShell Y)).filter (· ≤ Y)

/-- The 5-shell transition partner pool `P = ⋃_{j ∈ [k_split + 3, k_split + 7]} microPrimes j`
where `k_split = microShell (n / Y)`. -/
noncomputable def topPeelP (n : ℕ) : Finset ℕ :=
  let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  let k_split := microShell (n / Y)
  (Finset.Icc (k_split + 3) (k_split + 7)).biUnion microPrimes

/-! ### Section 2: Combinatorial Realization and Factorization Helpers -/

/-- Expand a multiplicity function `d : ℕ → ℕ` supported on `S : Finset ℕ` into an explicit
function `f : Fin (∑ s ∈ S, d s) → ℕ` with exact fibers and product. -/
private lemma exists_fin_multiset_fun (S : Finset ℕ) (d : ℕ → ℕ) :
    ∃ f : Fin (∑ s ∈ S, d s) → ℕ,
      (∀ i, f i ∈ S) ∧
      (∀ x, (Finset.univ.filter (fun i => f i = x)).card = if x ∈ S then d x else 0) ∧
      (∏ i, f i = ∏ s ∈ S, s ^ d s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x => ?_, by simp⟩
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro i; exact i.elim0
  | @insert a s ha ih =>
    obtain ⟨fs, hfs_mem, hfs_card, hfs_prod⟩ := ih
    rw [Finset.sum_insert ha]
    let e : Fin (d a) ⊕ Fin (∑ x ∈ s, d x) ≃ Fin (d a + ∑ x ∈ s, d x) := finSumFinEquiv
    let f : Fin (d a + ∑ x ∈ s, d x) → ℕ := fun i => Sum.elim (fun _ => a) fs (e.symm i)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      cases h : e.symm i with
      | inl j => simp [f, h]
      | inr j => exact Finset.mem_insert_of_mem (by simpa [f, h] using hfs_mem j)
    · intro x
      have hcard_eq :
          (Finset.univ.filter (fun i : Fin (d a + ∑ y ∈ s, d y) => f i = x)).card =
          (Finset.univ.filter (fun j : Fin (d a) => a = x)).card +
          (Finset.univ.filter (fun j : Fin (∑ y ∈ s, d y) => fs j = x)).card := by
        have hbij :
            (Finset.univ.filter (fun i : Fin (d a + ∑ y ∈ s, d y) => f i = x)).card =
            (Finset.univ.filter (fun z : Fin (d a) ⊕ Fin (∑ y ∈ s, d y) =>
              Sum.elim (fun _ => a) fs z = x)).card := by
          refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro i₁ _ i₂ _ h; exact e.symm.injective h
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            refine ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply z⟩
            simpa [f] using hz
        rw [hbij]
        have hunion :
            (Finset.univ.filter (fun z : Fin (d a) ⊕ Fin (∑ y ∈ s, d y) =>
              Sum.elim (fun _ => a) fs z = x)) =
            (Finset.univ.filter (fun j : Fin (d a) => a = x)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter (fun j : Fin (∑ y ∈ s, d y) => fs j = x)).map
              ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext z
          cases z with
          | inl j => by_cases hax : a = x <;> simp [hax]
          | inr j => simp
        have hdisj :
            Disjoint
              ((Finset.univ.filter (fun j : Fin (d a) => a = x)).map ⟨Sum.inl, Sum.inl_injective⟩)
              ((Finset.univ.filter (fun j : Fin (∑ y ∈ s, d y) => fs j = x)).map
                ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, h⟩
          cases h
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      rw [hcard_eq, hfs_card x]
      by_cases hxa : x = a
      · subst hxa
        simp [ha]
      · have hax : a ≠ x := Ne.symm hxa
        simp [hax, hxa]
    · rw [Finset.prod_insert ha, ← hfs_prod, ← Equiv.prod_comp e f, Fintype.prod_sum_type]
      simp [f]

/-- Prime factorization of `∏ s ∈ S, s ^ d s` when all `s ∈ S` are prime. -/
private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime)
    (d : ℕ → ℕ) {r : ℕ} (_hr : r.Prime) :
    (∏ s ∈ S, s ^ d s).factorization r = if r ∈ S then d r else 0 := by
  have hne : ∀ s ∈ S, s ^ d s ≠ 0 := fun s hs => pow_ne_zero _ (hS s hs).ne_zero
  rw [Nat.factorization_prod_apply hne]
  have hterm : ∀ s ∈ S, (s ^ d s).factorization r = if s = r then d s else 0 := by
    intro s hs
    rw [(hS s hs).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hrS : r ∈ S
  · rw [ite_eq_left hrS, Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [hsr]
    · intro h; exact absurd hrS h
  · rw [ite_eq_right hrS]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsr : s ≠ r := fun h => hrS (h ▸ hs)
    simp [hsr]

/-- Balanced degree assignment on a nonempty `P : Finset ℕ` summing to `M`, with every degree in
`{M / P.card, M / P.card + 1}` (and `≤ 1` whenever `M ≤ P.card`). -/
private lemma exists_balanced_degrees {P : Finset ℕ} (hP : 0 < P.card) (M : ℕ) :
    ∃ d_P : ℕ → ℕ,
      (∑ p ∈ P, d_P p = M) ∧
      (∀ p ∈ P, M / P.card ≤ d_P p ∧ d_P p ≤ M / P.card + 1) ∧
      (M ≤ P.card → ∀ p ∈ P, d_P p ≤ 1) := by
  classical
  set q := M / P.card
  set r := M % P.card
  have hr_lt : r < P.card := Nat.mod_lt M hP
  obtain ⟨P₁, hP₁_sub, hP₁_card⟩ := Finset.exists_subset_card_eq hr_lt.le
  refine ⟨fun p => if p ∈ P₁ then q + 1 else q, ?_, ?_, ?_⟩
  · have hsplit : P = P₁ ∪ (P \ P₁) := (Finset.union_sdiff_of_subset hP₁_sub).symm
    have hdisj : Disjoint P₁ (P \ P₁) := Finset.disjoint_sdiff
    have hsum1 : ∑ p ∈ P₁, (if p ∈ P₁ then q + 1 else q) = P₁.card * (q + 1) := by
      rw [Finset.sum_congr rfl (fun p hp => ite_eq_left hp), Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ p ∈ P \ P₁, (if p ∈ P₁ then q + 1 else q) = (P \ P₁).card * q := by
      refine (Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_sdiff.mp hp).2).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
    have hcard_sdiff : (P \ P₁).card = P.card - P₁.card := Finset.card_sdiff_of_subset hP₁_sub
    have hdiv_mod : P.card * q + r = M := Nat.div_add_mod M P.card
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, hsum1, hsum2, hcard_sdiff, hP₁_card]
    have hr_le : r ≤ P.card := hr_lt.le
    zify [hr_le] at hdiv_mod ⊢
    linarith
  · intro p _
    dsimp only
    split_ifs <;> omega
  · intro hMP p _hp
    by_cases hlt : M < P.card
    · have hq0 : q = 0 := Nat.div_eq_of_lt hlt
      dsimp only
      split_ifs <;> omega
    · have heq : M = P.card := by omega
      have hq1 : q = 1 := by rw [show q = M / P.card from rfl, heq, Nat.div_self hP]
      have hr0 : r = 0 := by simp [r, heq]
      have hP₁_empty : P₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hP₁_empty, hq1]

/-- Deterministic bipartite peeling of `Q` against `P`: when every `p ∈ P` is strictly below
every `q ∈ Q`, every `p * q ∈ (n, 2n]`, and `2 * e q + 2 ≤ P.card` for all `q ∈ Q`, there exist
distinct semiprimes `T_top ⊆ (n, 2n]` and balanced degrees `d_P` on `P` realizing `e` on `Q`
exactly. -/
private lemma deterministic_top_peel {n : ℕ} {P Q : Finset ℕ}
    (hP_ne : P.Nonempty)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hQ_prime : ∀ q ∈ Q, q.Prime)
    (hPQ_lt : ∀ p ∈ P, ∀ q ∈ Q, p < q)
    (hPQ_Ioc : ∀ p ∈ P, ∀ q ∈ Q, p * q ∈ Finset.Ioc n (2 * n))
    (e : ℕ → ℕ)
    (he_cap : ∀ q ∈ Q, 2 * e q + 2 ≤ P.card) :
    ∃ (T_top : Finset ℕ) (d_P : ℕ → ℕ),
      T_top ⊆ Finset.Ioc n (2 * n) ∧
      (∀ x ∈ T_top, ∃ p ∈ P, ∃ q ∈ Q, x = p * q) ∧
      (∀ p ∈ P, d_P p ≤ (∑ q ∈ Q, e q) / P.card + 1) ∧
      ((∑ q ∈ Q, e q) = 0 → ∀ p ∈ P, d_P p = 0) ∧
      (∀ r, r.Prime →
        (∏ x ∈ T_top, x).factorization r =
          if r ∈ Q then e r else if r ∈ P then d_P r else 0) := by
  classical
  set M := ∑ q ∈ Q, e q
  by_cases hM0 : M = 0
  · refine ⟨∅, fun _ => 0, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ => Nat.zero_le _, fun _ _ _ => rfl, fun r _ => ?_⟩
    have he0 : ∀ q ∈ Q, e q = 0 := by
      intro q hq
      have := Finset.sum_eq_zero_iff.mp hM0 q hq
      exact this
    simp only [Finset.prod_empty, Nat.factorization_one, Finsupp.zero_apply]
    split_ifs with hrQ hrP
    · exact (he0 r hrQ).symm
    · rfl
    · rfl
  · obtain ⟨d_P, hdP_sum, hdP_bounds, hdP_le1⟩ := exists_balanced_degrees hP_ne.card_pos M
    obtain ⟨A, hA_mem, hA_card, hA_prod⟩ := exists_fin_multiset_fun P d_P
    obtain ⟨B, hB_mem, hB_card, hB_prod⟩ := exists_fin_multiset_fun Q e
    let A' : Fin M → ℕ := fun i => A (i.cast hdP_sum.symm)
    have hA'_mem : ∀ i : Fin M, A' i ∈ P := fun i => hA_mem _
    have hA'_card : ∀ x, (Finset.univ.filter (fun i : Fin M => A' i = x)).card =
        if x ∈ P then d_P x else 0 := fun x => by
      have hbij :
          (Finset.univ.filter (fun i : Fin M => A' i = x)).card =
          (Finset.univ.filter (fun i : Fin (∑ p ∈ P, d_P p) => A i = x)).card := by
        refine Finset.card_bij (fun i _ => i.cast hdP_sum.symm) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.cast hdP_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [A'] using hj⟩,
            by ext; simp⟩
      rw [hbij, hA_card x]
    have hA'_prod : ∏ i : Fin M, A' i = ∏ p ∈ P, p ^ d_P p := by
      rw [← hA_prod]
      refine Finset.prod_bij (fun i _ => i.cast hdP_sum.symm)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun j _ => ⟨j.cast hdP_sum, Finset.mem_univ _, by ext; simp⟩)
        (fun _ _ => rfl)
    set Y₀ : ℕ := P.sup id
    have hA'_smooth : ∀ i : Fin M, ∀ r, r.Prime → r ∣ A' i → r ≤ Y₀ := by
      intro i r hr hrA
      have hpP := hA'_mem i
      have heq : r = A' i := (Nat.prime_dvd_prime_iff_eq hr (hP_prime _ hpP)).mp hrA
      rw [heq]
      exact Finset.le_sup (f := id) hpP
    have hB_gt : ∀ j : Fin M, Y₀ < B j := by
      intro j
      have hqQ := hB_mem j
      obtain ⟨p₀, hp₀, hsup⟩ := Finset.exists_mem_eq_sup P hP_ne id
      change Y₀ = p₀ at hsup
      rw [hsup]
      exact hPQ_lt p₀ hp₀ (B j) hqQ
    have hpair_exists : ∃ σ : Equiv.Perm (Fin M),
        Function.Injective (fun i : Fin M => A' i * B (σ i)) := by
      by_cases hMP : M ≤ P.card
      · refine ⟨Equiv.refl _, fun i j heq => ?_⟩
        dsimp only [Equiv.refl_apply] at heq
        have hBi := hQ_prime _ (hB_mem i)
        have hBj := hQ_prime _ (hB_mem j)
        have hdvd : B i ∣ A' j * B j := by rw [← heq]; exact dvd_mul_left _ _
        have hB_eq : B i = B j := by
          rcases hBi.dvd_mul.mp hdvd with hA | hB
          · have := hA'_smooth j (B i) hBi hA
            have := hB_gt i
            omega
          · exact (Nat.prime_dvd_prime_iff_eq hBi hBj).mp hB
        have hA_eq : A' i = A' j := Nat.eq_of_mul_eq_mul_right hBj.pos (hB_eq ▸ heq)
        have hcard1 : (Finset.univ.filter (fun k : Fin M => A' k = A' i)).card ≤ 1 := by
          rw [hA'_card (A' i), ite_eq_left (hA'_mem i)]
          exact hdP_le1 hMP (A' i) (hA'_mem i)
        have hi_mem : i ∈ Finset.univ.filter (fun k : Fin M => A' k = A' i) := by simp
        have hj_mem : j ∈ Finset.univ.filter (fun k : Fin M => A' k = A' i) := by
          simp [hA_eq.symm]
        exact Finset.card_le_one.mp hcard1 i hi_mem j hj_mem
      · have hq_pos : 1 ≤ M / P.card := Nat.div_pos (by omega) hP_ne.card_pos
        obtain ⟨σ, hinj, _, _, _⟩ := Erdos390Stage5.pair_chunks_with_primes_in_shell A' B
          hA'_smooth (fun j => hQ_prime _ (hB_mem j)) hB_gt
          (fun i j => hPQ_Ioc _ (hA'_mem i) _ (hB_mem j))
          (fun a b => by
            rw [hA'_card a, hB_card b]
            split_ifs with haP hbQ
            · have ha_le : d_P a ≤ M / P.card + 1 := (hdP_bounds a haP).2
              have h2q : M / P.card + 1 ≤ 2 * (M / P.card) := by omega
              have hb_le : 2 * e b + 2 ≤ P.card := he_cap b hbQ
              have hmul_div : (M / P.card) * P.card ≤ M := Nat.div_mul_le_self M P.card
              nlinarith
            · have ha_le : d_P a ≤ M / P.card + 1 := (hdP_bounds a haP).2
              have h2q : M / P.card + 1 ≤ 2 * (M / P.card) := by omega
              have hP2 : 2 ≤ P.card := by
                have hQ_ne : Q.Nonempty := by
                  by_contra hQ0
                  rw [Finset.not_nonempty_iff_eq_empty] at hQ0
                  simp [M, hQ0] at hM0
                obtain ⟨q₀, hq₀⟩ := hQ_ne
                have := he_cap q₀ hq₀
                omega
              have hmul_div : (M / P.card) * P.card ≤ M := Nat.div_mul_le_self M P.card
              nlinarith
            · simp
            · simp)
        exact ⟨σ, hinj⟩
    obtain ⟨σ, hinj⟩ := hpair_exists
    set T_top : Finset ℕ := Finset.univ.image (fun i : Fin M => A' i * B (σ i))
    have hT_prod : ∏ x ∈ T_top, x = (∏ p ∈ P, p ^ d_P p) * (∏ q ∈ Q, q ^ e q) := by
      rw [Finset.prod_image (fun i _ j _ h => hinj h), Finset.prod_mul_distrib,
        Equiv.prod_comp σ B, hA'_prod, hB_prod]
    have hne_P : (∏ p ∈ P, p ^ d_P p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP_prime p hp).ne_zero
    have hne_Q : (∏ q ∈ Q, q ^ e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hQ_prime q hq).ne_zero
    have hPQ_disj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      exact (lt_irrefl x) (hPQ_lt x hxP x hxQ)
    refine ⟨T_top, d_P, ?_, ?_, fun p hp => (hdP_bounds p hp).2,
      fun h0 => absurd h0 hM0, fun r hr => ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hPQ_Ioc _ (hA'_mem i) _ (hB_mem (σ i))
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact ⟨A' i, hA'_mem i, B (σ i), hB_mem (σ i), rfl⟩
    · rw [hT_prod, Nat.factorization_mul hne_P hne_Q, Finsupp.add_apply,
        factorization_prod_prime_pow hP_prime d_P hr,
        factorization_prod_prime_pow hQ_prime e hr]
      by_cases hrQ : r ∈ Q
      · have hrP : r ∉ P := Finset.disjoint_right.mp hPQ_disj hrQ
        simp [hrQ, hrP]
      · simp [hrQ]

/-! ### Section 3: Micro-Shell Prime-Count Identity and Asymptotic Bounds -/

private lemma prime_ne_two_rpow_div_twenty {p m : ℕ} (hp : p.Prime) (hm : 40 ≤ m) :
    (p : ℝ) ≠ (2 : ℝ) ^ ((m : ℝ) / 20) := by
  intro heq
  have hpowR : ((p : ℝ) ^ (20 : ℕ)) = (2 : ℝ) ^ m := by
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpowN : p ^ 20 = 2 ^ m := by exact_mod_cast hpowR
  have hdvd : p ∣ 2 ^ m := by
    rw [← hpowN]
    exact dvd_pow_self p (by decide)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  have hm20 : 20 = m := Nat.pow_right_injective (by decide : 1 < 2) hpowN
  omega

/-- Exact prime-counting formula for a contiguous block of micro-shells `Icc a b` (`40 ≤ a ≤ b`). -/
private lemma biUnion_microPrimes_card_eq_primeCounting_sub {a b : ℕ} (ha : 40 ≤ a) (hab : a ≤ b) :
    ((Finset.Icc a b).biUnion microPrimes).card =
      Nat.primeCounting ⌊(2 : ℝ) ^ (((b : ℝ) + 1) / 20)⌋₊ -
      Nat.primeCounting ⌊(2 : ℝ) ^ ((a : ℝ) / 20)⌋₊ := by
  set lo := ⌊(2 : ℝ) ^ ((a : ℝ) / 20)⌋₊
  set hi := ⌊(2 : ℝ) ^ (((b : ℝ) + 1) / 20)⌋₊
  have hlo_le_hi : lo ≤ hi := by
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have heq_set : (Finset.Icc a b).biUnion microPrimes = (Finset.Ioc lo hi).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_microPrimes_iff, Finset.mem_filter,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨j, ⟨hja, hjb⟩, hp, hsh⟩
      have ⟨h1, h2⟩ := microShell_real_bounds hp.one_lt.le hsh
      have h1a : (2 : ℝ) ^ ((a : ℝ) / 20) ≤ (p : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hja) (by norm_num))) h1
      have hne : (p : ℝ) ≠ (2 : ℝ) ^ ((a : ℝ) / 20) := prime_ne_two_rpow_div_twenty hp ha
      have hlt1 : (2 : ℝ) ^ ((a : ℝ) / 20) < (p : ℝ) := lt_of_le_of_ne h1a hne.symm
      have h2b : (p : ℝ) < (2 : ℝ) ^ (((b : ℝ) + 1) / 20) :=
        lt_of_lt_of_le h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (by linarith [show (j : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hjb])
            (by norm_num)))
      exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hlt1, Nat.le_floor h2b.le⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hgtR : (2 : ℝ) ^ ((a : ℝ) / 20) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp h1
      have h2R : (p : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h2
      have hleR : (p : ℝ) ≤ (2 : ℝ) ^ (((b : ℝ) + 1) / 20) :=
        le_trans h2R (Nat.floor_le (by positivity))
      have hne2 : (p : ℝ) ≠ (2 : ℝ) ^ (((b : ℝ) + 1) / 20) := by
        have h' := prime_ne_two_rpow_div_twenty hp (show 40 ≤ b + 1 by omega)
        simpa [Nat.cast_add, Nat.cast_one] using h'
      have hltR : (p : ℝ) < (2 : ℝ) ^ (((b : ℝ) + 1) / 20) := lt_of_le_of_ne hleR hne2
      have hpow1 : 2 ^ a ≤ p ^ 20 := by
        have hR : (2 : ℝ) ^ a ≤ (p : ℝ) ^ (20 : ℕ) := by
          have : ((2 : ℝ) ^ ((a : ℝ) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ a := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          rw [← this]
          exact pow_le_pow_left₀ (by positivity) hgtR.le 20
        exact_mod_cast hR
      have hpow2 : p ^ 20 < 2 ^ (b + 1) := by
        have hR : (p : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (b + 1) := by
          have : ((2 : ℝ) ^ (((b : ℝ) + 1) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ (b + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hdiv : (((b : ℝ) + 1) / 20) * ((20 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hdiv, Real.rpow_natCast]
          rw [← this]
          exact pow_lt_pow_left₀ hltR (Nat.cast_nonneg p) (by decide)
        exact_mod_cast hR
      have hsh_iff := (microShell_eq_iff hp.one_lt.le).mp rfl
      refine ⟨microShell p, ⟨?_, ?_⟩, hp, rfl⟩
      · by_contra hlt
        push Not at hlt
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show microShell p + 1 ≤ a by omega)
        omega
      · by_contra hgt
        push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b + 1 ≤ microShell p by omega)
        omega
  rw [heq_set]
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc hi, hpc lo]
  have hdisj : Disjoint ((Finset.Icc 0 lo).filter Nat.Prime) ((Finset.Ioc lo hi).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : ((Finset.Icc 0 lo).filter Nat.Prime) ∪ ((Finset.Ioc lo hi).filter Nat.Prime) =
      (Finset.Icc 0 hi).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le,
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨le_trans h1 hlo_le_hi, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ lo
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hadd
  omega

/-- Elementary rational bounds on `2^(1/20)`, `2^(3/20)`, and `2^(8/20)`. -/
private lemma two_rpow_twentieth_bounds :
    (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 10353 / 10000 ∧
    (2 : ℝ) ^ ((3 : ℝ) / 20) ≤ 11096 / 10000 ∧
    (13195 / 10000 : ℝ) ≤ (2 : ℝ) ^ ((8 : ℝ) / 20) ∧
    (2 : ℝ) ^ ((8 : ℝ) / 20) ≤ 13196 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℕ) ≤ (10353 / 10000 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) hpow
  · have hpow : ((2 : ℝ) ^ ((3 : ℝ) / 20)) ^ (20 : ℕ) ≤ (11096 / 10000 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) hpow
  · have h2eq : ((2 : ℝ) ^ ((8 : ℝ) / 20)) ^ (5 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hpow : (13195 / 10000 : ℝ) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ ((8 : ℝ) / 20)) ^ (5 : ℕ) := by
      rw [h2eq]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow
  · have h2eq : ((2 : ℝ) ^ ((8 : ℝ) / 20)) ^ (5 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hpow : ((2 : ℝ) ^ ((8 : ℝ) / 20)) ^ (5 : ℕ) ≤ (13196 / 10000 : ℝ) ^ (5 : ℕ) := by
      rw [h2eq]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow

/-- Product window lemma: if `T0 n ≤ microShell p + microShell q ≤ T0 n + 17`, then
`p * q ∈ Finset.Ioc n (2 * n)`. -/
private lemma mul_mem_Ioc_of_microShell_sum_range {n p q : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlo : T0 n ≤ microShell p + microShell q)
    (hhi : microShell p + microShell q ≤ T0 n + 17) :
    p * q ∈ Finset.Ioc n (2 * n) := by
  have hT0_pos : 1 ≤ T0 n := by unfold T0 Erdos390Stage4Base.targetShell; omega
  have hn20_lt : n ^ 20 < 2 ^ T0 n :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
  have hpow_le_n20 : 2 ^ (T0 n - 1) ≤ n ^ 20 := by
    have h := Nat.pow_log_le_self 2 (show n ^ 20 ≠ 0 by positivity)
    simpa [T0, Erdos390Stage4Base.targetShell] using h
  have hp_bd := (microShell_eq_iff hp).mp rfl
  have hq_bd := (microShell_eq_iff hq).mp rfl
  rw [Finset.mem_Ioc]
  constructor
  · have h1 : n ^ 20 < (p * q) ^ 20 := by
      calc n ^ 20
        _ < 2 ^ T0 n := hn20_lt
        _ ≤ 2 ^ (microShell p + microShell q) := Nat.pow_le_pow_right (by decide) hlo
        _ = 2 ^ microShell p * 2 ^ microShell q := pow_add 2 _ _
        _ ≤ p ^ 20 * q ^ 20 := Nat.mul_le_mul hp_bd.1 hq_bd.1
        _ = (p * q) ^ 20 := (mul_pow p q 20).symm
    exact (Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp h1
  · have h2 : (p * q) ^ 20 < (2 * n) ^ 20 := by
      calc (p * q) ^ 20
        _ = p ^ 20 * q ^ 20 := mul_pow p q 20
        _ < 2 ^ (microShell p + 1) * 2 ^ (microShell q + 1) :=
            Nat.mul_lt_mul'' hp_bd.2 hq_bd.2
        _ = 2 ^ (microShell p + microShell q + 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (20 + (T0 n - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 20 * 2 ^ (T0 n - 1) := pow_add 2 _ _
        _ ≤ 2 ^ 20 * n ^ 20 := Nat.mul_le_mul_left _ hpow_le_n20
        _ = (2 * n) ^ 20 := (mul_pow 2 n 20).symm
    exact ((Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp h2).le

/-- Helper: PNT `[0.9999, 1.0001]` band eventually on `ℝ`. -/
private lemma eventually_pnt_band :
    ∀ᶠ x : ℝ in atTop,
      (9999 / 10000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (10001 / 10000 : ℝ) * (x / Real.log x) := by
  have hb := Erdos390PNT.primeCounting_real_isEquivalent.bound (c := 1 / 10000) (by norm_num)
  filter_upwards [eventually_gt_atTop (2 : ℝ), hb] with x hx hbx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiv_pos : 0 < x / Real.log x := div_pos (by linarith) hlog_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hdiv_pos.le, abs_le] at hbx
  dsimp only [Pi.sub_apply] at hbx
  constructor <;> linarith

/-- Helper: elementary shell geometry and threshold inequalities for `Y = ⌊n^(13/20)⌋₊`. -/
private lemma eventually_topPeel_shell_geom :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let s_Y := microShell Y
      let k_split := microShell (n / Y)
      let x_Y : ℝ := (2 : ℝ) ^ ((s_Y : ℝ) / 20)
      let x_P : ℝ := (2 : ℝ) ^ ((k_split : ℝ) / 20)
      2 ≤ n ∧ 1 ≤ Y ∧ 1 ≤ n / Y ∧
      40 ≤ k_split + 3 ∧ 40 ≤ s_Y ∧
      T0 n ≤ k_split + s_Y + 3 ∧
      k_split + s_Y + 1 ≤ T0 n ∧
      k_split + 7 < s_Y ∧
      (29 : ℝ) ≤ x_P ∧ (29 : ℝ) ≤ x_Y ∧
      (9 / 10 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ x_Y ∧
      x_Y ≤ (n : ℝ) ^ ((13 : ℝ) / 20) ∧
      (9 / 10 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ x_P ∧
      x_P ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ∧
      (92 / 100 : ℝ) * (n : ℝ) ≤ x_P * x_Y ∧
      (5000 : ℝ) * x_Y ≤ (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ∧
      (5000 : ℝ) * x_P ≤ (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
  have h35 : ∀ᶠ n : ℕ in atTop, (1000000 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hlog_35 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) < (1 / 100000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).tendsto_div_nhds_zero
    filter_upwards [eventually_gt_atTop 1,
      (h0.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))] with n hn hlt
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    exact (div_lt_iff₀ hpos).mp hlt
  filter_upwards [eventually_ge_atTop 100000, h35, hlog_35] with n hn h1000k hlog_lt
  set Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  set s_Y := microShell Y
  set k_split := microShell (n / Y)
  set x_Y : ℝ := (2 : ℝ) ^ ((s_Y : ℝ) / 20)
  set x_P : ℝ := (2 : ℝ) ^ ((k_split : ℝ) / 20)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hmul35 : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn65_ge35 : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Nat.floor_le (by positivity)
  have hY_gt : (n : ℝ) ^ ((13 : ℝ) / 20) - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
  have hY_ge1 : 1 ≤ Y := Nat.le_floor (by linarith only [h1000k, hn65_ge35])
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY_ge1
  have hnY_le : ((n / Y : ℕ) : ℝ) ≤ (n : ℝ) / (Y : ℝ) := Nat.cast_div_le
  have hnY_gt : (n : ℝ) / (Y : ℝ) - 1 < ((n / Y : ℕ) : ℝ) := by
    have h1 : n < Y * (n / Y + 1) := by
      have := Nat.div_add_mod n Y; have := Nat.mod_lt n hY_ge1; nlinarith
    have h1R : (n : ℝ) < (Y : ℝ) * (((n / Y : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h2 : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 := (div_lt_iff₀ hY_pos).mpr (by linarith only [h1R])
    linarith only [h2]
  have hnY_ge35 : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y : ℝ) := by
    rw [le_div_iff₀ hY_pos]
    calc (n : ℝ) ^ ((7 : ℝ) / 20) * (Y : ℝ)
      _ ≤ (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hY_le (by positivity)
      _ = (n : ℝ) := hmul35
  have hnY_ge1 : 1 ≤ n / Y := by
    have hR : (1 : ℝ) < ((n / Y : ℕ) : ℝ) := by linarith only [h1000k, hnY_ge35, hnY_gt]
    exact_mod_cast hR.le
  have h2_1 := two_rpow_twentieth_bounds.1
  have hxY_bd := microShell_real_bounds hY_ge1 (rfl : microShell Y = s_Y)
  have hxP_bd := microShell_real_bounds hnY_ge1 (rfl : microShell (n / Y) = k_split)
  have hxY_hi_eq : (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20) = x_Y * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
    dsimp only [x_Y]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hxP_hi_eq : (2 : ℝ) ^ (((k_split : ℝ) + 1) / 20) = x_P * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
    dsimp only [x_P]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hY_ge_half : (99 / 100 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (Y : ℝ) := by
    linarith only [hY_gt, h1000k, hn65_ge35]
  have hnY_le_2 : ((n / Y : ℕ) : ℝ) ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
    have h1 : (n : ℝ) / (Y : ℝ) ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
      rw [div_le_iff₀ hY_pos]
      calc (n : ℝ) = (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) := hmul35.symm
        _ ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) * ((99 / 100 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) := by
            have hnn : 0 ≤ (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) := by positivity
            linarith only [hnn]
        _ ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) * (Y : ℝ) :=
            mul_le_mul_of_nonneg_left hY_ge_half (by positivity)
    linarith only [hnY_le, h1]
  have hxY_ge : (9 / 10 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) ≤ x_Y := by
    have hxY_nn : 0 ≤ x_Y := by positivity
    have hbd2 := hxY_hi_eq ▸ hxY_bd.2
    nlinarith only [hbd2, h2_1, hY_ge_half, hxY_nn]
  have hxP_ge : (9 / 10 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ x_P := by
    have hxP_nn : 0 ≤ x_P := by positivity
    have hnY_ge99 : (99 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ ((n / Y : ℕ) : ℝ) := by
      linarith only [hnY_gt, hnY_ge35, h1000k]
    have hbd2 := hxP_hi_eq ▸ hxP_bd.2
    nlinarith only [hbd2, h2_1, hnY_ge99, hxP_nn]
  have hxP_le : x_P ≤ (102 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := hxP_bd.1.trans hnY_le_2
  have hxY_le : x_Y ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := hxY_bd.1.trans hY_le
  have h40_k : 40 ≤ k_split + 3 := by
    by_contra hlt
    push Not at hlt
    have hpow : x_P ≤ (2 : ℝ) ^ ((37 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hle : (k_split : ℝ) ≤ 37 := by exact_mod_cast (show k_split ≤ 37 by omega)
        linarith only [hle])
    have h2_37 : (2 : ℝ) ^ ((37 : ℝ) / 20) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (37 : ℝ) / 20 ≤ 2)).trans
        (by norm_num)
    linarith only [hxP_ge, h1000k, hpow, h2_37]
  have h40_sY : 40 ≤ s_Y := by
    by_contra hlt
    push Not at hlt
    have hpow : x_Y ≤ (2 : ℝ) ^ ((40 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hle : (s_Y : ℝ) ≤ 40 := by exact_mod_cast (show s_Y ≤ 40 by omega)
        linarith only [hle])
    have h2_40 : (2 : ℝ) ^ ((40 : ℝ) / 20) = 4 := by norm_num
    linarith only [hxY_ge, h1000k, hn65_ge35, hpow, h2_40]
  have hmul_ge99 : (99 / 100 : ℝ) * (n : ℝ) ≤ ((n / Y : ℕ) : ℝ) * (Y : ℝ) := by
    have hdm := Nat.div_add_mod n Y
    have hmod := Nat.mod_lt n hY_ge1
    have hnat : n < (n / Y) * Y + Y := by rw [mul_comm (n / Y)]; omega
    have hR : (n : ℝ) < ((n / Y : ℕ) : ℝ) * (Y : ℝ) + (Y : ℝ) := by exact_mod_cast hnat
    have hY_small : (Y : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
      calc (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := hY_le
        _ ≤ (1 / 100 : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20)) := by
            have h100 : (100 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by linarith only [h1000k]
            nlinarith only [h100, Real.rpow_nonneg hn_pos.le ((13 : ℝ) / 20)]
        _ = (1 / 100 : ℝ) * (n : ℝ) := by rw [hmul35]
    linarith only [hR, hY_small]
  have hprod_lo : T0 n ≤ k_split + s_Y + 3 := by
    have h20_lt : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (k_split + s_Y + 3) := by
      have h99 : (1 / 2 : ℝ) < (99 / 100 : ℝ) ^ (20 : ℕ) := by norm_num
      have hpow_n : (1 / 2 : ℝ) * (n : ℝ) ^ (20 : ℕ) < (((n / Y : ℕ) : ℝ) * (Y : ℝ)) ^ (20 : ℕ) := by
        calc (1 / 2 : ℝ) * (n : ℝ) ^ (20 : ℕ)
          _ < (99 / 100 : ℝ) ^ (20 : ℕ) * (n : ℝ) ^ (20 : ℕ) :=
              mul_lt_mul_of_pos_right h99 (by positivity)
          _ = ((99 / 100 : ℝ) * (n : ℝ)) ^ (20 : ℕ) := (mul_pow _ _ 20).symm
          _ ≤ (((n / Y : ℕ) : ℝ) * (Y : ℝ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by positivity) hmul_ge99 20
      have hks : ((n / Y : ℕ) : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (k_split + 1) := by
        exact_mod_cast ((microShell_eq_iff hnY_ge1).mp rfl).2
      have hsY : (Y : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (s_Y + 1) := by
        exact_mod_cast ((microShell_eq_iff hY_ge1).mp rfl).2
      have hmul2 : (((n / Y : ℕ) : ℝ) * (Y : ℝ)) ^ (20 : ℕ) < (2 : ℝ) ^ (k_split + s_Y + 2) := by
        rw [mul_pow, show k_split + s_Y + 2 = (k_split + 1) + (s_Y + 1) by omega, pow_add]
        exact mul_lt_mul'' hks hsY (by positivity) (by positivity)
      have hpow3 : (2 : ℝ) ^ (k_split + s_Y + 3) = 2 * (2 : ℝ) ^ (k_split + s_Y + 2) := by
        rw [pow_succ']
      linarith only [hpow_n, hmul2, hpow3]
    have hnat_lt : n ^ 20 < 2 ^ (k_split + s_Y + 3) := by exact_mod_cast h20_lt
    have hlog_lt' : Nat.log 2 (n ^ 20) < k_split + s_Y + 3 :=
      Nat.log_lt_of_lt_pow (by positivity) hnat_lt
    unfold T0 Erdos390Stage4Base.targetShell
    omega
  have hprod_hi : k_split + s_Y + 1 ≤ T0 n := by
    have hmul_le : (n / Y) * Y ≤ n := Nat.div_mul_le_self n Y
    have hks : 2 ^ k_split ≤ (n / Y) ^ 20 := ((microShell_eq_iff hnY_ge1).mp rfl).1
    have hsY : 2 ^ s_Y ≤ Y ^ 20 := ((microShell_eq_iff hY_ge1).mp rfl).1
    have h20 : 2 ^ (k_split + s_Y) < 2 ^ T0 n := by
      calc 2 ^ (k_split + s_Y)
        _ = 2 ^ k_split * 2 ^ s_Y := pow_add 2 _ _
        _ ≤ (n / Y) ^ 20 * Y ^ 20 := Nat.mul_le_mul hks hsY
        _ = ((n / Y) * Y) ^ 20 := (mul_pow _ _ 20).symm
        _ ≤ n ^ 20 := Nat.pow_le_pow_left hmul_le 20
        _ < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h20
    omega
  have hk7_lt_sY : k_split + 7 < s_Y := by
    have hpow_lt : (2 : ℝ) ^ (((k_split + 7 : ℕ) : ℝ) / 20) < x_Y := by
      have hrew : (2 : ℝ) ^ (((k_split + 7 : ℕ) : ℝ) / 20) = x_P * (2 : ℝ) ^ ((7 : ℝ) / 20) := by
        dsimp only [x_P]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; push_cast; congr 1; ring
      have h27 : (2 : ℝ) ^ ((7 : ℝ) / 20) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (7 : ℝ) / 20 ≤ 1)).trans
          (by rw [Real.rpow_one])
      have h30_big : (3 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) < (n : ℝ) ^ ((13 : ℝ) / 20) := by
        have hmul : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((6 : ℝ) / 20) = (n : ℝ) ^ ((13 : ℝ) / 20) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h6 : (3 : ℝ) < (n : ℝ) ^ ((6 : ℝ) / 20) := by
          have hpow : (3 : ℝ) ^ (20 : ℕ) < ((n : ℝ) ^ ((6 : ℝ) / 20)) ^ (20 : ℕ) := by
            have h6eq : ((n : ℝ) ^ ((6 : ℝ) / 20)) ^ (20 : ℕ) = (n : ℝ) ^ (6 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              have : ((6 : ℝ) / 20) * ((20 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
              rw [this, Real.rpow_natCast]
            rw [h6eq]
            have hn_ge : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h1 : (3 : ℝ) ^ (20 : ℕ) < (100000 : ℝ) ^ (6 : ℕ) := by norm_num
            have h2 : (100000 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hn_ge 6
            linarith only [h1, h2]
          exact lt_of_pow_lt_pow_left₀ 20 (by positivity) hpow
        nlinarith only [hmul, h6, Real.rpow_pos_of_pos hn_pos ((7 : ℝ) / 20)]
      rw [hrew]
      have hxP_nn : 0 ≤ x_P := by positivity
      nlinarith only [hxP_le, hxY_ge, h27, h30_big, hxP_nn]
    by_contra hge
    push Not at hge
    have hle' : x_Y ≤ (2 : ℝ) ^ (((k_split + 7 : ℕ) : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) (by norm_num))
    linarith only [hpow_lt, hle']
  have hprod_xPxY : (92 / 100 : ℝ) * (n : ℝ) ≤ x_P * x_Y := by
    have h1 : ((n / Y : ℕ) : ℝ) * (Y : ℝ) < (x_P * x_Y) * ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := by
      have hm := mul_lt_mul'' (hxP_hi_eq ▸ hxP_bd.2) (hxY_hi_eq ▸ hxY_bd.2) (by positivity) (by positivity)
      have hring : x_P * (2 : ℝ) ^ ((1 : ℝ) / 20) * (x_Y * (2 : ℝ) ^ ((1 : ℝ) / 20)) =
          (x_P * x_Y) * ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := by ring
      linarith only [hm, hring]
    have h2sq : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 ≤ (1072 / 1000 : ℝ) := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 ≤ (10353 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2_1 2
      have hnum : (10353 / 10000 : ℝ) ^ 2 ≤ 1072 / 1000 := by norm_num
      linarith only [hsq, hnum]
    have hxPxY_nn : 0 ≤ x_P * x_Y := by positivity
    nlinarith only [h1, h2sq, hmul_ge99, hxPxY_nn]
  have h5000_Y : (5000 : ℝ) * x_Y ≤ (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    calc (5000 : ℝ) * x_Y * Real.log (n : ℝ)
      _ ≤ 5000 * (n : ℝ) ^ ((13 : ℝ) / 20) * ((1 / 100000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) :=
          mul_le_mul (by linarith only [hxY_le]) hlog_lt.le hlog_pos.le (by positivity)
      _ = (5 / 100 : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20)) := by ring
      _ = (5 / 100 : ℝ) * (n : ℝ) := by rw [hmul35]
      _ ≤ (1 / 10 : ℝ) * (n : ℝ) := by linarith only [hn_pos]
  have h5000_P : (5000 : ℝ) * x_P ≤ (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hxPY : x_P ≤ x_Y :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : k_split ≤ s_Y)) (by norm_num))
    linarith only [h5000_Y, hxPY]
  exact ⟨by omega, hY_ge1, hnY_ge1, h40_k, h40_sY, hprod_lo, hprod_hi, hk7_lt_sY,
    by linarith only [hxP_ge, h1000k], by linarith only [hxY_ge, h1000k, hn65_ge35],
    hxY_ge, hxY_le, hxP_ge, hxP_le, hprod_xPxY, h5000_Y, h5000_P⟩

/-- Helper: PNT upper bound on `|(microPrimes s_Y)|`. -/
private lemma eventually_topPeel_Q_card :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let s_Y := microShell Y
      let x_Y : ℝ := (2 : ℝ) ^ ((s_Y : ℝ) / 20)
      ((microPrimes s_Y).card : ℝ) ≤ (5465 / 100000 : ℝ) * (x_Y / Real.log (n : ℝ)) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp eventually_pnt_band
  have h35 : ∀ᶠ n : ℕ in atTop, max X0 1000000 < (n : ℝ) ^ ((7 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hlog_big : ∀ᶠ n : ℕ in atTop, 1000000 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [eventually_topPeel_shell_geom, h35, hlog_big] with n hg h35_gt hlog_gt
  rcases hg with ⟨hn2, _, _, _, h40_sY, _, _, _, _, _, hxY_ge, _, _, _, _, _, _⟩
  set Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  set s_Y := microShell Y
  set x_Y : ℝ := (2 : ℝ) ^ ((s_Y : ℝ) / 20)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_1 := two_rpow_twentieth_bounds.1
  have hbi : microPrimes s_Y = (Finset.Icc s_Y s_Y).biUnion microPrimes := by simp
  have hcard := biUnion_microPrimes_card_eq_primeCounting_sub h40_sY le_rfl
  rw [← hbi] at hcard
  set y_Y : ℝ := (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20)
  have hxY_le_yY : x_Y ≤ y_Y :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpc_le : Nat.primeCounting ⌊x_Y⌋₊ ≤ Nat.primeCounting ⌊y_Y⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono hxY_le_yY)
  have hcardR : ((microPrimes s_Y).card : ℝ) =
      (Nat.primeCounting ⌊y_Y⌋₊ : ℝ) - (Nat.primeCounting ⌊x_Y⌋₊ : ℝ) := by
    rw [hcard, Nat.cast_sub hpc_le]
  have hxY_ge_X0 : X0 ≤ x_Y := by
    have hX : X0 < (n : ℝ) ^ ((7 : ℝ) / 20) := lt_of_le_of_lt (le_max_left _ _) h35_gt
    have h1000k : (1000000 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) := lt_of_le_of_lt (le_max_right _ _) h35_gt
    have hn65_ge2 : (2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
      have hmul : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((6 : ℝ) / 20) = (n : ℝ) ^ ((13 : ℝ) / 20) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (2 : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 20) := by
        have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ ((n : ℝ) ^ ((6 : ℝ) / 20)) ^ (7 : ℕ) := by
          have h1 : ((n : ℝ) ^ ((6 : ℝ) / 20)) ^ (7 : ℕ) = ((n : ℝ) ^ ((7 : ℝ) / 20)) ^ (6 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
          rw [h1]
          have h2 : (2 : ℝ) ^ (7 : ℕ) ≤ (1000000 : ℝ) ^ (6 : ℕ) := by norm_num
          have h3 : (1000000 : ℝ) ^ (6 : ℕ) ≤ ((n : ℝ) ^ ((7 : ℝ) / 20)) ^ (6 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) h1000k.le 6
          linarith
        exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by positivity) hpow
      nlinarith [Real.rpow_pos_of_pos hn_pos ((7 : ℝ) / 20)]
    linarith [hxY_ge, hn65_ge2, hX]
  have hpc_y := (hX0 y_Y (hxY_ge_X0.trans hxY_le_yY)).2
  have hpc_x := (hX0 x_Y hxY_ge_X0).1
  have hlogxY_ge : (6499 / 10000 : ℝ) * Real.log (n : ℝ) ≤ Real.log x_Y := by
    have h1 : Real.log ((9 / 10 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ≤ Real.log x_Y :=
      Real.log_le_log (by positivity) hxY_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h1
    have hlog9 : (-1 : ℝ) ≤ Real.log (9 / 10 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_neg_one_lt_d9]
    linarith [h1, hlog9, hlog_gt]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_gt]
  have hlogyY_ge : Real.log x_Y ≤ Real.log y_Y := Real.log_le_log (by positivity) hxY_le_yY
  have hlogxY_pos : 0 < Real.log x_Y := by linarith only [hlogxY_ge, hlog_gt]
  have hyY_le : y_Y ≤ (10353 / 10000 : ℝ) * x_Y := by
    have heq : y_Y = x_Y * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
      dsimp only [y_Y, x_Y]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hxY_nn : 0 ≤ x_Y := by positivity
    rw [heq]; nlinarith only [h2_1, hxY_nn]
  have hterm1 : y_Y / Real.log y_Y ≤ (10353 / 10000 : ℝ) * (x_Y / Real.log x_Y) := by
    calc y_Y / Real.log y_Y
      _ ≤ y_Y / Real.log x_Y := div_le_div_of_nonneg_left (by positivity) hlogxY_pos hlogyY_ge
      _ ≤ ((10353 / 10000 : ℝ) * x_Y) / Real.log x_Y := div_le_div_of_nonneg_right hyY_le hlogxY_pos.le
      _ = (10353 / 10000 : ℝ) * (x_Y / Real.log x_Y) := by ring
  have hdiv_le : x_Y / Real.log x_Y ≤ (10000 / 6499 : ℝ) * (x_Y / Real.log (n : ℝ)) := by
    calc x_Y / Real.log x_Y
      _ ≤ x_Y / ((6499 / 10000 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogxY_ge
      _ = (10000 / 6499 : ℝ) * (x_Y / Real.log (n : ℝ)) := by ring
  have hxd_nn : 0 ≤ x_Y / Real.log (n : ℝ) := by positivity
  dsimp only
  rw [hcardR]
  linarith only [hpc_y, hpc_x, hterm1, hdiv_le, hxd_nn]

/-- Helper: PNT lower bound on `|topPeelP n|`. -/
private lemma eventually_topPeel_P_card :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let k_split := microShell (n / Y)
      let x_P : ℝ := (2 : ℝ) ^ ((k_split : ℝ) / 20)
      (597 / 1000 : ℝ) * (x_P / Real.log (n : ℝ)) ≤ ((topPeelP n).card : ℝ) ∧
      (200 : ℝ) ≤ x_P / Real.log (n : ℝ) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp eventually_pnt_band
  have h35 : ∀ᶠ n : ℕ in atTop, max (2 * X0) 1000000 < (n : ℝ) ^ ((7 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hlog_big : ∀ᶠ n : ℕ in atTop, 1000000 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hlog_35 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) < (1 / 100000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).tendsto_div_nhds_zero
    filter_upwards [eventually_gt_atTop 1,
      (h0.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))] with n hn hlt
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    exact (div_lt_iff₀ hpos).mp hlt
  filter_upwards [eventually_topPeel_shell_geom, h35, hlog_big, hlog_35]
    with n hg h35_gt hlog_gt hlog_lt
  rcases hg with ⟨hn2, _, _, h40_k, _, _, _, _, _, _, _, _, hxP_ge, hxP_le, _, _, _⟩
  set Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  set k_split := microShell (n / Y)
  set x_P : ℝ := (2 : ℝ) ^ ((k_split : ℝ) / 20)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have ⟨_, h2_3, h2_8lo, h2_8hi⟩ := two_rpow_twentieth_bounds
  have hcard := biUnion_microPrimes_card_eq_primeCounting_sub h40_k (by omega : k_split + 3 ≤ k_split + 7)
  set lo_P : ℝ := (2 : ℝ) ^ (((k_split + 3 : ℕ) : ℝ) / 20)
  set hi_P : ℝ := (2 : ℝ) ^ ((((k_split + 7 : ℕ) : ℝ) + 1) / 20)
  have hlo_eq : lo_P = x_P * (2 : ℝ) ^ ((3 : ℝ) / 20) := by
    dsimp only [lo_P, x_P]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; push_cast; congr 1; ring
  have hhi_eq : hi_P = x_P * (2 : ℝ) ^ ((8 : ℝ) / 20) := by
    dsimp only [hi_P, x_P]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; push_cast; congr 1; ring
  have hlo_le_hi : lo_P ≤ hi_P :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hpc_le : Nat.primeCounting ⌊lo_P⌋₊ ≤ Nat.primeCounting ⌊hi_P⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono hlo_le_hi)
  have hcardR : ((topPeelP n).card : ℝ) =
      (Nat.primeCounting ⌊hi_P⌋₊ : ℝ) - (Nat.primeCounting ⌊lo_P⌋₊ : ℝ) := by
    have hdef : topPeelP n = (Finset.Icc (k_split + 3) (k_split + 7)).biUnion microPrimes := rfl
    rw [hdef, hcard, Nat.cast_sub hpc_le]
  have h2_3_ge : (11 / 10 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 20) := by
    have h2eq : ((2 : ℝ) ^ ((3 : ℝ) / 20)) ^ (20 : ℕ) = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hpow : (11 / 10 : ℝ) ^ (20 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 20)) ^ (20 : ℕ) := by
      rw [h2eq]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) hpow
  have hlo_ge_99 : (99 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ lo_P := by
    rw [hlo_eq]; nlinarith [hxP_ge, h2_3_ge]
  have hlo_ge_X0 : X0 ≤ lo_P := by
    have h2X : 2 * X0 < (n : ℝ) ^ ((7 : ℝ) / 20) := lt_of_le_of_lt (le_max_left _ _) h35_gt
    have h1000k : (1000000 : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 20) := lt_of_le_of_lt (le_max_right _ _) h35_gt
    linarith [h2X, h1000k, hlo_ge_99]
  have hpc_hi := (hX0 hi_P (hlo_ge_X0.trans hlo_le_hi)).1
  have hpc_lo := (hX0 lo_P hlo_ge_X0).2
  have hloglo_ge : (3499 / 10000 : ℝ) * Real.log (n : ℝ) ≤ Real.log lo_P := by
    have h1 : Real.log ((99 / 100 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) ≤ Real.log lo_P :=
      Real.log_le_log (by positivity) hlo_ge_99
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h1
    have hlog99 : (-1 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_neg_one_lt_d9]
    linarith [h1, hlog99, hlog_gt]
  have hloghi_le : Real.log hi_P ≤ (3501 / 10000 : ℝ) * Real.log (n : ℝ) := by
    have hhi_le : hi_P ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 20) := by
      rw [hhi_eq]; nlinarith [hxP_le, h2_8hi]
    have h1 : Real.log hi_P ≤ Real.log (2 * (n : ℝ) ^ ((7 : ℝ) / 20)) :=
      Real.log_le_log (by positivity) hhi_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at h1
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [h1, hlog2, hlog_gt]
  have hloglo_pos : 0 < Real.log lo_P := by linarith [hloglo_ge, hlog_gt]
  have hloghi_pos : 0 < Real.log hi_P :=
    lt_of_lt_of_le hloglo_pos (Real.log_le_log (by positivity) hlo_le_hi)
  have hterm_hi : (13195 / 3501 : ℝ) * (x_P / Real.log (n : ℝ)) ≤ hi_P / Real.log hi_P := by
    have hhi_ge : (13195 / 10000 : ℝ) * x_P ≤ hi_P := by
      have hxP_nn : 0 ≤ x_P := by positivity
      rw [hhi_eq]; nlinarith only [h2_8lo, hxP_nn]
    calc (13195 / 3501 : ℝ) * (x_P / Real.log (n : ℝ))
      _ = ((13195 / 10000 : ℝ) * x_P) / ((3501 / 10000 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ hi_P / ((3501 / 10000 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hhi_ge (by positivity)
      _ ≤ hi_P / Real.log hi_P := div_le_div_of_nonneg_left (by positivity) hloghi_pos hloghi_le
  have hterm_lo : lo_P / Real.log lo_P ≤ (11096 / 3499 : ℝ) * (x_P / Real.log (n : ℝ)) := by
    have hlo_le : lo_P ≤ (11096 / 10000 : ℝ) * x_P := by
      have hxP_nn : 0 ≤ x_P := by positivity
      rw [hlo_eq]; nlinarith only [h2_3, hxP_nn]
    calc lo_P / Real.log lo_P
      _ ≤ lo_P / ((3499 / 10000 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hloglo_ge
      _ ≤ ((11096 / 10000 : ℝ) * x_P) / ((3499 / 10000 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hlo_le (by positivity)
      _ = (11096 / 3499 : ℝ) * (x_P / Real.log (n : ℝ)) := by ring
  have hxd_nn : 0 ≤ x_P / Real.log (n : ℝ) := by positivity
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hcardR]
    linarith only [hpc_hi, hpc_lo, hterm_hi, hterm_lo, hxd_nn]
  · change (200 : ℝ) ≤ x_P / Real.log (n : ℝ)
    rw [le_div_iff₀ hlog_pos]
    linarith only [hxP_ge, hlog_lt, Real.rpow_pos_of_pos hn_pos ((7 : ℝ) / 20)]

/-! ### Section 4: Main Asymptotic Top-Shell Peeling Theorem -/

/-- **Stage 4.2 Clipped Top Micro-Shell Peeling Theorem:**
Eventually for all `n`, for every `t ∈ [(1/10) n / log n, (1/5) n / log n]` and every demand `e`
satisfying the Band-3 upper bound on `Q = topPeelQ n` and the Band-2/3 lower bound on
`P = topPeelP n`, there exist distinct semiprimes `T_top ⊆ Finset.Ioc n (2 * n)` and balanced
degrees `d_P` on `P` that peel `Q` with zero remainder, leave Band 1 and Band 3 above
`k_split + 7` untouched, and satisfy `d_P p ≤ e p / 3` and `(24/100) * (t / p) ≤ e p - d_P p` on `P`. -/
theorem stage4_top_shell_peel_eventually :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let s_Y := microShell Y
      let k_split := microShell (n / Y)
      let Q := topPeelQ n
      let P := topPeelP n
      (∀ p ∈ P, p.Prime ∧ 29 ≤ p ∧ n / Y < p ∧ p ≤ Y ∧
        k_split + 3 ≤ microShell p ∧ microShell p ≤ k_split + 7) ∧
      (∀ q ∈ Q, q.Prime ∧ 29 ≤ q ∧ q ≤ Y ∧ microShell q = s_Y) ∧
      k_split + 7 < s_Y ∧
      ∀ (t : ℕ) (e : ℕ → ℕ),
        (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ) →
        (t : ℝ) ≤ (1 / 5 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) →
        (∀ q ∈ Q, (e q : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) + 2) →
        (∀ p ∈ P, (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ)) →
        ∃ (T_top : Finset ℕ) (d_P : ℕ → ℕ),
          T_top ⊆ Finset.Ioc n (2 * n) ∧
          (∀ x ∈ T_top, ∀ r, r.Prime → r ∣ x → 29 ≤ r ∧ r ≤ Y) ∧
          (∀ x ∈ T_top, ∃ q ∈ Q, q ∣ x) ∧
          (∀ p ∈ P, d_P p ≤ e p / 3 ∧
            (24 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) ≤ ((e p - d_P p : ℕ) : ℝ)) ∧
          (∀ r, r.Prime →
            (∏ x ∈ T_top, x).factorization r =
              if r ∈ Q then e r else if r ∈ P then d_P r else 0) := by
  filter_upwards [eventually_topPeel_shell_geom, eventually_topPeel_Q_card, eventually_topPeel_P_card]
    with n hg hQ_card hP_pair
  rcases hg with ⟨hn2, _, _, _, _, hprod_lo, hprod_hi, hk7_lt_sY,
    hxP29, hxY29, _, _, _, _, hprod_xPxY, h5000_Y, h5000_P⟩
  rcases hP_pair with ⟨hP_card, h200_P⟩
  set Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
  set s_Y := microShell Y
  set k_split := microShell (n / Y)
  set Q := topPeelQ n
  set P := topPeelP n
  set x_Y : ℝ := (2 : ℝ) ^ ((s_Y : ℝ) / 20)
  set x_P : ℝ := (2 : ℝ) ^ ((k_split : ℝ) / 20)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h2_8hi := two_rpow_twentieth_bounds.2.2.2
  have hP_spec : ∀ p ∈ P, p.Prime ∧ 29 ≤ p ∧ n / Y < p ∧ p ≤ Y ∧
      k_split + 3 ≤ microShell p ∧ microShell p ≤ k_split + 7 := by
    intro p hp
    simp only [P, topPeelP, Finset.mem_biUnion, Finset.mem_Icc, mem_microPrimes_iff] at hp
    rcases hp with ⟨j, ⟨hjlo, hjhi⟩, hpr, hsh⟩
    change k_split + 3 ≤ j at hjlo
    change j ≤ k_split + 7 at hjhi
    have hgt : n / Y < p := microShell_lt_imp_lt (by omega)
    have hlt : p < Y := microShell_lt_imp_lt (by omega)
    have hp_ge_xP : x_P ≤ (p : ℝ) := by
      have h1 := (microShell_real_bounds hpr.one_lt.le hsh).1
      have h2 : x_P ≤ (2 : ℝ) ^ ((j : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
      linarith
    have hp29 : 29 ≤ p := by exact_mod_cast (show (29 : ℝ) ≤ (p : ℝ) by linarith)
    exact ⟨hpr, hp29, hgt, hlt.le, by omega, by omega⟩
  have hQ_spec : ∀ q ∈ Q, q.Prime ∧ 29 ≤ q ∧ q ≤ Y ∧ microShell q = s_Y := by
    intro q hq
    simp only [Q, topPeelQ, Finset.mem_filter, mem_microPrimes_iff] at hq
    rcases hq with ⟨⟨hpr, hsh⟩, hqY⟩
    have hq_ge := (microShell_real_bounds hpr.one_lt.le hsh).1
    have hq29 : 29 ≤ q := by exact_mod_cast (show (29 : ℝ) ≤ (q : ℝ) by linarith)
    exact ⟨hpr, hq29, hqY, hsh⟩
  refine ⟨hP_spec, hQ_spec, hk7_lt_sY, fun t e ht_lo ht_hi he_Q he_P => ?_⟩
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hcard0 : ((topPeelP n).card : ℝ) = 0 := by simp [P, h0]
    linarith
  have hPQ_lt : ∀ p ∈ P, ∀ q ∈ Q, p < q := fun p hp q hq =>
    microShell_lt_imp_lt (by have := (hP_spec p hp).2.2.2.2.2; have := (hQ_spec q hq).2.2.2; omega)
  have hPQ_Ioc : ∀ p ∈ P, ∀ q ∈ Q, p * q ∈ Finset.Ioc n (2 * n) := by
    intro p hp q hq
    have hpS := hP_spec p hp
    have hqS := hQ_spec q hq
    exact mul_mem_Ioc_of_microShell_sum_range (by omega) hpS.1.one_lt.le hqS.1.one_lt.le
      (by omega) (by omega)
  have ht_xY : (5000 : ℝ) ≤ (t : ℝ) / x_Y := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have he_Q_xY : ∀ q ∈ Q, (e q : ℝ) ≤ (10015 / 10000 : ℝ) * ((t : ℝ) / x_Y) := by
    intro q hq
    have hqS := hQ_spec q hq
    have hq_ge : x_Y ≤ (q : ℝ) := (microShell_real_bounds hqS.1.one_lt.le hqS.2.2.2).1
    have hdiv : (t : ℝ) / (q : ℝ) ≤ (t : ℝ) / x_Y :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg t) (by positivity) hq_ge
    have h1 := he_Q q hq
    linarith
  have he_cap : ∀ q ∈ Q, 2 * e q + 2 ≤ P.card := by
    intro q hq
    have h1 := he_Q_xY q hq
    have hxY_pos : 0 < x_Y := by positivity
    have hdiv_n : (n : ℝ) / x_Y ≤ (100 / 92 : ℝ) * x_P := by
      rw [div_le_iff₀ hxY_pos]
      linarith
    have htxY_le : (t : ℝ) / x_Y ≤ (1 / 5 : ℝ) * (100 / 92 : ℝ) * (x_P / Real.log (n : ℝ)) := by
      calc (t : ℝ) / x_Y
        _ ≤ ((1 / 5 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) / x_Y :=
            div_le_div_of_nonneg_right ht_hi hxY_pos.le
        _ = (1 / 5 : ℝ) * ((n : ℝ) / x_Y) / Real.log (n : ℝ) := by ring
        _ ≤ (1 / 5 : ℝ) * ((100 / 92 : ℝ) * x_P) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_n (by norm_num)) hlog_pos.le
        _ = (1 / 5 : ℝ) * (100 / 92 : ℝ) * (x_P / Real.log (n : ℝ)) := by ring
    have hreal : ((2 * e q + 2 : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  obtain ⟨T_top, d_P, hT_sub, hT_semi, hdP_ub, _, hT_fac⟩ :=
    deterministic_top_peel hP_ne (fun p hp => (hP_spec p hp).1) (fun q hq => (hQ_spec q hq).1)
      hPQ_lt hPQ_Ioc e he_cap
  set M := ∑ q ∈ Q, e q
  have hM_le : (M : ℝ) ≤ (5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ)) := by
    have hQ_sub : Q ⊆ microPrimes s_Y := Finset.filter_subset _ _
    have hQ_card' : (Q.card : ℝ) ≤ (5465 / 100000 : ℝ) * (x_Y / Real.log (n : ℝ)) :=
      (Nat.cast_le.mpr (Finset.card_le_card hQ_sub)).trans hQ_card
    calc (M : ℝ)
      _ = ∑ q ∈ Q, (e q : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _q ∈ Q, (10015 / 10000 : ℝ) * ((t : ℝ) / x_Y) := Finset.sum_le_sum he_Q_xY
      _ = (Q.card : ℝ) * ((10015 / 10000 : ℝ) * ((t : ℝ) / x_Y)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((5465 / 100000 : ℝ) * (x_Y / Real.log (n : ℝ))) *
            ((10015 / 10000 : ℝ) * ((t : ℝ) / x_Y)) :=
          mul_le_mul_of_nonneg_right hQ_card' (by positivity)
      _ = (5465 * 10015 / 1000000000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ)) := by
          have hxY0 : x_Y ≠ 0 := by positivity
          field_simp [hxY0]; ring
      _ ≤ (5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ)) := by
          have : 0 ≤ (t : ℝ) / Real.log (n : ℝ) := by positivity
          linarith
  refine ⟨T_top, d_P, hT_sub, ?_, ?_, ?_, hT_fac⟩
  · intro x hx r hr hrx
    rcases hT_semi x hx with ⟨p, hp, q, hq, rfl⟩
    have hpS := hP_spec p hp
    have hqS := hQ_spec q hq
    rcases hr.dvd_mul.mp hrx with hrp | hrq
    · have heq := (Nat.prime_dvd_prime_iff_eq hr hpS.1).mp hrp
      subst heq; exact ⟨hpS.2.1, hpS.2.2.2.1⟩
    · have heq := (Nat.prime_dvd_prime_iff_eq hr hqS.1).mp hrq
      subst heq; exact ⟨hqS.2.1, hqS.2.2.1⟩
  · intro x hx
    rcases hT_semi x hx with ⟨p, _, q, hq, rfl⟩
    exact ⟨q, hq, dvd_mul_left q p⟩
  · intro p hp
    have hpS := hP_spec p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpS.1.pos
    have hp_lt_hi : (p : ℝ) < (13196 / 10000 : ℝ) * x_P := by
      have h1 := (microShell_real_bounds hpS.1.one_lt.le rfl).2
      have h2 : (2 : ℝ) ^ (((microShell p : ℝ) + 1) / 20) ≤ (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (microShell p : ℝ) ≤ (k_split : ℝ) + 7 := by
            exact_mod_cast hpS.2.2.2.2.2
          linarith)
      have h3 : (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) = x_P * (2 : ℝ) ^ ((8 : ℝ) / 20) := by
        dsimp only [x_P]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have h4 : x_P * (2 : ℝ) ^ ((8 : ℝ) / 20) ≤ (13196 / 10000 : ℝ) * x_P := by
        have hxP_nn : 0 ≤ x_P := by positivity
        nlinarith [h2_8hi]
      linarith
    have htp_big : (3000 : ℝ) ≤ (t : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hxP_nn : 0 ≤ x_P := by positivity
      linarith [h5000_P, ht_lo, hp_lt_hi]
    have hPcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
    have hM_div_P : (M : ℝ) / (P.card : ℝ) ≤ (12102 / 100000 : ℝ) * ((t : ℝ) / (p : ℝ)) := by
      have h1 : (M : ℝ) / (P.card : ℝ) ≤
          ((5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ))) /
            ((597 / 1000 : ℝ) * (x_P / Real.log (n : ℝ))) := by
        calc (M : ℝ) / (P.card : ℝ)
          _ ≤ ((5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ))) / (P.card : ℝ) :=
              div_le_div_of_nonneg_right hM_le hPcard_pos.le
          _ ≤ ((5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ))) /
                ((597 / 1000 : ℝ) * (x_P / Real.log (n : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hP_card
      have h2 : ((5475 / 100000 : ℝ) * ((t : ℝ) / Real.log (n : ℝ))) /
          ((597 / 1000 : ℝ) * (x_P / Real.log (n : ℝ))) =
          (5475 / 59700 : ℝ) * ((t : ℝ) / x_P) := by
        have hxP0 : x_P ≠ 0 := by positivity
        field_simp [hlog_pos.ne', hxP0]; ring
      have h3 : (t : ℝ) / x_P ≤ (13196 / 10000 : ℝ) * ((t : ℝ) / (p : ℝ)) := by
        have hxP_pos : 0 < x_P := by positivity
        rw [div_le_iff₀ hxP_pos]
        have hrew : (13196 / 10000 : ℝ) * ((t : ℝ) / (p : ℝ)) * x_P =
            (t : ℝ) * (((13196 / 10000 : ℝ) * x_P) / (p : ℝ)) := by ring
        rw [hrew]
        have hgt1 : (1 : ℝ) ≤ ((13196 / 10000 : ℝ) * x_P) / (p : ℝ) :=
          (one_le_div hp_pos).mpr hp_lt_hi.le
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      linarith
    have hdP_R : (d_P p : ℝ) ≤ (12102 / 100000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 1 := by
      have h1 : (d_P p : ℝ) ≤ ((M / P.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdP_ub p hp
      have h2 : ((M / P.card : ℕ) : ℝ) ≤ (M : ℝ) / (P.card : ℝ) := Nat.cast_div_le
      linarith
    have heP_lb := he_P p hp
    have hdP_le_div3 : d_P p ≤ e p / 3 := by
      have h3 : 3 * d_P p ≤ e p := by
        have hR : ((3 * d_P p : ℕ) : ℝ) ≤ (e p : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hR
      omega
    have hdP_le_e : d_P p ≤ e p := hdP_le_div3.trans (Nat.div_le_self _ 3)
    refine ⟨hdP_le_div3, ?_⟩
    rw [Nat.cast_sub hdP_le_e]
    linarith

end Erdos390Stage4TopPeel
