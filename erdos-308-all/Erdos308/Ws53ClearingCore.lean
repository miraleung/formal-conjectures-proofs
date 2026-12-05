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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Abstract Odd-Prime-Power Clearing Engine and Dyadic IVT

Given any family of prime-power clearing reservoirs `I(p, e)` covering `ZMod p` by inverse
subset sums for all active odd prime powers `p^e` (`p ≤ y`, `p^{e+1} ≤ N` or `e = 1`),
performs reverse-lexicographic odd-prime clearing, runs a 5-line discrete intermediate value
argument over unprotected elements, and finishes with powers of `2` `{2, 4, …, 2^B}` with
zero `+1` harmonic penalty.
-/

@[expose] public section

namespace Erdos308Ws53ClearingCore

/-! ### Core sets and clearing family -/

/-- The reserved powers of `2` in `{1, …, N}`, namely `{2, 4, …, 2^(Nat.log 2 N)}`. -/
def pow2Set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 N)).image (fun j => 2 ^ j)

/-- Multiples in `{1, …, N}` of primes strictly larger than `y`. -/
def skippedSet (N y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    ((Finset.Icc (y + 1) N).filter (fun p => p.Prime ∧ p ∣ n)).Nonempty)

/-- Multiples in `{1, …, N}` of forbidden top odd prime powers `q^f ≤ N < q^(f+1)` with `f ≥ 2`. -/
def forbiddenPowSet (N y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    (((Finset.Icc 3 y).filter Nat.Prime ×ˢ Finset.Icc 2 (Nat.log 2 N)).filter
      (fun qf => qf.1 ^ qf.2 ≤ N ∧ N < qf.1 ^ (qf.2 + 1) ∧ qf.1 ^ qf.2 ∣ n)).Nonempty)

/-- The base pool `{1, …, N}` after removing powers of `2`, skipped primes, and forbidden powers. -/
def basePool (N y : ℕ) : Finset ℕ :=
  Finset.Icc 1 N \ (pow2Set N ∪ skippedSet N y ∪ forbiddenPowSet N y)

/-- Active odd prime-power pairs `(p, e)` to be cleared. -/
def activePairs (N y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 3 y).filter Nat.Prime ×ˢ Finset.Icc 1 (Nat.log 2 N)).filter
    (fun pe => pe.1 ^ pe.2 ≤ N ∧ (pe.2 = 1 ∨ pe.1 ^ (pe.2 + 1) ≤ N))

/-- A family of reservoirs `res p e` providing inverse subset-sum coverage of `ZMod p` for every
active odd prime-power pair `(p, e)`. -/
structure ClearingFamily (N y : ℕ) where
  res : ℕ → ℕ → Finset ℕ
  mem_pos : ∀ pe ∈ activePairs N y, ∀ m ∈ res pe.1 pe.2, 1 ≤ m
  mul_le : ∀ pe ∈ activePairs N y, ∀ m ∈ res pe.1 pe.2, pe.1 ^ pe.2 * m ≤ N
  prime_factors_lt :
    ∀ pe ∈ activePairs N y, ∀ m ∈ res pe.1 pe.2, ∀ q, q.Prime → q ∣ m → q < pe.1
  not_forbidden :
    ∀ pe ∈ activePairs N y, ∀ m ∈ res pe.1 pe.2, pe.1 ^ pe.2 * m ∉ forbiddenPowSet N y
  covers :
    ∀ pe ∈ activePairs N y, ∀ r : ZMod pe.1,
      ∃ S ⊆ res pe.1 pe.2, ∑ m ∈ S, ((m : ZMod pe.1)⁻¹) = r

/-- The elements in `{1, …, N}` reserved for clearing `(p, e)`. -/
def reservoirSet {N y : ℕ} (F : ClearingFamily N y) (p e : ℕ) : Finset ℕ :=
  (F.res p e).image (fun m => p ^ e * m)

/-- The union of all clearing reservoirs across active odd prime-power pairs. -/
def reservoirUnion {N y : ℕ} (F : ClearingFamily N y) : Finset ℕ :=
  (activePairs N y).biUnion (fun pe => reservoirSet F pe.1 pe.2)

/-! ### Membership characterizations -/

lemma mem_pow2Set {N n : ℕ} :
    n ∈ pow2Set N ↔ ∃ j, 1 ≤ j ∧ j ≤ Nat.log 2 N ∧ 2 ^ j = n := by
  simp [pow2Set, Finset.mem_image, Finset.mem_Icc, and_assoc]

lemma mem_skippedSet {N y n : ℕ} :
    n ∈ skippedSet N y ↔ 1 ≤ n ∧ n ≤ N ∧ ∃ p, p.Prime ∧ y < p ∧ p ∣ n := by
  unfold skippedSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, ⟨p, ⟨hp1, -⟩, hp, hpdvd⟩⟩
    exact ⟨hn1, hnN, p, hp, Nat.lt_of_succ_le hp1, hpdvd⟩
  · rintro ⟨hn1, hnN, p, hp, hyp, hpdvd⟩
    refine ⟨⟨hn1, hnN⟩, ⟨p, ⟨Nat.succ_le_of_lt hyp, ?_⟩, hp, hpdvd⟩⟩
    exact le_trans (Nat.le_of_dvd (by omega) hpdvd) hnN

lemma mem_forbiddenPowSet {N y n : ℕ} :
    n ∈ forbiddenPowSet N y ↔
      1 ≤ n ∧ n ≤ N ∧
        ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧ q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n := by
  unfold forbiddenPowSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, ⟨⟨q, f⟩, ⟨⟨⟨hq3, hqy⟩, hq⟩, ⟨hf2, -⟩⟩, hqfN, hNqf, hqfdvd⟩⟩
    exact ⟨hn1, hnN, q, f, hq, hq3, hqy, hf2, hqfN, hNqf, hqfdvd⟩
  · rintro ⟨hn1, hnN, q, f, hq, hq3, hqy, hf2, hqfN, hNqf, hqfdvd⟩
    refine ⟨⟨hn1, hnN⟩, ⟨⟨q, f⟩, ⟨⟨⟨hq3, hqy⟩, hq⟩, ⟨hf2, ?_⟩⟩, hqfN, hNqf, hqfdvd⟩⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans (Nat.pow_le_pow_left (by omega) f) hqfN

lemma mem_activePairs {N y p e : ℕ} :
    (p, e) ∈ activePairs N y ↔
      p.Prime ∧ 3 ≤ p ∧ p ≤ y ∧ 1 ≤ e ∧ p ^ e ≤ N ∧ (e = 1 ∨ p ^ (e + 1) ≤ N) := by
  simp only [activePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hp3, hpy⟩, hp⟩, ⟨he1, -⟩⟩, hpeN, hor⟩
    exact ⟨hp, hp3, hpy, he1, hpeN, hor⟩
  · rintro ⟨hp, hp3, hpy, he1, hpeN, hor⟩
    refine ⟨⟨⟨⟨hp3, hpy⟩, hp⟩, ⟨he1, ?_⟩⟩, hpeN, hor⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans (Nat.pow_le_pow_left (by omega) e) hpeN

lemma basePool_subset_Icc (N y : ℕ) : basePool N y ⊆ Finset.Icc 1 N :=
  Finset.sdiff_subset

lemma pow2Set_subset_Icc (N : ℕ) : pow2Set N ⊆ Finset.Icc 1 N := by
  intro n hn
  rcases mem_pow2Set.mp hn with ⟨j, hj1, hjlog, rfl⟩
  rw [Finset.mem_Icc]
  refine ⟨Nat.one_le_two_pow, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hjlog; omega
  · exact Nat.pow_le_of_le_log hN.ne' hjlog

lemma one_mem_basePool {N y : ℕ} (hN : 1 ≤ N) : 1 ∈ basePool N y := by
  simp only [basePool, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, not_or]
  refine ⟨⟨le_rfl, hN⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [mem_pow2Set]
    rintro ⟨j, hj1, -, hj⟩
    have : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    omega
  · rw [mem_skippedSet]
    rintro ⟨-, -, p, hp, -, hpdvd⟩
    exact hp.not_dvd_one hpdvd
  · rw [mem_forbiddenPowSet]
    rintro ⟨-, -, q, f, hq, -, -, hf2, -, -, hqfdvd⟩
    exact hq.not_dvd_one (dvd_trans (dvd_pow_self q (by omega)) hqfdvd)

lemma two_mem_pow2Set {N : ℕ} (hN : 2 ≤ N) : 2 ∈ pow2Set N := by
  rw [mem_pow2Set]
  refine ⟨1, le_rfl, Nat.le_log_of_pow_le (by norm_num) (by simpa using hN), by norm_num⟩

lemma three_le_of_mem_basePool_ne_one {N y n : ℕ} (hN : 2 ≤ N)
    (hn : n ∈ basePool N y) (hn1 : n ≠ 1) : 3 ≤ n := by
  have hIcc : n ∈ Finset.Icc 1 N := basePool_subset_Icc N y hn
  rw [Finset.mem_Icc] at hIcc
  have h2 : n ≠ 2 := by
    rintro rfl
    simp only [basePool, Finset.mem_sdiff, Finset.mem_union] at hn
    exact hn.2 (Or.inl (Or.inl (two_mem_pow2Set hN)))
  omega

/-! ### Disjointness and containment of reservoirs -/

lemma reservoir_not_dvd {N y p e m : ℕ} (F : ClearingFamily N y)
    (hpe : (p, e) ∈ activePairs N y) (hm : m ∈ F.res p e) : ¬ p ∣ m := by
  have hp : p.Prime := (mem_activePairs.mp hpe).1
  intro hdvd
  exact lt_irrefl p (F.prime_factors_lt (p, e) hpe m hm p hp hdvd)

lemma reservoir_prime_le {N y p e m q : ℕ} (F : ClearingFamily N y)
    (hpe : (p, e) ∈ activePairs N y) (hm : m ∈ F.res p e)
    (hq : q.Prime) (hqdvd : q ∣ p ^ e * m) : q ≤ p := by
  have hp : p.Prime := (mem_activePairs.mp hpe).1
  rcases hq.dvd_mul.mp hqdvd with h1 | h2
  · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
    exact le_of_eq this
  · exact le_of_lt (F.prime_factors_lt (p, e) hpe m hm q hq h2)

lemma reservoirSet_subset_basePool {N y : ℕ} (F : ClearingFamily N y)
    {p e : ℕ} (hpe : (p, e) ∈ activePairs N y) :
    reservoirSet F p e ⊆ basePool N y := by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  have hinfo := mem_activePairs.mp hpe
  rcases hinfo with ⟨hp, hp3, hpy, he1, -, -⟩
  have hm1 : 1 ≤ m := F.mem_pos (p, e) hpe m hm
  have hle : p ^ e * m ≤ N := F.mul_le (p, e) hpe m hm
  have hpos : 1 ≤ p ^ e * m := Nat.mul_pos (pow_pos hp.pos e) (by omega)
  simp only [basePool, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, not_or]
  refine ⟨⟨hpos, hle⟩, ⟨⟨?_, ?_⟩, F.not_forbidden (p, e) hpe m hm⟩⟩
  · rw [mem_pow2Set]
    rintro ⟨j, -, -, hj⟩
    have hpdvd : p ∣ 2 ^ j := by
      rw [hj]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    omega
  · rw [mem_skippedSet]
    rintro ⟨-, -, q, hq, hyq, hqdvd⟩
    have hqp : q ≤ p := reservoir_prime_le F hpe hm hq hqdvd
    omega

lemma reservoirUnion_subset_basePool {N y : ℕ} (F : ClearingFamily N y) :
    reservoirUnion F ⊆ basePool N y := by
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨pe, hpe, hmem⟩
  exact reservoirSet_subset_basePool F hpe hmem

lemma one_not_mem_reservoirUnion {N y : ℕ} (F : ClearingFamily N y) :
    1 ∉ reservoirUnion F := by
  intro h
  rcases Finset.mem_biUnion.mp h with ⟨⟨p, e⟩, hpe, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
  have hinfo := mem_activePairs.mp hpe
  have hp3 : 3 ≤ p := hinfo.2.1
  have he1 : 1 ≤ e := hinfo.2.2.2.1
  have hm1 : 1 ≤ m := F.mem_pos (p, e) hpe m hm
  have h3 : 3 ≤ p ^ e * m := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he1
      _ ≤ p ^ e * m := Nat.le_mul_of_pos_right _ (by omega)
  rw [heq] at h3
  omega

lemma reservoirSet_pairwiseDisjoint {N y : ℕ} (F : ClearingFamily N y) :
    Set.PairwiseDisjoint (activePairs N y : Set (ℕ × ℕ))
      (fun pe => reservoirSet F pe.1 pe.2) := by
  intro ⟨p₁, e₁⟩ h₁ ⟨p₂, e₂⟩ h₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
  rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, heq⟩
  have hp₁ := (mem_activePairs.mp h₁).1
  have he₁ := (mem_activePairs.mp h₁).2.2.2.1
  have hp₂ := (mem_activePairs.mp h₂).1
  have he₂ := (mem_activePairs.mp h₂).2.2.2.1
  have h12 : p₁ ≤ p₂ := by
    apply reservoir_prime_le F h₂ hm₂ hp₁
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) m₁
  have h21 : p₂ ≤ p₁ := by
    apply reservoir_prime_le F h₁ hm₁ hp₂
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p₂ (by omega)) m₂
  have hp_eq : p₁ = p₂ := le_antisymm h12 h21
  subst hp_eq
  have hnd₁ : ¬ p₁ ∣ m₁ := reservoir_not_dvd F h₁ hm₁
  have hnd₂ : ¬ p₁ ∣ m₂ := reservoir_not_dvd F h₂ hm₂
  have he_eq : e₁ = e₂ := by
    by_contra hne_e
    rcases lt_or_gt_of_ne hne_e with hlt | hgt
    · have hdvd : p₁ ^ (e₁ + 1) ∣ p₁ ^ e₁ * m₁ := by
        rw [← heq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p₁ hlt) m₂
      rw [pow_succ] at hdvd
      exact hnd₁ ((Nat.mul_dvd_mul_iff_left (pow_pos hp₁.pos e₁)).mp hdvd)
    · have hdvd : p₁ ^ (e₂ + 1) ∣ p₁ ^ e₂ * m₂ := by
        rw [heq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p₁ hgt) m₁
      rw [pow_succ] at hdvd
      exact hnd₂ ((Nat.mul_dvd_mul_iff_left (pow_pos hp₁.pos e₂)).mp hdvd)
  exact hne (Prod.ext rfl he_eq)

/-! ### Rational `p`-adic denominator algebra -/

private lemma den_dvd_of_eq_div {q : ℚ} {a : ℤ} {b : ℕ} (h : q = (a : ℚ) / (b : ℚ)) :
    q.den ∣ b := by
  have h' : q = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]
    simpa using h
  rw [h']
  exact Int.ofNat_dvd.mp (Rat.den_dvd a (b : ℤ))

private lemma not_dvd_den_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x + y).den := by
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  have hdvd : (x + y).den ∣ x.den * y.den := den_dvd_of_eq_div hxy
  intro h
  have hmul : p ∣ x.den * y.den := dvd_trans h hdvd
  rcases hp.dvd_mul.mp hmul with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma not_dvd_den_neg {p : ℕ} {x : ℚ} (hx : ¬ p ∣ x.den) : ¬ p ∣ (-x).den := by
  simpa [Rat.neg_den] using hx

private lemma not_dvd_den_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x - y).den := by
  rw [sub_eq_add_neg]
  exact not_dvd_den_add hp hx (not_dvd_den_neg hy)

private lemma not_dvd_den_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ S, f i).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_dvd_den_add hp
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma not_dvd_den_inv_nat {p n : ℕ} (hnd : ¬ p ∣ n) : ¬ p ∣ ((1 : ℚ) / n).den := by
  have hdvd : ((1 : ℚ) / n).den ∣ n := den_dvd_of_eq_div (a := 1) (by simp)
  exact fun h => hnd (dvd_trans h hdvd)

private lemma not_pow_dvd_den_iff {p k : ℕ} (hp : p.Prime) (s : ℚ) :
    ¬ p ^ (k + 1) ∣ s.den ↔ ¬ p ∣ (s * (p : ℚ) ^ k).den := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hnd
    set v := padicValNat p s.den
    have hv_le : v ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hnd (dvd_trans (pow_dvd_pow p hlt) pow_padicValNat_dvd)
    have hpow_dvd : p ^ v ∣ s.den := pow_padicValNat_dvd
    rcases hpow_dvd with ⟨d', hd'⟩
    have hd'_nd : ¬ p ∣ d' := by
      intro hpd'
      have : p ^ (v + 1) ∣ s.den := by
        rw [hd', pow_succ]
        rcases hpd' with ⟨c, rfl⟩
        exact ⟨c, by ring⟩
      have hle : v + 1 ≤ v := padicValNat_dvd_iff_le s.den_nz |>.mp this
      omega
    have hmul : s * (p : ℚ) ^ k =
        ((s.num * ((p ^ (k - v) : ℕ) : ℤ) : ℤ) : ℚ) / (d' : ℚ) := by
      have hd'_ne : (d' : ℚ) ≠ 0 := by
        intro h0
        have : d' = 0 := Nat.cast_eq_zero.mp h0
        rw [this, mul_zero] at hd'
        exact s.den_nz hd'
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      conv_lhs => rw [← Rat.num_div_den s, hd']
      have hsplit : (p : ℚ) ^ k = (p : ℚ) ^ v * (p : ℚ) ^ (k - v) := by
        rw [← pow_add, Nat.add_sub_cancel' hv_le]
      push_cast
      rw [hsplit]
      field_simp
    have hdvd : (s * (p : ℚ) ^ k).den ∣ d' := den_dvd_of_eq_div hmul
    exact fun h => hd'_nd (dvd_trans h hdvd)
  · intro hnd hdvd
    rcases hdvd with ⟨d', hd'⟩
    set q := s * (p : ℚ) ^ k
    have hq_eq : q = (s.num : ℚ) / ((p * d' : ℕ) : ℚ) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd'_ne : (d' : ℚ) ≠ 0 := by
        intro h0
        have : d' = 0 := Nat.cast_eq_zero.mp h0
        rw [this, mul_zero] at hd'
        exact s.den_nz hd'
      show s * (p : ℚ) ^ k = _
      conv_lhs => rw [← Rat.num_div_den s, hd', pow_succ]
      push_cast
      field_simp
    have hcross : (q.num : ℚ) * ((p * d' : ℕ) : ℚ) = (s.num : ℚ) * (q.den : ℚ) := by
      have hpd_ne : ((p * d' : ℕ) : ℚ) ≠ 0 := by
        intro h0
        have h0' : p * d' = 0 := Nat.cast_eq_zero.mp h0
        rcases mul_eq_zero.mp h0' with h1 | h2
        · exact hp.ne_zero h1
        · rw [h2, mul_zero] at hd'
          exact s.den_nz hd'
      have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (s.num : ℚ) / ((p * d' : ℕ) : ℚ) := by
        rw [Rat.num_div_den, hq_eq]
      field_simp at h1
      linarith
    have hcrossZ : q.num * ((p * d' : ℕ) : ℤ) = s.num * (q.den : ℤ) := by
      exact_mod_cast hcross
    have hp_dvd_rhs : (p : ℤ) ∣ s.num * (q.den : ℤ) := by
      rw [← hcrossZ]
      refine ⟨q.num * (d' : ℤ), ?_⟩
      push_cast
      ring
    have hp_dvd_nat : p ∣ s.num.natAbs * q.den := by
      have h1 : p ∣ (s.num * (q.den : ℤ)).natAbs := Int.ofNat_dvd_left.mp hp_dvd_rhs
      simpa [Int.natAbs_mul] using h1
    rcases hp.dvd_mul.mp hp_dvd_nat with h1 | h2
    · have hp_dvd_sden : p ∣ s.den := by
        rw [hd']
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d'
      have hcop := s.reduced
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hp_dvd_sden)
    · exact hnd h2

/-- Reduction of a `p`-integral rational to `ZMod p`. -/
private def ratToZMod (p : ℕ) (x : ℚ) : ZMod p :=
  (x.num : ZMod p) * ((x.den : ZMod p)⁻¹)

private lemma zmod_cast_ne_zero_of_not_dvd {p n : ℕ} (hnd : ¬ p ∣ n) : (n : ZMod p) ≠ 0 := by
  intro h
  exact hnd ((ZMod.natCast_eq_zero_iff n p).mp h)

private lemma ratToZMod_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ratToZMod p (x + y) = ratToZMod p x + ratToZMod p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hxy := not_dvd_den_add hp hx hy
  have hxd : (x.den : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_not_dvd hx
  have hyd : (y.den : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_not_dvd hy
  have hxyd : ((x + y).den : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_not_dvd hxy
  have hrat : ((x + y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
    have h1 : ((x + y).num : ℚ) / ((x + y).den : ℚ) =
        (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ) := by
      simp [Rat.num_div_den]
    have hxdQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hydQ : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hxydQ : ((x + y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x + y).den_nz
    field_simp at h1
    linarith
  have hZ : (x + y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    exact_mod_cast hrat
  have hmod : ((x + y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p) =
      ((x.num : ZMod p) * (y.den : ZMod p) + (y.num : ZMod p) * (x.den : ZMod p)) *
        ((x + y).den : ZMod p) := by
    have hcast := congr_arg (Int.cast (R := ZMod p)) hZ
    simpa using hcast
  simp only [ratToZMod]
  field_simp [hxd, hyd, hxyd]
  linear_combination hmod

private lemma ratToZMod_neg {p : ℕ} (x : ℚ) : ratToZMod p (-x) = -ratToZMod p x := by
  simp [ratToZMod, Rat.neg_num, Rat.neg_den]

private lemma ratToZMod_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ratToZMod p (x - y) = ratToZMod p x - ratToZMod p y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ratToZMod_add hp hx (not_dvd_den_neg hy), ratToZMod_neg]

private lemma ratToZMod_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, ¬ p ∣ (f i).den) :
    ratToZMod p (∑ i ∈ S, f i) = ∑ i ∈ S, ratToZMod p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ratToZMod]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [ratToZMod_add hp (hf a (Finset.mem_insert_self a s))
      (not_dvd_den_sum hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma ratToZMod_inv_nat {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (_hnd : ¬ p ∣ m) :
    ratToZMod p ((1 : ℚ) / m) = (m : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_ne : m ≠ 0 := by omega
  have hsign : (m : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  simp [ratToZMod, hm_ne, hsign]

/-- Single-step pole cancellation at prime power `p^e`. -/
private lemma cancel_pole_step {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {s : ℚ}
    (hs : ¬ p ^ (e + 1) ∣ s.den) {S : Finset ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ ¬ p ∣ m)
    (hcov : ∑ m ∈ S, ((m : ZMod p)⁻¹) = ratToZMod p (s * (p : ℚ) ^ e)) :
    ¬ p ^ e ∣ (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩
  set u : ℚ := s * (p : ℚ) ^ e
  have hu : ¬ p ∣ u.den := (not_pow_dvd_den_iff hp s).mp hs
  set v : ℚ := ∑ m ∈ S, (1 : ℚ) / m
  have hv : ¬ p ∣ v.den :=
    not_dvd_den_sum hp S (fun m => (1 : ℚ) / m) (fun m hm => not_dvd_den_inv_nat (hS m hm).2)
  set w : ℚ := u - v
  have hw : ¬ p ∣ w.den := not_dvd_den_sub hp hu hv
  have hw_mod : ratToZMod p w = 0 := by
    rw [ratToZMod_sub hp hu hv]
    have hv_mod : ratToZMod p v = ∑ m ∈ S, ((m : ZMod p)⁻¹) := by
      rw [ratToZMod_sum hp S _ (fun m hm => not_dvd_den_inv_nat (hS m hm).2)]
      apply Finset.sum_congr rfl
      intro m hm
      exact ratToZMod_inv_nat hp (hS m hm).1 (hS m hm).2
    rw [hv_mod, hcov, sub_self]
  have hw_num_zero : (w.num : ZMod p) = 0 := by
    have hwd : (w.den : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_not_dvd hw
    have h0 : (w.num : ZMod p) * (w.den : ZMod p)⁻¹ = 0 := hw_mod
    have := congr_arg (· * (w.den : ZMod p)) h0
    simpa [mul_assoc, inv_mul_cancel₀ hwd] using this
  have hp_dvd_wnum : (p : ℤ) ∣ w.num := (ZMod.intCast_zmod_eq_zero_iff_dvd w.num p).mp hw_num_zero
  rcases hp_dvd_wnum with ⟨a', ha'⟩
  have hrel : (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ (e - 1) =
      (a' : ℚ) / (w.den : ℚ) := by
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    have hsum_eq : (∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ e = v := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hS m hm).1; omega)
      push_cast
      field_simp
    have hw_eq : (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ (e - 1) * (p : ℚ) =
        w := by
      rw [mul_assoc, ← hpow, sub_mul, hsum_eq]
    have hw_div : w = (a' : ℚ) * (p : ℚ) / (w.den : ℚ) := by
      calc w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
        _ = ((p * a' : ℤ) : ℚ) / (w.den : ℚ) := by rw [ha']
        _ = (a' : ℚ) * (p : ℚ) / (w.den : ℚ) := by push_cast; ring
    have h1 : (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ (e - 1) * (p : ℚ) =
        (a' : ℚ) / (w.den : ℚ) * (p : ℚ) := by
      calc (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ (e - 1) * (p : ℚ)
          = w := hw_eq
        _ = (a' : ℚ) * (p : ℚ) / (w.den : ℚ) := hw_div
        _ = (a' : ℚ) / (w.den : ℚ) * (p : ℚ) := by ring
    exact mul_right_cancel₀ hp_ne h1
  have hnot_p : ¬ p ∣ ((s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (p : ℚ) ^ (e - 1)).den :=
    fun h => hw (dvd_trans h (den_dvd_of_eq_div hrel))
  have hiff := (not_pow_dvd_den_iff hp (s - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) (k := e - 1)).mpr
    hnot_p
  rwa [Nat.sub_add_cancel he] at hiff

/-! ### Reverse-lexicographic odd-prime-power clearing -/

/-- Descending lexicographic order relation on `ℕ × ℕ`. -/
private def descLex (a b : ℕ × ℕ) : Prop :=
  b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)

private instance : DecidableRel descLex := fun a b =>
  inferInstanceAs (Decidable (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)))

private lemma descLex_refl (a : ℕ × ℕ) : descLex a a := Or.inr ⟨rfl, le_rfl⟩

private lemma descLex_trans {a b c : ℕ × ℕ} (hab : descLex a b) (hbc : descLex b c) :
    descLex a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h3 h1)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h3.trans h1, le_trans h4 h2⟩

private lemma descLex_total (a b : ℕ × ℕ) : descLex a b ∨ descLex b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a.2 b.2 with h2 | h2
    · exact Or.inr (Or.inr ⟨h, h2⟩)
    · exact Or.inl (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inl (Or.inl h)

private lemma descLex_antisymm {a b : ℕ × ℕ} (hab : descLex a b) (hba : descLex b a) : a = b := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact Prod.ext h1.symm (le_antisymm h4 h2)

/-- Strict descending lex order on distinct elements. -/
private lemma descLex_strict {a b : ℕ × ℕ} (h : descLex a b) (hne : a ≠ b) :
    b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 < a.2) := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, lt_of_le_of_ne h2 ?_⟩
    intro heq
    exact hne (Prod.ext h1.symm heq.symm)

/-- Clearing along a prefix of the descending-lex sorted list of `activePairs N y`. -/
private lemma clear_prefix {N y : ℕ} (F : ClearingFamily N y)
    {W : Finset ℕ} (hUW : reservoirUnion F ⊆ W) (hWbase : W ⊆ basePool N y) :
    ∀ L : List (ℕ × ℕ),
      L.Nodup →
      (∀ pe ∈ L, pe ∈ activePairs N y) →
      L.Pairwise descLex →
      (∀ pe ∈ activePairs N y, ∀ pe' ∈ L, descLex pe pe' → pe ∈ L) →
      ∃ C ⊆ W,
        W \ C ⊆ L.toFinset.biUnion (fun pe => reservoirSet F pe.1 pe.2) ∧
        ∀ pe ∈ L, ¬ pe.1 ^ pe.2 ∣ (∑ n ∈ C, (1 : ℚ) / n).den := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ _ _
    exact ⟨W, Finset.Subset.rfl, by simp, by simp⟩
  | append_singleton L₁ pe ih =>
    intro hnodup hsub hpair hdown
    have hnodup₁ : L₁.Nodup := (List.nodup_append.mp hnodup).1
    have hpe_not_mem : pe ∉ L₁ := by
      have hdisj := (List.nodup_append.mp hnodup).2.2
      exact fun h => hdisj pe h pe (List.mem_singleton_self pe) rfl
    have hsub₁ : ∀ x ∈ L₁, x ∈ activePairs N y :=
      fun x hx => hsub x (List.mem_append_left _ hx)
    have hpe_act : pe ∈ activePairs N y := hsub pe (List.mem_append_right _ (List.mem_singleton_self pe))
    have hpair₁ : L₁.Pairwise descLex := (List.pairwise_append.mp hpair).1
    have hpair_pe : ∀ x ∈ L₁, descLex x pe := by
      intro x hx
      exact (List.pairwise_append.mp hpair).2.2 x hx pe (List.mem_singleton_self pe)
    have hdown₁ : ∀ x ∈ activePairs N y, ∀ y' ∈ L₁, descLex x y' → x ∈ L₁ := by
      intro x hx y' hy' hxy'
      have hx_in : x ∈ L₁ ++ [pe] :=
        hdown x hx y' (List.mem_append_left _ hy') hxy'
      rcases List.mem_append.mp hx_in with hx1 | hx2
      · exact hx1
      · rw [List.mem_singleton] at hx2
        subst x
        have hpe_y' : descLex y' pe := hpair_pe y' hy'
        have heq : pe = y' := descLex_antisymm hxy' hpe_y'
        exact absurd (heq ▸ hy') hpe_not_mem
    rcases ih hnodup₁ hsub₁ hpair₁ hdown₁ with ⟨C₁, hC₁W, hdiff₁, hclear₁⟩
    rcases pe with ⟨p, e⟩
    have hinfo := mem_activePairs.mp hpe_act
    rcases hinfo with ⟨hp, hp3, hpy, he1, -, -⟩
    -- First show `reservoirSet F p e ⊆ C₁`.
    have hres_sub_C₁ : reservoirSet F p e ⊆ C₁ := by
      intro n hn
      have hnW : n ∈ W := hUW (Finset.mem_biUnion.mpr ⟨(p, e), hpe_act, hn⟩)
      by_contra hnC₁
      have hndiff : n ∈ W \ C₁ := Finset.mem_sdiff.mpr ⟨hnW, hnC₁⟩
      have hnbi := hdiff₁ hndiff
      rcases Finset.mem_biUnion.mp hnbi with ⟨pe', hpe'L₁, hnpe'⟩
      have hpe'L₁' : pe' ∈ L₁ := List.mem_toFinset.mp hpe'L₁
      have hne : (p, e) ≠ pe' := fun heq => hpe_not_mem (heq ▸ hpe'L₁')
      have hdisj := reservoirSet_pairwiseDisjoint F hpe_act (hsub₁ pe' hpe'L₁') hne
      exact Finset.disjoint_left.mp hdisj hn hnpe'
    -- Show `¬ p ^ (e + 1) ∣ (∑ n ∈ C₁, (1 : ℚ) / n).den`.
    set s₁ : ℚ := ∑ n ∈ C₁, (1 : ℚ) / n
    have hpow_next : ¬ p ^ (e + 1) ∣ s₁.den := by
      by_cases hnext : (p, e + 1) ∈ activePairs N y
      · have hmemL₁ : (p, e + 1) ∈ L₁ := by
          have hmem : (p, e + 1) ∈ L₁ ++ [(p, e)] :=
            hdown (p, e + 1) hnext (p, e) (List.mem_append_right _ (List.mem_singleton_self _))
              (Or.inr ⟨rfl, Nat.le_succ e⟩)
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · simp at h2
        exact hclear₁ (p, e + 1) hmemL₁
      · -- No element of `C₁ ⊆ basePool N y` is divisible by `p ^ (e + 1)`.
        have hnd_each : ∀ n ∈ C₁, ¬ p ^ (e + 1) ∣ n := by
          intro n hn hdvd
          have hnbase : n ∈ basePool N y := hWbase (hC₁W hn)
          have hnIcc : n ∈ Finset.Icc 1 N := basePool_subset_Icc N y hnbase
          rw [Finset.mem_Icc] at hnIcc
          have hleN : p ^ (e + 1) ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hnIcc.2
          have hgt : N < p ^ (e + 2) := by
            by_contra hle2
            push Not at hle2
            exact hnext (mem_activePairs.mpr ⟨hp, hp3, hpy, by omega, hleN, Or.inr hle2⟩)
          have hforb : n ∈ forbiddenPowSet N y :=
            mem_forbiddenPowSet.mpr ⟨hnIcc.1, hnIcc.2, p, e + 1, hp, hp3, hpy, by omega, hleN, hgt, hdvd⟩
          simp only [basePool, Finset.mem_sdiff, Finset.mem_union] at hnbase
          exact hnbase.2 (Or.inr hforb)
        have hmul_sum : s₁ * (p : ℚ) ^ e = ∑ n ∈ C₁, ((1 : ℚ) / n * (p : ℚ) ^ e) := by
          rw [Finset.sum_mul]
        have hnot_p : ¬ p ∣ (s₁ * (p : ℚ) ^ e).den := by
          rw [hmul_sum]
          apply not_dvd_den_sum hp
          intro n hn
          have hnd : ¬ p ^ (e + 1) ∣ n := hnd_each n hn
          have h1 : ¬ p ^ (e + 1) ∣ ((1 : ℚ) / n).den := by
            intro h
            exact hnd (dvd_trans h (den_dvd_of_eq_div (a := 1) (by simp)))
          exact (not_pow_dvd_den_iff hp ((1 : ℚ) / n)).mp h1
        exact (not_pow_dvd_den_iff hp s₁).mpr hnot_p
    -- Pick the covering subset `S ⊆ F.res p e`.
    rcases F.covers (p, e) hpe_act (ratToZMod p (s₁ * (p : ℚ) ^ e)) with ⟨S, hSsub, hScov⟩
    set S' : Finset ℕ := S.image (fun m => p ^ e * m)
    have hS'_sub_res : S' ⊆ reservoirSet F p e := Finset.image_subset_image hSsub
    have hS'_sub_C₁ : S' ⊆ C₁ := Finset.Subset.trans hS'_sub_res hres_sub_C₁
    set C₂ : Finset ℕ := C₁ \ S'
    have hC₂W : C₂ ⊆ W := Finset.Subset.trans Finset.sdiff_subset hC₁W
    have hsum_img : ∑ n ∈ S', (1 : ℚ) / n = ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hab
    have hsum_C₂ : ∑ n ∈ C₂, (1 : ℚ) / n =
        s₁ - ∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ) := by
      rw [← hsum_img]
      have := Finset.sum_sdiff (f := fun n : ℕ => (1 : ℚ) / n) hS'_sub_C₁
      linarith
    have hcleared_pe : ¬ p ^ e ∣ (∑ n ∈ C₂, (1 : ℚ) / n).den := by
      rw [hsum_C₂]
      exact cancel_pole_step hp he1 hpow_next
        (fun m hm => ⟨F.mem_pos (p, e) hpe_act m (hSsub hm),
          reservoir_not_dvd F hpe_act (hSsub hm)⟩)
        hScov
    refine ⟨C₂, hC₂W, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_sdiff] at hn
      by_cases hnC₁ : n ∈ C₁
      · have hnS' : n ∈ S' := by
          by_contra hnot
          exact hn.2 (Finset.mem_sdiff.mpr ⟨hnC₁, hnot⟩)
        exact Finset.mem_biUnion.mpr ⟨(p, e),
          List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)),
          hS'_sub_res hnS'⟩
      · have hbi := hdiff₁ (Finset.mem_sdiff.mpr ⟨hn.1, hnC₁⟩)
        rcases Finset.mem_biUnion.mp hbi with ⟨pe', hpe', hmem⟩
        exact Finset.mem_biUnion.mpr ⟨pe',
          List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hpe')), hmem⟩
    · intro pe' hpe'
      rcases List.mem_append.mp hpe' with h1 | h2
      · have hne : pe' ≠ (p, e) := fun heq => hpe_not_mem (heq ▸ h1)
        have hstrict := descLex_strict (hpair_pe pe' h1) hne
        rcases hstrict with hqgt | ⟨hqeq, hfgt⟩
        · -- `pe'.1 > p`: every element of `S'` has all prime factors `≤ p < pe'.1`.
          rcases pe' with ⟨q, f⟩
          have hqinfo := mem_activePairs.mp (hsub₁ (q, f) h1)
          have hq : q.Prime := hqinfo.1
          have hf1 : 1 ≤ f := hqinfo.2.2.2.1
          have hnd_S' : ¬ q ∣ (∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)).den := by
            apply not_dvd_den_sum hq
            intro m hm
            apply not_dvd_den_inv_nat
            intro hdvd
            have hqp := reservoir_prime_le F hpe_act (hSsub hm) hq hdvd
            omega
          have hq_old : ¬ q ∣ (s₁ * (q : ℚ) ^ (f - 1)).den := by
            have := hclear₁ (q, f) h1
            have h1' : ¬ q ^ ((f - 1) + 1) ∣ s₁.den := by rwa [Nat.sub_add_cancel hf1]
            exact (not_pow_dvd_den_iff hq s₁).mp h1'
          have hq_S' : ¬ q ∣ ((∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)) * (q : ℚ) ^ (f - 1)).den := by
            have hpow_nd : ¬ q ^ ((f - 1) + 1) ∣ (∑ m ∈ S, (1 : ℚ) / ((p ^ e * m : ℕ) : ℚ)).den :=
              fun hd => hnd_S' (dvd_trans (dvd_pow_self q (by omega)) hd)
            exact (not_pow_dvd_den_iff hq _).mp hpow_nd
          have hq_diff : ¬ q ∣ ((∑ n ∈ C₂, (1 : ℚ) / n) * (q : ℚ) ^ (f - 1)).den := by
            rw [hsum_C₂, sub_mul]
            exact not_dvd_den_sub hq hq_old hq_S'
          have hfinal := (not_pow_dvd_den_iff hq (∑ n ∈ C₂, (1 : ℚ) / n) (k := f - 1)).mpr hq_diff
          rwa [Nat.sub_add_cancel hf1] at hfinal
        · -- `pe'.1 = p` and `pe'.2 > e`: `p ^ e ∣ p ^ pe'.2`.
          rcases pe' with ⟨q, f⟩
          dsimp at hqeq hfgt
          rw [← hqeq]
          exact fun hd => hcleared_pe (dvd_trans (pow_dvd_pow p (le_of_lt hfgt)) hd)
      · rw [List.mem_singleton] at h2
        subst h2
        exact hcleared_pe

/-- Main odd-prime-power clearing lemma: given any `W` with `reservoirUnion F ⊆ W ⊆ basePool N y`,
we can delete a subset of `reservoirUnion F` to obtain `C ⊆ W` whose harmonic sum has denominator
dividing `2 ^ (Nat.log 2 N)`. -/
theorem exists_cleared_subset {N y : ℕ} (hy : y ≤ N) (F : ClearingFamily N y)
    {W : Finset ℕ} (hUW : reservoirUnion F ⊆ W) (hWbase : W ⊆ basePool N y) :
    ∃ C ⊆ W,
      W \ C ⊆ reservoirUnion F ∧
      (∑ n ∈ C, (1 : ℚ) / n).den ∣ 2 ^ Nat.log 2 N := by
  have : Std.Total descLex := ⟨descLex_total⟩
  have : IsTrans (ℕ × ℕ) descLex := ⟨fun _ _ _ => descLex_trans⟩
  have : Std.Antisymm descLex := ⟨fun _ _ => descLex_antisymm⟩
  let L : List (ℕ × ℕ) := (activePairs N y).sort descLex
  have hnodup : L.Nodup := (activePairs N y).sort_nodup descLex
  have hmem_L : ∀ pe, pe ∈ L ↔ pe ∈ activePairs N y := fun pe =>
    Finset.mem_sort descLex
  have hpair : L.Pairwise descLex := Finset.pairwise_sort (activePairs N y) descLex
  rcases clear_prefix F hUW hWbase L hnodup (fun pe h => (hmem_L pe).mp h) hpair
      (fun pe hpe _ _ _ => (hmem_L pe).mpr hpe) with ⟨C, hCW, hdiff, hclear⟩
  refine ⟨C, hCW, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_biUnion.mp (hdiff hn) with ⟨pe, hpeL, hmem⟩
    exact Finset.mem_biUnion.mpr ⟨pe, (hmem_L pe).mp (List.mem_toFinset.mp hpeL), hmem⟩
  · set s : ℚ := ∑ n ∈ C, (1 : ℚ) / n
    -- Step 1: No odd prime divides `s.den`.
    have hno_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ s.den := by
      intro p hp hp2
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      by_cases hpy : p ≤ y
      · have hpe : (p, 1) ∈ activePairs N y :=
          mem_activePairs.mpr ⟨hp, hp3, hpy, le_rfl, by simpa using le_trans hpy hy, Or.inl rfl⟩
        have h1 := hclear (p, 1) ((hmem_L (p, 1)).mpr hpe)
        simpa using h1
      · push Not at hpy
        apply not_dvd_den_sum hp
        intro n hn
        apply not_dvd_den_inv_nat
        intro hdvd
        have hnbase : n ∈ basePool N y := hWbase (hCW hn)
        have hnIcc := Finset.mem_Icc.mp (basePool_subset_Icc N y hnbase)
        have hskip : n ∈ skippedSet N y := mem_skippedSet.mpr ⟨hnIcc.1, hnIcc.2, p, hp, hpy, hdvd⟩
        simp only [basePool, Finset.mem_sdiff, Finset.mem_union] at hnbase
        exact hnbase.2 (Or.inl (Or.inr hskip))
    -- Step 2: `¬ 2 ^ (Nat.log 2 N + 1) ∣ s.den`.
    have h2_bound : ¬ 2 ^ (Nat.log 2 N + 1) ∣ s.den := by
      have hmul : s * (2 : ℚ) ^ Nat.log 2 N =
          ∑ n ∈ C, ((1 : ℚ) / n * (2 : ℚ) ^ Nat.log 2 N) := Finset.sum_mul _ _ _
      have hnot2 : ¬ 2 ∣ (s * (2 : ℚ) ^ Nat.log 2 N).den := by
        rw [hmul]
        apply not_dvd_den_sum Nat.prime_two
        intro n hn
        have hnIcc := Finset.mem_Icc.mp (basePool_subset_Icc N y (hWbase (hCW hn)))
        have hnd : ¬ 2 ^ (Nat.log 2 N + 1) ∣ n := by
          intro hd
          have hle := Nat.le_of_dvd (by omega) hd
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
          omega
        have h1 : ¬ 2 ^ (Nat.log 2 N + 1) ∣ ((1 : ℚ) / n).den := by
          intro h
          exact hnd (dvd_trans h (den_dvd_of_eq_div (a := 1) (by simp)))
        exact (not_pow_dvd_den_iff Nat.prime_two ((1 : ℚ) / n)).mp h1
      exact (not_pow_dvd_den_iff Nat.prime_two s).mpr hnot2
    -- Step 3: Since `s.den` has only `2` as a possible prime factor, `s.den = 2 ^ v` with `v ≤ log 2 N`.
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set v := padicValNat 2 s.den
    have hv_le : v ≤ Nat.log 2 N := by
      by_contra hlt
      push Not at hlt
      exact h2_bound (dvd_trans (pow_dvd_pow 2 hlt) pow_padicValNat_dvd)
    have hsden_eq : s.den = 2 ^ v := by
      rcases pow_padicValNat_dvd (p := 2) (n := s.den) with ⟨d', hd'⟩
      have hd'_pos : 0 < d' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hd'; exact s.den_nz hd')
      have hd'_eq_one : d' = 1 := by
        by_contra hne1
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_sden : q ∣ s.den := hd' ▸ dvd_mul_of_dvd_right hqdvd _
        by_cases hq2 : q = 2
        · subst hq2
          have : 2 ^ (v + 1) ∣ s.den := by
            rw [hd', pow_succ]
            rcases hqdvd with ⟨c, rfl⟩
            exact ⟨c, by ring⟩
          have hle := (padicValNat_dvd_iff_le s.den_nz).mp this
          omega
        · exact hno_odd q hq hq2 hq_sden
      rw [hd', hd'_eq_one, mul_one]
    rw [hsden_eq]
    exact pow_dvd_pow 2 hv_le

/-! ### Dyadic `{2, 4, …, 2^B}` finish lemma -/

lemma sum_pow2_Icc (B : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, (1 : ℝ) / (2 : ℝ) ^ j = 1 - 1 / (2 : ℝ) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hIcc : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : B + 1 ∉ Finset.Icc 1 B := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    rw [pow_succ]
    ring

lemma sum_pow2Set (N : ℕ) :
    ∑ n ∈ pow2Set N, (1 : ℝ) / (n : ℝ) = 1 - 1 / (2 : ℝ) ^ Nat.log 2 N := by
  unfold pow2Set
  rw [Finset.sum_image]
  · simpa using sum_pow2_Icc (Nat.log 2 N)
  · intro a _ b _ hab
    exact Nat.pow_right_injective (by norm_num) hab

lemma exists_pow2_Icc_sum (B : ℕ) :
    ∀ r : ℕ, r < 2 ^ B → ∃ J ⊆ Finset.Icc 1 B,
      ∑ j ∈ J, (1 : ℚ) / ((2 ^ j : ℕ) : ℚ) = (r : ℚ) / ((2 ^ B : ℕ) : ℚ) := by
  induction B with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ B ih =>
    intro r hr
    have hq_lt : r / 2 < 2 ^ B := by
      rw [pow_succ] at hr
      omega
    rcases ih (r / 2) hq_lt with ⟨J₀, hJ₀sub, hJ₀sum⟩
    have hsub_succ : J₀ ⊆ Finset.Icc 1 (B + 1) :=
      Finset.Subset.trans hJ₀sub (Finset.Icc_subset_Icc_right (Nat.le_succ B))
    have hnot : B + 1 ∉ J₀ := fun h => by
      have := Finset.mem_Icc.mp (hJ₀sub h)
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · refine ⟨J₀, hsub_succ, ?_⟩
      rw [hJ₀sum]
      have hr_eq : (r : ℚ) = 2 * ((r / 2 : ℕ) : ℚ) := by
        have : r = 2 * (r / 2) := by omega
        exact_mod_cast this
      rw [hr_eq, pow_succ]
      push_cast
      ring
    · refine ⟨insert (B + 1) J₀, Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hsub_succ, ?_⟩
      rw [Finset.sum_insert hnot, hJ₀sum]
      have hr_eq : (r : ℚ) = 2 * ((r / 2 : ℕ) : ℚ) + 1 := by
        have : r = 2 * (r / 2) + 1 := by omega
        exact_mod_cast this
      rw [hr_eq, pow_succ]
      push_cast
      ring

/-- Dyadic finish lemma: if `C ⊆ basePool N y` has sum `s` with `s.den ∣ 2^B` and
`k - 1 < s ≤ k`, then adding a subset of `pow2Set N` yields exact sum `k`. -/
theorem dyadic_finish {N y k : ℕ} {C : Finset ℕ} (hC : C ⊆ basePool N y)
    (hden : (∑ n ∈ C, (1 : ℚ) / n).den ∣ 2 ^ Nat.log 2 N)
    (hlo : ((k : ℝ) - 1) < ((∑ n ∈ C, (1 : ℚ) / n : ℚ) : ℝ))
    (hhi : ((∑ n ∈ C, (1 : ℚ) / n : ℚ) : ℝ) ≤ (k : ℝ)) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  set B := Nat.log 2 N
  set s : ℚ := ∑ n ∈ C, (1 : ℚ) / n
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg (fun n _ => by positivity)
  have hs_num_nonneg : 0 ≤ s.num := Rat.num_nonneg.mpr hs_nonneg
  rcases hden with ⟨c, hc⟩
  set a : ℕ := s.num.toNat * c
  have hs_eq : s = (a : ℚ) / ((2 ^ B : ℕ) : ℚ) := by
    have hs_num_eq : (s.num.toNat : ℚ) = (s.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hs_num_nonneg
    have hden_ne : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    have h2_ne : ((2 ^ B : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hcQ : ((2 ^ B : ℕ) : ℚ) = (s.den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    conv_lhs => rw [← Rat.num_div_den s]
    rw [show (a : ℚ) = (s.num : ℚ) * (c : ℚ) by simp [a, hs_num_eq], hcQ]
    have hc_ne : (c : ℚ) ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at hcQ
      exact h2_ne hcQ
    field_simp
  have hloQ : ((k : ℚ) - 1) < s := by exact_mod_cast hlo
  have hhiQ : s ≤ (k : ℚ) := by exact_mod_cast hhi
  rw [hs_eq] at hloQ hhiQ
  have h2pos : (0 : ℚ) < ((2 ^ B : ℕ) : ℚ) := by positivity
  have ha_le : a ≤ k * 2 ^ B := by
    have h1 : (a : ℚ) ≤ (k : ℚ) * ((2 ^ B : ℕ) : ℚ) := (div_le_iff₀ h2pos).mp hhiQ
    exact_mod_cast h1
  have ha_gt : k * 2 ^ B < a + 2 ^ B := by
    have h1 : ((k : ℚ) - 1) * ((2 ^ B : ℕ) : ℚ) < (a : ℚ) := (lt_div_iff₀ h2pos).mp hloQ
    have h2 : (k : ℚ) * ((2 ^ B : ℕ) : ℚ) < (a : ℚ) + ((2 ^ B : ℕ) : ℚ) := by linarith
    exact_mod_cast h2
  set r : ℕ := k * 2 ^ B - a
  have hr_lt : r < 2 ^ B := by omega
  rcases exists_pow2_Icc_sum B r hr_lt with ⟨J, hJsub, hJsum⟩
  set T : Finset ℕ := J.image (fun j => 2 ^ j)
  have hT_pow2 : T ⊆ pow2Set N := Finset.image_subset_image hJsub
  have hT_Icc : T ⊆ Finset.Icc 1 N := Finset.Subset.trans hT_pow2 (pow2Set_subset_Icc N)
  have hC_Icc : C ⊆ Finset.Icc 1 N := Finset.Subset.trans hC (basePool_subset_Icc N y)
  have hdisj : Disjoint C T := by
    rw [Finset.disjoint_left]
    intro n hnC hnT
    have hnbase := hC hnC
    simp only [basePool, Finset.mem_sdiff, Finset.mem_union] at hnbase
    exact hnbase.2 (Or.inl (Or.inl (hT_pow2 hnT)))
  have hT_sum : ∑ n ∈ T, (1 : ℚ) / n = (r : ℚ) / ((2 ^ B : ℕ) : ℚ) := by
    rw [Finset.sum_image]
    · exact hJsum
    · intro i _ j _ hij
      exact Nat.pow_right_injective (by norm_num) hij
  refine ⟨C ∪ T, Finset.union_subset hC_Icc hT_Icc, ?_⟩
  rw [Finset.sum_union hdisj]
  change s + ∑ n ∈ T, (1 : ℚ) / n = (k : ℚ)
  rw [hs_eq, hT_sum, ← add_div]
  have har : ((a : ℚ) + (r : ℚ)) = (k : ℚ) * ((2 ^ B : ℕ) : ℚ) := by
    have : a + r = k * 2 ^ B := by omega
    exact_mod_cast this
  rw [har, mul_div_cancel_right₀ _ h2pos.ne']

/-! ### Harmonic sum helper and Discrete IVT main theorem -/

private lemma harmonic_eq_sum_Icc (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  have hQ : harmonic N = ∑ n ∈ Finset.Icc 1 N, (1 : ℚ) / (n : ℚ) := by
    rw [harmonic_eq_sum_Icc']
  rw [hQ]
  push_cast
  rfl
  where
    harmonic_eq_sum_Icc' (n : ℕ) : harmonic n = ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [harmonic_succ, ih, hIcc, Finset.sum_insert (by simp)]
        push_cast
        ring

private lemma rat_sum_cast_real (S : Finset ℕ) :
    ((∑ n ∈ S, (1 : ℚ) / n : ℚ) : ℝ) = ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
  push_cast
  rfl

/-- **Main Theorem (Abstract Clearing Engine + Discrete IVT):**
Given any `ClearingFamily N y` whose total reservoir harmonic sum is `< 2/3` and whose
available harmonic budget covers `k`, there exists `A ⊆ Finset.Icc 1 N` with
`∑ n ∈ A, (1 : ℚ) / n = k`. -/
theorem representable_of_clearingFamily {N y k : ℕ} (hN : 4 ≤ N) (hy : y ≤ N) (hk1 : 1 ≤ k)
    (F : ClearingFamily N y)
    (hR : ∑ n ∈ reservoirUnion F, (1 : ℝ) / n < (2 : ℝ) / 3)
    (hbudget : (k : ℝ) ≤ (harmonic N : ℝ) -
      (∑ n ∈ skippedSet N y, (1 : ℝ) / n +
       ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n +
       ∑ n ∈ reservoirUnion F, (1 : ℝ) / n)) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  -- Base case `k = 1`: take `A = {1}`.
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · refine ⟨{1}, ?_, by simp⟩
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  -- Now `2 ≤ k`.
  have hk2_le : 2 ≤ k := hk2
  set U := reservoirUnion F
  set E := basePool N y \ insert 1 U
  set xs : List ℕ := E.toList
  set m : ℕ := xs.length
  have h1base : 1 ∈ basePool N y := one_mem_basePool (by omega)
  have hUbase : U ⊆ basePool N y := reservoirUnion_subset_basePool F
  have h1notU : 1 ∉ U := one_not_mem_reservoirUnion F
  have hbase_eq : insert 1 U ∪ E = basePool N y := by
    rw [Finset.union_sdiff_of_subset (Finset.insert_subset h1base hUbase)]
  -- Define the growing chain `W t` from `insert 1 U` to `basePool N y`.
  let W : ℕ → Finset ℕ := fun t => insert 1 U ∪ (xs.take t).toFinset
  have hU_sub_W : ∀ t, U ⊆ W t := fun t =>
    Finset.Subset.trans (Finset.subset_insert 1 U) Finset.subset_union_left
  have hW_sub_base : ∀ t, W t ⊆ basePool N y := by
    intro t
    refine Finset.union_subset (Finset.insert_subset h1base hUbase) ?_
    intro n hn
    have hmemE : n ∈ E := Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hn))
    exact Finset.sdiff_subset hmemE
  -- Choose cleared subsets `C t ⊆ W t` for every `t`.
  have hC_exists : ∀ t, ∃ C ⊆ W t,
      W t \ C ⊆ U ∧ (∑ n ∈ C, (1 : ℚ) / n).den ∣ 2 ^ Nat.log 2 N :=
    fun t => exists_cleared_subset hy F (hU_sub_W t) (hW_sub_base t)
  choose C hCW hWdiff hCden using hC_exists
  let s : ℕ → ℝ := fun t => ((∑ n ∈ C t, (1 : ℚ) / n : ℚ) : ℝ)
  have hs_eq : ∀ t, s t = ∑ n ∈ C t, (1 : ℝ) / (n : ℝ) := fun t => rat_sum_cast_real (C t)
  -- (1) Lower bound at `t = m`: `s m > k - 1`.
  have hWm : W m = basePool N y := by
    have htake : (xs.take m).toFinset = E := by
      rw [List.take_length]
      ext n
      simp [xs]
    change insert 1 U ∪ (xs.take m).toFinset = basePool N y
    rw [htake, hbase_eq]
  have hsm : ((k : ℝ) - 1) < s m := by
    have hIcc_cover : Finset.Icc 1 N ⊆
        basePool N y ∪ (pow2Set N ∪ skippedSet N y ∪ forbiddenPowSet N y) := by
      intro n hn
      by_cases h : n ∈ pow2Set N ∪ skippedSet N y ∪ forbiddenPowSet N y
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, h⟩)
    have hharm_le : (harmonic N : ℝ) ≤
        ∑ n ∈ basePool N y, (1 : ℝ) / n +
        ∑ n ∈ pow2Set N, (1 : ℝ) / n +
        ∑ n ∈ skippedSet N y, (1 : ℝ) / n +
        ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n := by
      rw [harmonic_eq_sum_Icc]
      have hsum_union_le : ∀ A B : Finset ℕ,
          ∑ n ∈ A ∪ B, (1 : ℝ) / (n : ℝ) ≤
            ∑ n ∈ A, (1 : ℝ) / (n : ℝ) + ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
        intro A B
        have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
        have hnn : 0 ≤ ∑ n ∈ A ∩ B, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
        hIcc_cover (fun _ _ _ => by positivity)
      have h2 := hsum_union_le (basePool N y) (pow2Set N ∪ skippedSet N y ∪ forbiddenPowSet N y)
      have h3 := hsum_union_le (pow2Set N ∪ skippedSet N y) (forbiddenPowSet N y)
      have h4 := hsum_union_le (pow2Set N) (skippedSet N y)
      linarith
    have hCm_split : ∑ n ∈ basePool N y, (1 : ℝ) / n =
        s m + ∑ n ∈ basePool N y \ C m, (1 : ℝ) / n := by
      rw [hs_eq m, add_comm, Finset.sum_sdiff (hWm ▸ hCW m)]
    have hdiff_le : ∑ n ∈ basePool N y \ C m, (1 : ℝ) / n ≤ ∑ n ∈ U, (1 : ℝ) / n :=
      Finset.sum_le_sum_of_subset_of_nonneg (hWm ▸ hWdiff m) (fun _ _ _ => by positivity)
    have hpow2 : ∑ n ∈ pow2Set N, (1 : ℝ) / n = 1 - 1 / (2 : ℝ) ^ Nat.log 2 N := sum_pow2Set N
    have hpos_tail : (0 : ℝ) < 1 / (2 : ℝ) ^ Nat.log 2 N := by positivity
    linarith
  -- (2) Upper bound at `t = 0`: `s 0 ≤ k`.
  have hs0 : s 0 ≤ (k : ℝ) := by
    have hW0 : W 0 = insert 1 U := by simp [W]
    have hle : s 0 ≤ ∑ n ∈ insert 1 U, (1 : ℝ) / n := by
      rw [hs_eq 0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hW0 ▸ hCW 0) (fun _ _ _ => by positivity)
    rw [Finset.sum_insert h1notU] at hle
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_le
    simp only [Nat.cast_one, div_one] at hle
    linarith
  -- (3) Step bound: for `t < m`, `s (t + 1) - s t < 1`.
  have hstep : ∀ t < m, s (t + 1) - s t < 1 := by
    intro t ht
    have htake_succ : (xs.take (t + 1)).toFinset = insert xs[t] (xs.take t).toFinset := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_iff_getElem, List.length_take,
        List.getElem_take]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < t + 1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
        · exact Or.inr ⟨i, lt_min hlt (lt_trans hlt ht), rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨t, lt_min (Nat.lt_succ_self t) ht, rfl⟩
        · have h1 : i < t := lt_of_lt_of_le hi (Nat.min_le_left _ _)
          exact ⟨i, lt_min (Nat.lt_succ_of_lt h1) (lt_trans h1 ht), rfl⟩
    have hW_succ : W (t + 1) = insert xs[t] (W t) := by
      change insert 1 U ∪ (xs.take (t + 1)).toFinset = insert xs[t] (insert 1 U ∪ (xs.take t).toFinset)
      rw [htake_succ, Finset.union_insert]
    have hx_memE : xs[t] ∈ E := Finset.mem_toList.mp (List.getElem_mem ht)
    have hx_not_Wt : xs[t] ∉ W t := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Finset.mem_sdiff.mp hx_memE).2 h1
      · have hmem_take : xs[t] ∈ xs.take t := List.mem_toFinset.mp h2
        rcases List.mem_iff_getElem.mp hmem_take with ⟨i, hi, heqi⟩
        rw [List.length_take, Nat.min_eq_left (le_of_lt ht)] at hi
        rw [List.getElem_take] at heqi
        have hnodup_xs : xs.Nodup := Finset.nodup_toList E
        have hi_lt : i < xs.length := lt_trans hi ht
        have := (List.Nodup.getElem_inj_iff hnodup_xs).mp heqi
        omega
    have hx3 : 3 ≤ xs[t] := by
      have hxbase : xs[t] ∈ basePool N y := Finset.sdiff_subset hx_memE
      have hxne1 : xs[t] ≠ 1 := fun h =>
        (Finset.mem_sdiff.mp hx_memE).2 (h ▸ Finset.mem_insert_self 1 U)
      exact three_le_of_mem_basePool_ne_one (by omega) hxbase hxne1
    have hinv_le : (1 : ℝ) / (xs[t] : ℝ) ≤ (1 : ℝ) / 3 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hx3
    have hs_next_le : s (t + 1) ≤ ∑ n ∈ W t, (1 : ℝ) / n + (1 : ℝ) / (xs[t] : ℝ) := by
      rw [hs_eq (t + 1)]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
        (hCW (t + 1)) (fun _ _ _ => by positivity)
      rw [hW_succ, Finset.sum_insert hx_not_Wt] at h1
      linarith
    have hs_cur_ge : ∑ n ∈ W t, (1 : ℝ) / n - ∑ n ∈ U, (1 : ℝ) / n ≤ s t := by
      have hsplit : ∑ n ∈ W t, (1 : ℝ) / n = s t + ∑ n ∈ W t \ C t, (1 : ℝ) / n := by
        rw [hs_eq t, add_comm, Finset.sum_sdiff (hCW t)]
      have hdiff_le : ∑ n ∈ W t \ C t, (1 : ℝ) / n ≤ ∑ n ∈ U, (1 : ℝ) / n :=
        Finset.sum_le_sum_of_subset_of_nonneg (hWdiff t) (fun _ _ _ => by positivity)
      linarith
    linarith
  -- (4) Discrete IVT: pick the least `t₀` with `k - 1 < s t₀`.
  classical
  have hex : ∃ t, t ≤ m ∧ ((k : ℝ) - 1) < s t := ⟨m, le_rfl, hsm⟩
  set t₀ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have ht₀_le : t₀ ≤ m := ht₀_spec.1
  have ht₀_lo : ((k : ℝ) - 1) < s t₀ := ht₀_spec.2
  have ht₀_hi : s t₀ ≤ (k : ℝ) := by
    rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
    · rw [h0]
      exact hs0
    · set t := t₀ - 1
      have ht_lt : t < t₀ := Nat.sub_lt hpos Nat.one_pos
      have ht_lt_m : t < m := lt_of_lt_of_le ht_lt ht₀_le
      have hmin := Nat.find_min hex ht_lt
      have ht_not_lo : ¬ ((k : ℝ) - 1) < s t := fun h => hmin ⟨le_of_lt ht_lt_m, h⟩
      push Not at ht_not_lo
      have hst := hstep t ht_lt_m
      have ht_succ : t + 1 = t₀ := Nat.sub_add_cancel hpos
      rw [ht_succ] at hst
      linarith
  -- (5) Finish with powers of `2`.
  exact dyadic_finish (Finset.Subset.trans (hCW t₀) (hW_sub_base t₀)) (hCden t₀) ht₀_lo ht₀_hi

end Erdos308Ws53ClearingCore
