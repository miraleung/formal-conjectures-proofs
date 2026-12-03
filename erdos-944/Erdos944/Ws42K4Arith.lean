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

public import Erdos944.Defs
public import Erdos944.Ws42Common

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! # WS42 Part B: k = 4 Arithmetic Parameter, CRT Rigidity, and Word Construction -/

@[expose] public section


namespace WS42K4Arith

/-! ## Section 1: Finite CRT, Partial Fractions, and Modular Helpers -/

/-- Finite Chinese Remainder Theorem with arbitrary lower bound. -/
lemma exists_crt_gt {k : ℕ} (m b : Fin k → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm_cop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ i, x ≡ b i [MOD m i] := by
  induction k with
  | zero =>
    exact ⟨B + 1, by omega, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hpos' : ∀ i : Fin k, 0 < m i.castSucc := fun i => hm_pos i.castSucc
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hm_cop _ _ (fun h => hij (Fin.castSucc_injective k h))
    obtain ⟨y, _, hy⟩ := ih (fun i => m i.castSucc) (fun i => b i.castSucc) hpos' hcop'
    let P : ℕ := ∏ i : Fin k, m i.castSucc
    have hP_pos : 0 < P := Finset.prod_pos (fun i _ => hpos' i)
    have hcop_P : Nat.Coprime P (m (Fin.last k)) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      exact hm_cop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    let cr := Nat.chineseRemainder hcop_P y (b (Fin.last k))
    have hPM_pos : 0 < P * m (Fin.last k) := Nat.mul_pos hP_pos (hm_pos (Fin.last k))
    let x : ℕ := cr.1 + (B + 1) * (P * m (Fin.last k))
    refine ⟨x, ?_, ?_⟩
    · have : B + 1 ≤ (B + 1) * (P * m (Fin.last k)) := Nat.le_mul_of_pos_right _ hPM_pos
      omega
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have h1 : x ≡ cr.1 [MOD m (Fin.last k)] := by
          dsimp only [x]
          rw [Nat.ModEq, Nat.add_mod,
            show (B + 1) * (P * m (Fin.last k)) = (B + 1) * P * m (Fin.last k) by ring,
            Nat.mul_mod_left, add_zero, Nat.mod_mod]
        exact h1.trans cr.2.2
      · intro j
        have hdvd : m j.castSucc ∣ P :=
          Finset.dvd_prod_of_mem (fun i : Fin k => m i.castSucc) (Finset.mem_univ j)
        have h1 : x ≡ cr.1 [MOD P] := by
          dsimp only [x]
          rw [Nat.ModEq, Nat.add_mod,
            show (B + 1) * (P * m (Fin.last k)) = (B + 1) * m (Fin.last k) * P by ring,
            Nat.mul_mod_left, add_zero, Nat.mod_mod]
        exact ((h1.trans cr.2.1).of_dvd hdvd).trans (hy j)

/-- Partial-fraction decomposition modulo `ℤ` for pairwise coprime positive moduli. -/
lemma exists_partial_fraction_mod_int {k : ℕ} (m : Fin k → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm_cop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (p : ℤ) :
    ∃ (w : Fin k → ℤ) (z : ℤ),
      (p : ℚ) / (∏ i, (m i : ℚ)) = (z : ℚ) + ∑ i, (w i : ℚ) / (m i : ℚ) := by
  induction k generalizing p with
  | zero =>
    exact ⟨Fin.elim0, p, by simp⟩
  | succ k ih =>
    have hpos' : ∀ i : Fin k, 0 < m i.castSucc := fun i => hm_pos i.castSucc
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hm_cop _ _ (fun h => hij (Fin.castSucc_injective k h))
    let P : ℕ := ∏ i : Fin k, m i.castSucc
    have hP_pos : 0 < P := Finset.prod_pos (fun i _ => hpos' i)
    have hlast_pos : 0 < m (Fin.last k) := hm_pos (Fin.last k)
    have hcop_P : Nat.Coprime P (m (Fin.last k)) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      exact hm_cop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    have hbez : (P : ℤ) * Nat.gcdA P (m (Fin.last k)) +
        (m (Fin.last k) : ℤ) * Nat.gcdB P (m (Fin.last k)) = 1 := by
      have h := Nat.gcd_eq_gcd_ab P (m (Fin.last k))
      rw [hcop_P.gcd_eq_one] at h
      push_cast at h
      linarith
    have hbezQ : (P : ℚ) * (Nat.gcdA P (m (Fin.last k)) : ℚ) +
        (m (Fin.last k) : ℚ) * (Nat.gcdB P (m (Fin.last k)) : ℚ) = 1 := by
      exact_mod_cast hbez
    let p1 : ℤ := p * Nat.gcdB P (m (Fin.last k))
    let wlast : ℤ := p * Nat.gcdA P (m (Fin.last k))
    obtain ⟨w', z', hw'⟩ := ih (fun i => m i.castSucc) hpos' hcop' p1
    refine ⟨Fin.snoc w' wlast, z', ?_⟩
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hPQ : (∏ i : Fin k, (m i.castSucc : ℚ)) = (P : ℚ) := by
      dsimp only [P]
      push_cast
      rfl
    have hPne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLne : (m (Fin.last k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hPQ] at hw' ⊢
    have hsplit : (p : ℚ) / ((P : ℚ) * (m (Fin.last k) : ℚ)) =
        (p1 : ℚ) / (P : ℚ) + (wlast : ℚ) / (m (Fin.last k) : ℚ) := by
      dsimp only [p1, wlast]
      push_cast
      field_simp [hPne, hLne]
      linear_combination (p : ℚ) * hbezQ.symm
    rw [hsplit, hw']
    ring

/-- Integer difference lemma: if `a - b ∈ ℤ` and `|a - b| < 1`, then `a = b`. -/
lemma eq_of_sub_eq_int_of_abs_lt_one {a b : ℚ} {k : ℤ} (hsub : a - b = (k : ℚ))
    (habs : |a - b| < 1) : a = b := by
  have hk : |(k : ℚ)| < 1 := by rwa [← hsub]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℚ) < (k : ℚ) := (abs_lt.mp hk).1
    have h2 : (k : ℚ) < 1 := (abs_lt.mp hk).2
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero] at hsub
  linarith

/-- Product of `(a : ZMod m)` with its inverse equals `1` when `Coprime a m`. -/
lemma zmod_mul_inv_of_coprime {a m : ℕ} [NeZero m] (hcop : Nat.Coprime a m) :
    (a : ZMod m) * (a : ZMod m)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm,
    hcop.gcd_eq_one, Nat.cast_one]

/-- Modular inverse in `ℕ` when `Coprime a m` and `0 < m`. -/
lemma exists_nat_mul_modEq_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ inv : ℕ, a * inv ≡ 1 [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨((a : ZMod m)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, zmod_mul_inv_of_coprime hcop]

/-- Divisibility from coprime moduli. -/
lemma modEq_mul_of_coprime {a b m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2)
    (h1 : a ≡ b [MOD m1]) (h2 : a ≡ b [MOD m2]) : a ≡ b [MOD m1 * m2] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- Product congruence from pairwise coprime moduli. -/
lemma modEq_prod_of_pairwise_coprime {k : ℕ} {m : Fin k → ℕ} {a b : ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (h : ∀ i, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i, m i] := by
  induction k with
  | zero => exact Nat.modEq_one
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hcop _ _ (fun heq => hij (Fin.castSucc_injective k heq))
    have h1 := ih hcop' (fun i => h i.castSucc)
    have hcopP : Nat.Coprime (∏ i : Fin k, m i.castSucc) (m (Fin.last k)) :=
      Nat.Coprime.prod_left fun i _ => hcop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    exact modEq_mul_of_coprime hcopP h1 (h (Fin.last k))

/-- Coprimality from residue `1` modulo `m`. -/
lemma coprime_of_mod_eq_one {a m : ℕ} (h : a % m = 1) : Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_one_left]

/-! ## Section 2: Recursive Parameter Construction (Paper Section 3, Lemma 3.1 & 3.2) -/

/-- Recursive prefix of length `m` for the parameters `(κ_j, d_j)`. -/
structure ParamPrefix (q : ℕ) (m : ℕ) where
  κ : Fin m → ℕ
  d : Fin m → ℕ
  hκ_ge : ∀ i, 6 ≤ κ i
  hκ_mod3 : ∀ i, κ i % 3 = 0
  hκ_modM5 : ∀ i, κ i ≡ 1 [MOD (150 * q - 5)]
  hd_def : ∀ i, d i = 30 * q * (κ i - 1) + 1
  hgrow : ∀ i : Fin m,
    10 * q * (if h : 0 < i.1 then 5 * d ⟨i.1 - 1, by omega⟩ else 1) < 5 * d i
  hcompat : ∀ i j : Fin m, i < j → κ i * d j ≡ 1 [MOD d i]

namespace ParamPrefix

lemma hd_pos {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : 0 < P.d i := by
  have := P.hd_def i; omega

lemma hd_ge {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) : 601 ≤ P.d i := by
  have h1 := P.hd_def i
  have h2 := P.hκ_ge i
  have h3 : 30 * 4 * 5 ≤ 30 * q * (P.κ i - 1) := by
    have : 5 ≤ P.κ i - 1 := by omega
    have : 30 * 4 ≤ 30 * q := by omega
    nlinarith
  omega

lemma hd_mod15 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 15 = 1 := by
  have h := P.hd_def i
  have : P.d i = 15 * (2 * q * (P.κ i - 1)) + 1 := by rw [h]; ring
  omega

lemma hd_mod3 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 3 = 1 := by
  have := P.hd_mod15 i; omega

lemma hd_mod5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 5 = 1 := by
  have := P.hd_mod15 i; omega

lemma hd_mod_q {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    P.d i % q = 1 := by
  have h := P.hd_def i
  have : P.d i = q * (30 * (P.κ i - 1)) + 1 := by rw [h]; ring
  rw [this, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma hκ_mod5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.κ i % 5 = 1 := by
  have h5 : 5 ∣ (150 * q - 5) := ⟨30 * q - 1, by omega⟩
  have h := (P.hκ_modM5 i).of_dvd h5
  simpa [Nat.ModEq] using h

lemma hκ_mod15 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.κ i % 15 = 6 := by
  have h3 := P.hκ_mod3 i
  have h5 := P.hκ_mod5 i
  omega

lemma hd_coprime_D {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) (30 * q) := by
  rw [P.hd_def i, Nat.coprime_comm]
  simp

lemma hd_coprime_3 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) 3 :=
  coprime_of_mod_eq_one (P.hd_mod3 i)

lemma hd_coprime_5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) 5 :=
  coprime_of_mod_eq_one (P.hd_mod5 i)

lemma hd_coprime_q {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) q :=
  (P.hd_coprime_D i).coprime_dvd_right ⟨30, by ring⟩

lemma hd_modEq_M5 {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    P.d i ≡ 1 [MOD (150 * q - 5)] := by
  have hκ := P.hκ_modM5 i
  have h1 : 1 ≤ P.κ i := by have := P.hκ_ge i; omega
  have hlt : 1 < 150 * q - 5 := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hκ
  have hdiv := Nat.div_add_mod (P.κ i) (150 * q - 5)
  rw [hκ] at hdiv
  have hsub : P.κ i - 1 = (150 * q - 5) * (P.κ i / (150 * q - 5)) := by omega
  have hd := P.hd_def i
  rw [hsub] at hd
  rw [hd, Nat.ModEq]
  have : 30 * q * ((150 * q - 5) * (P.κ i / (150 * q - 5))) + 1 =
      (150 * q - 5) * (30 * q * (P.κ i / (150 * q - 5))) + 1 := by ring
  rw [this, Nat.mul_add_mod]

lemma hd_coprime_M5 {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) (150 * q - 5) := by
  have h := P.hd_modEq_M5 hq i
  have hgt : 1 < 150 * q - 5 := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hgt] at h
  exact coprime_of_mod_eq_one h

lemma hκ_coprime_d {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.κ i) (P.d i) := by
  have hκ := P.hκ_modM5 i
  have hdvd5 : (30 * q - 1) ∣ (150 * q - 5) := ⟨5, by omega⟩
  have hκD1 : P.κ i ≡ 1 [MOD (30 * q - 1)] := hκ.of_dvd hdvd5
  have hd := P.hd_def i
  have hge := P.hκ_ge i
  have hmul : 30 * q * (P.κ i - 1) + 30 * q = 30 * q * P.κ i := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hsum : P.d i + (30 * q - 1) = 30 * q * P.κ i := by
    rw [hd]; omega
  refine Nat.coprime_of_dvd' fun p hp hpκ hpd => ?_
  have hpD1 : p ∣ (30 * q - 1) := by
    have hpprod : p ∣ 30 * q * P.κ i := dvd_mul_of_dvd_right hpκ _
    rw [← hsum] at hpprod
    exact (Nat.dvd_add_right hpd).mp hpprod
  have h1 : P.κ i ≡ 1 [MOD p] := hκD1.of_dvd hpD1
  have h0 : P.κ i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpκ
  have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h01
  omega

lemma hκ_coprime_a {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.κ i) (5 * P.d i) :=
  Nat.Coprime.mul_right (coprime_of_mod_eq_one (P.hκ_mod5 i)) (P.hκ_coprime_d hq i)

lemma hd_pairwise_coprime {q m : ℕ} (P : ParamPrefix q m) :
    ∀ i j : Fin m, i ≠ j → Nat.Coprime (P.d i) (P.d j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    exact (this j i hij.symm hgt).symm
  have hc := P.hcompat i j hlt
  refine Nat.coprime_of_dvd' fun p hp hpi hpj => ?_
  have h1 : P.κ i * P.d j ≡ 1 [MOD p] := hc.of_dvd hpi
  have h0 : P.κ i * P.d j ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpj _)
  have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h01
  omega

lemma ha_lt_of_lt {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) {i j : Fin m} (hij : i < j) :
    10 * q * (5 * P.d i) < 5 * P.d j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  induction k generalizing j with
  | zero =>
    have hgt := P.hgrow j
    have hjpos : 0 < j.1 := by omega
    rw [dite_eq_left hjpos] at hgt
    have heq : (⟨j.1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    rwa [heq] at hgt
  | succ k ih =>
    let j' : Fin m := ⟨j.1 - 1, by omega⟩
    have hj' : i < j' := by show i.1 < j.1 - 1; omega
    have h1 := ih hj' (by show j'.1 = i.1 + k + 1; dsimp [j']; omega)
    have hgt := P.hgrow j
    have hjpos : 0 < j.1 := by omega
    rw [dite_eq_left hjpos] at hgt
    have hstep : 5 * P.d j' < 5 * P.d j := by
      have : 1 ≤ 10 * q := by omega
      have hgt' : 10 * q * (5 * P.d j') < 5 * P.d j := hgt
      have hpos : 0 < 5 * P.d j' := by have := P.hd_pos j'; omega
      nlinarith
    exact lt_trans h1 hstep

/-- Extending a parameter prefix by one step using CRT. -/
lemma extend {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) : Nonempty (ParamPrefix q (m + 1)) := by
  let M5 : ℕ := 150 * q - 5
  let moduli : Fin (m + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then M5
    else P.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx
    dsimp only [moduli]
    split_ifs
    · omega
    · dsimp only [M5]; omega
    · exact P.hd_pos _
  have hcop_3_M5 : Nat.Coprime 3 M5 := by
    rw [Nat.coprime_comm]
    exact coprime_of_mod_eq_one (by dsimp only [M5]; omega)
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij
    dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_3_M5
    · exact (P.hd_coprime_3 _).symm
    · exact hcop_3_M5.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.hd_coprime_M5 hq _).symm
    · exact P.hd_coprime_3 _
    · exact P.hd_coprime_M5 hq _
    · exact P.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (m + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 0
    else if h1 : idx.1 = 1 then 1
    else
      let i : Fin m := ⟨idx.1 - 2, by omega⟩
      have : NeZero (P.d i) := ⟨by have := P.hd_pos i; omega⟩
      let inv : ZMod (P.d i) := ((P.κ i * (30 * q) : ℕ) : ZMod (P.d i))⁻¹
      (inv * ((1 + P.κ i * (30 * q - 1) : ℕ) : ZMod (P.d i))).val
  let prevA : ℕ := if h : 0 < m then 5 * P.d ⟨m - 1, by omega⟩ else 1
  let B : ℕ := 6 + 10 * q * prevA
  obtain ⟨κnew, hκnew_gt, hκnew_crt⟩ := exists_crt_gt moduli target hmod_pos hmod_cop B
  let dnew : ℕ := 30 * q * (κnew - 1) + 1
  refine ⟨{
    κ := Fin.snoc P.κ κnew
    d := Fin.snoc P.d dnew
    hκ_ge := fun i => Fin.lastCases (by simp only [Fin.snoc_last]; omega)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_ge j) i
    hκ_mod3 := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last]
      have h := hκnew_crt ⟨0, by omega⟩
      simpa only [moduli, target, ↓reduceDIte, Nat.ModEq] using h)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_mod3 j) i
    hκ_modM5 := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last]
      have h := hκnew_crt ⟨1, by omega⟩
      simpa only [moduli, target, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte] using h)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_modM5 j) i
    hd_def := fun i => Fin.lastCases (by simp only [Fin.snoc_last]; rfl)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hd_def j) i
    hgrow := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last, Fin.val_last]
      have hsub : (if h : 0 < m then
          5 * Fin.snoc (α := fun _ => ℕ) P.d dnew (⟨m - 1, by omega⟩ : Fin (m + 1)) else 1) =
          prevA := by
        dsimp only [prevA]
        by_cases hm : 0 < m
        · simp only [hm, ↓reduceDIte]
          have hcast : (⟨m - 1, by omega⟩ : Fin (m + 1)) =
              (⟨m - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]
        · simp only [hm, ↓reduceDIte]
      rw [hsub]
      dsimp only [dnew]
      have h1 : 10 * q * prevA + 5 ≤ κnew - 1 := by dsimp only [B] at hκnew_gt; omega
      have h2 : 1 ≤ 30 * q := by omega
      nlinarith)
      (fun j => by
        simp only [Fin.snoc_castSucc]
        have h := P.hgrow j
        by_cases hj : 0 < j.1
        · simp only [Fin.val_castSucc, hj, ↓reduceDIte] at h ⊢
          have hcast : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]
          exact h
        · simpa only [Fin.val_castSucc, hj, ↓reduceDIte] using h) i
    hcompat := fun i j => by
      refine Fin.lastCases ?_ ?_ j
      · intro hij'
        have hi_lt : i.1 < m := hij'
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hcrt := hκnew_crt ⟨i'.1 + 2, by omega⟩
        have hmod_eq : moduli ⟨i'.1 + 2, by omega⟩ = P.d i' := by
          dsimp only [moduli]
          have hne0 : i'.1 + 2 ≠ 0 := by omega
          have hne1 : i'.1 + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          rfl
        have htar_eq : target ⟨i'.1 + 2, by omega⟩ =
            (((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ *
              ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i'))).val := by
          dsimp only [target]
          have hne0 : i'.1 + 2 ≠ 0 := by omega
          have hne1 : i'.1 + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hfin : (⟨i'.1 + 2 - 2, by omega⟩ : Fin m) = i' := Fin.ext (by dsimp; omega)
          simp only [hfin]
        rw [hmod_eq, htar_eq] at hcrt
        have : NeZero (P.d i') := ⟨by have := P.hd_pos i'; omega⟩
        rw [← ZMod.natCast_eq_natCast_iff] at hcrt ⊢
        rw [ZMod.natCast_zmod_val] at hcrt
        have hcop_prod : Nat.Coprime (P.κ i' * (30 * q)) (P.d i') :=
          Nat.Coprime.mul_left (P.hκ_coprime_d hq i') (P.hd_coprime_D i').symm
        have hmul_inv : ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) *
            ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ = 1 :=
          zmod_mul_inv_of_coprime hcop_prod
        have hκ_ge1 : 1 ≤ κnew := by omega
        have hd_cast : (dnew : ZMod (P.d i')) =
            ((30 * q : ℕ) : ZMod (P.d i')) * ((κnew : ZMod (P.d i')) - 1) + 1 := by
          dsimp only [dnew]
          push_cast [Nat.cast_sub hκ_ge1]
          rfl
        have hD_ge1 : 1 ≤ 30 * q := by omega
        push_cast
        rw [hd_cast]
        calc
          (P.κ i' : ZMod (P.d i')) *
              (((30 * q : ℕ) : ZMod (P.d i')) * ((κnew : ZMod (P.d i')) - 1) + 1)
            = ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) * (κnew : ZMod (P.d i')) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by
                push_cast [Nat.cast_sub hD_ge1]; ring
          _ = ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) *
              (((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ *
                ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i'))) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by rw [hcrt]
          _ = ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i')) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by
                rw [← mul_assoc, hmul_inv, one_mul]
          _ = 1 := by push_cast; ring
      · intro j' hij'
        have hi_lt : i.1 < m := lt_trans hij' j'.2
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        simp only [Fin.snoc_castSucc]
        exact P.hcompat i' j' hij'
  }⟩

/-- Existence of a parameter prefix of any length `m`. -/
lemma exists_prefix (q : ℕ) (hq : 4 ≤ q) (m : ℕ) : Nonempty (ParamPrefix q m) := by
  induction m with
  | zero =>
    exact ⟨{
      κ := Fin.elim0
      d := Fin.elim0
      hκ_ge := fun i => Fin.elim0 i
      hκ_mod3 := fun i => Fin.elim0 i
      hκ_modM5 := fun i => Fin.elim0 i
      hd_def := fun i => Fin.elim0 i
      hgrow := fun i => Fin.elim0 i
      hcompat := fun i => Fin.elim0 i
    }⟩
  | succ m ih =>
    rcases ih with ⟨P⟩
    exact P.extend hq

end ParamPrefix

/-- Complete arithmetic parameter bundle for Section 3. -/
structure Params (r : ℕ) where
  hr : 1 ≤ r
  t : ℕ
  ht : r ≤ t
  hcop_q_15 : Nat.Coprime (3 * t + 1) 15
  pref : ParamPrefix (3 * t + 1) (3 * t)
  n : ℕ
  hn_mod3 : n % 3 = 1
  hn_dvd_q : (3 * t + 1) ∣ n
  hn_mod5 : n % 5 = 4
  hn_compat : ∀ j : Fin (3 * t), pref.κ j * n + 1 ≡ 0 [MOD pref.d j]
  hn_gt : 1000 * (r + 1) * (3 * t + 1) * (3 * (5 * ∏ j : Fin (3 * t), pref.d j)) ^ 2 < n

namespace Params

def Pprod {r : ℕ} (P : Params r) : ℕ := 5 * ∏ j : Fin (3 * P.t), P.pref.d j
def L {r : ℕ} (P : Params r) : ℕ := 3 * P.Pprod
def aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : ℕ := 5 * P.pref.d j

def aNat {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : ℕ :=
  if h : i.1 = 0 then 1 else P.aPos ⟨i.1 - 1, by omega⟩

lemma hq_ge {r : ℕ} (P : Params r) : 4 ≤ 3 * P.t + 1 := by
  have := P.hr; have := P.ht; omega

lemma hPprod_pos {r : ℕ} (P : Params r) : 0 < P.Pprod := by
  dsimp only [Pprod]
  have : 0 < ∏ j : Fin (3 * P.t), P.pref.d j := Finset.prod_pos fun j _ => P.pref.hd_pos j
  omega

lemma hL_pos {r : ℕ} (P : Params r) : 0 < P.L := by
  dsimp only [L]; have := P.hPprod_pos; omega

lemma hL_ge {r : ℕ} (P : Params r) : 15 ≤ P.L := by
  dsimp only [L, Pprod]
  have : 1 ≤ ∏ j : Fin (3 * P.t), P.pref.d j := Finset.prod_pos fun j _ => P.pref.hd_pos j
  omega

lemma hn_gt_L {r : ℕ} (P : Params r) : 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 < P.n := P.hn_gt

lemma hd_dvd_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.pref.d j ∣ P.Pprod :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => P.pref.d k) (Finset.mem_univ j)) 5

lemma haPos_dvd_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ∣ P.Pprod :=
  mul_dvd_mul_left 5 (Finset.dvd_prod_of_mem (fun k => P.pref.d k) (Finset.mem_univ j))

lemma haPos_dvd_L {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ∣ P.L :=
  dvd_mul_of_dvd_right (P.haPos_dvd_Pprod j) 3

lemma haPos_le_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ≤ P.Pprod :=
  Nat.le_of_dvd P.hPprod_pos (P.haPos_dvd_Pprod j)

lemma haNat_le_Pprod {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : P.aNat i ≤ P.Pprod := by
  dsimp only [aNat]
  split_ifs
  · have := P.hPprod_pos; omega
  · exact P.haPos_le_Pprod _

lemma haPos_ge {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : 3005 ≤ P.aPos j := by
  dsimp only [aPos]; have := P.pref.hd_ge P.hq_ge j; omega

lemma haPos_mod3 {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j % 3 = 2 := by
  dsimp only [aPos]; have := P.pref.hd_mod3 j; omega

lemma hκ_lt_aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    4 * (3 * P.t + 1) * P.pref.κ j < P.aPos j := by
  dsimp only [aPos]
  have hd := P.pref.hd_def j
  have hκ := P.pref.hκ_ge j
  have hq := P.hq_ge
  have h1 : 150 * (3 * P.t + 1) * (P.pref.κ j - 1) + 5 = 5 * P.pref.d j := by rw [hd]; ring
  have h2 : 4 * P.pref.κ j ≤ 150 * (P.pref.κ j - 1) := by omega
  nlinarith

lemma hn_pos {r : ℕ} (P : Params r) : 0 < P.n := by
  have := P.hn_gt; omega

instance instNeZeroN {r : ℕ} (P : Params r) : NeZero P.n := ⟨by have := P.hn_pos; omega⟩

lemma hq_lt_n {r : ℕ} (P : Params r) : 3 * P.t + 1 < P.n := by
  have hgt := P.hn_gt_L
  have hL := P.hL_ge
  have hL2 : 1 ≤ P.L ^ 2 := by nlinarith
  have h1 : 1000 * (r + 1) * (3 * P.t + 1) ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 3 * P.t + 1 ≤ 1000 * (r + 1) * (3 * P.t + 1) := by nlinarith
  omega

lemma hcompat_aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    P.aPos j ∣ (P.pref.κ j * P.n + 1) := by
  dsimp only [aPos]
  have h5 : P.pref.κ j * P.n + 1 ≡ 0 [MOD 5] := by
    have hκ5 := P.pref.hκ_mod5 j
    have hn5 := P.hn_mod5
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod, hκ5, hn5]
  have hd : P.pref.κ j * P.n + 1 ≡ 0 [MOD P.pref.d j] := P.hn_compat j
  exact Nat.modEq_zero_iff_dvd.mp (modEq_mul_of_coprime (P.pref.hd_coprime_5 j).symm h5 hd)

lemma haPos_coprime_n {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    Nat.Coprime (P.aPos j) P.n := by
  have hdvd := P.hcompat_aPos j
  refine Nat.coprime_of_dvd' fun p hp hpa hpn => ?_
  have hp1 : p ∣ P.pref.κ j * P.n + 1 := dvd_trans hpa hdvd
  have hp2 : p ∣ P.pref.κ j * P.n := dvd_mul_of_dvd_right hpn _
  have hp3 : p ∣ 1 := (Nat.dvd_add_right hp2).mp hp1
  exact absurd (Nat.le_of_dvd (by omega) hp3) (by have := hp.two_le; omega)

lemma haNat_coprime_n {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    Nat.Coprime (P.aNat i) P.n := by
  dsimp only [aNat]
  split_ifs
  · exact Nat.coprime_one_left _
  · exact P.haPos_coprime_n _

/-- Unit in `(ZMod P.n)ˣ` corresponding to `a_i`. -/
def aUnit {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : (ZMod P.n)ˣ :=
  ZMod.unitOfCoprime (P.aNat i) (P.haNat_coprime_n i)

lemma aUnit_coe {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    ((P.aUnit i : (ZMod P.n)ˣ) : ZMod P.n) = (P.aNat i : ZMod P.n) :=
  ZMod.coe_unitOfCoprime _ _

lemma aUnit_inv_mul_self {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)) * (P.aNat i : ZMod P.n) = 1 := by
  rw [← P.aUnit_coe i, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The coordinate `e_j(s) = (κ_j * s) % a_j` (Section 4). -/
def e {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) (s : ℕ) : ℕ :=
  (P.pref.κ j * s) % P.aPos j

lemma e_lt {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) (s : ℕ) : P.e j s < P.aPos j :=
  Nat.mod_lt _ (by have := P.haPos_ge j; omega)

/-- Equation (25): exact formula for `[(a_j)⁻¹ * s]_n` when `0 < s < n`. -/
lemma inv_aPos_mul_val {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) {s : ℕ}
    (_hs0 : 0 < s) (hsn : s < P.n) :
    P.aPos j ∣ (s + P.e j s * P.n) ∧
      ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n)).val =
        (s + P.e j s * P.n) / P.aPos j := by
  have hdvd : P.aPos j ∣ (s + P.e j s * P.n) := by
    have h1 : P.e j s ≡ P.pref.κ j * s [MOD P.aPos j] := Nat.mod_modEq _ _
    have h2 : s + P.e j s * P.n ≡ s + P.pref.κ j * s * P.n [MOD P.aPos j] :=
      Nat.ModEq.add_left s (h1.mul_right P.n)
    have h3 : s + P.pref.κ j * s * P.n = s * (P.pref.κ j * P.n + 1) := by ring
    have h4 : P.aPos j ∣ s * (P.pref.κ j * P.n + 1) := dvd_mul_of_dvd_right (P.hcompat_aPos j) s
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (by rw [h3]; exact Nat.modEq_zero_iff_dvd.mpr h4))
  refine ⟨hdvd, ?_⟩
  let v : ℕ := (s + P.e j s * P.n) / P.aPos j
  have hv_mul : P.aPos j * v = s + P.e j s * P.n := Nat.mul_div_cancel' hdvd
  have hv_lt : v < P.n := by
    have he : P.e j s + 1 ≤ P.aPos j := P.e_lt j s
    have hmul : P.aPos j * v < P.aPos j * P.n := by
      rw [hv_mul]
      have : P.e j s * P.n + P.n ≤ P.aPos j * P.n := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right P.n he
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ha_eq : P.aNat ⟨j.1 + 1, by omega⟩ = P.aPos j := by
    dsimp only [aNat]
    have hne : j.1 + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    rfl
  have hzmod : ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n)) =
      (v : ZMod P.n) := by
    have hcast : ((P.aPos j : ZMod P.n) * (v : ZMod P.n)) = (s : ZMod P.n) := by
      have h1 : ((P.aPos j * v : ℕ) : ZMod P.n) = ((s + P.e j s * P.n : ℕ) : ZMod P.n) := by
        rw [hv_mul]
      push_cast at h1
      simpa using h1
    calc
      ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n))
        = ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
            ((P.aPos j : ZMod P.n) * (v : ZMod P.n))) := by rw [← hcast]
      _ = (((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
            (P.aNat ⟨j.1 + 1, by omega⟩ : ZMod P.n))) * (v : ZMod P.n) := by
              rw [ha_eq, mul_assoc]
      _ = (v : ZMod P.n) := by rw [P.aUnit_inv_mul_self, one_mul]
  rw [hzmod, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]

/-- Lemma 3.2: Short compatible ratios `0 < [a_i * a_j⁻¹]_n < n / q` and `≡ 2 (mod 3)`. -/
lemma ratio_short_and_mod3 {r : ℕ} (P : Params r) (i j : Fin (3 * P.t + 1)) (hij : i ≠ j) :
    let u := ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val
    0 < u ∧ (3 * P.t + 1) * u < P.n ∧ u % 3 = 2 := by
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have hPprod_lt_L : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
  have hPprod_le_L2 : P.Pprod ≤ P.L ^ 2 := by
    have : P.L ≤ P.L * P.L := Nat.le_mul_of_pos_right P.L P.hL_pos
    rw [sq]; omega
  have h4qa : 4 * (3 * P.t + 1) * P.aNat i < P.n := by
    have h1 : P.aNat i ≤ P.L ^ 2 := le_trans (P.haNat_le_Pprod i) hPprod_le_L2
    have h2 : 4 * (3 * P.t + 1) * P.aNat i ≤ 4 * (3 * P.t + 1) * P.L ^ 2 :=
      Nat.mul_le_mul_left _ h1
    have h3 : 4 ≤ 1000 * (r + 1) := by omega
    have h4 : 4 * (3 * P.t + 1) * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have := Nat.mul_le_mul_right ((3 * P.t + 1) * P.L ^ 2) h3
      simpa [mul_assoc] using this
    omega
  have ha_lt_n : P.aNat i < P.n := by
    have : P.aNat i ≤ 4 * (3 * P.t + 1) * P.aNat i :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha_pos : 0 < P.aNat i := by
    dsimp only [aNat]
    split_ifs with hi0
    · omega
    · have := P.haPos_ge ⟨i.1 - 1, by omega⟩; omega
  by_cases hj0 : j.1 = 0
  · have hi_ne0 : i.1 ≠ 0 := fun h => hij (Fin.ext (by omega))
    let i' : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
    have ha_j : P.aNat j = 1 := by simp [aNat, hj0]
    have hinv_j : (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self j
      rw [ha_j, Nat.cast_one, mul_one] at h2
      exact h2
    have ha_i : P.aNat i = P.aPos i' := by simp [aNat, hi_ne0, i']
    have hval : ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val =
        P.aPos i' := by
      rw [hinv_j, mul_one, P.aUnit_coe, ha_i, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by rw [← ha_i]; exact ha_lt_n)]
    dsimp only
    rw [hval]
    refine ⟨by have := P.haPos_ge i'; omega, ?_, P.haPos_mod3 i'⟩
    rw [← ha_i]
    have : (3 * P.t + 1) * P.aNat i ≤ 4 * (3 * P.t + 1) * P.aNat i :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · let j' : Fin (3 * P.t) := ⟨j.1 - 1, by omega⟩
    have hj_mk : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    have hcomm : ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val =
        ((((P.aUnit ⟨j'.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
          (P.aNat i : ZMod P.n)).val := by
      rw [mul_comm, P.aUnit_coe, ← hj_mk]
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j' ha_pos ha_lt_n
    dsimp only
    rw [hcomm, hval]
    let ℓ : ℕ := P.e j' (P.aNat i)
    let R : ℕ := (P.aNat i + ℓ * P.n) / P.aPos j'
    have hR_mul : P.aPos j' * R = P.aNat i + ℓ * P.n := Nat.mul_div_cancel' hdvd
    have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hR_mul
      omega
    have hkey : 4 * (3 * P.t + 1) * ℓ < P.aPos j' ∧ (P.aNat i + ℓ) % 3 = 1 := by
      by_cases hi0 : i.1 = 0
      · have hai : P.aNat i = 1 := by simp [aNat, hi0]
        have hℓ_eq : ℓ = P.pref.κ j' := by
          dsimp only [ℓ, e]
          rw [hai, mul_one, Nat.mod_eq_of_lt]
          have h1 := P.hκ_lt_aPos j'
          have h2 : P.pref.κ j' ≤ 4 * (3 * P.t + 1) * P.pref.κ j' :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hai, hℓ_eq]
        refine ⟨P.hκ_lt_aPos j', ?_⟩
        have := P.pref.hκ_mod3 j'
        omega
      · let i' : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
        have hai : P.aNat i = P.aPos i' := by simp [aNat, hi0, i']
        have hne' : i' ≠ j' := fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp [i', j'] at this; omega))
        rcases lt_or_gt_of_ne hne' with hlt | hgt'
        · let M : ℕ := 150 * (3 * P.t + 1)
          have ha_i_def : P.aPos i' = M * (P.pref.κ i' - 1) + 5 := by
            have := P.pref.hd_def i'; dsimp only [aPos, M]; rw [this]; ring
          have ha_j_def : P.aPos j' = M * (P.pref.κ j' - 1) + 5 := by
            have := P.pref.hd_def j'; dsimp only [aPos, M]; rw [this]; ring
          have hκi_ge : 1 ≤ P.pref.κ i' := by have := P.pref.hκ_ge i'; omega
          have hκj_ge : 1 ≤ P.pref.κ j' := by have := P.pref.hκ_ge j'; omega
          let rem : ℕ := (P.pref.κ i' - 1) * (M - 5) + 5 * P.pref.κ j'
          have hdecomp : P.pref.κ j' * P.aPos i' = (P.pref.κ i' - 1) * P.aPos j' + rem := by
            have hM_ge : 5 ≤ M := by dsimp [M]; omega
            zify [hκi_ge, hκj_ge, hM_ge] at ha_i_def ha_j_def ⊢
            dsimp only [rem]
            zify [hκi_ge, hM_ge]
            rw [ha_i_def, ha_j_def]
            ring
          have hM_rem : M * rem = 5 * P.aPos j' + (M - 5) * P.aPos i' := by
            have hM_ge : 5 ≤ M := by dsimp [M]; omega
            zify [hκi_ge, hκj_ge, hM_ge] at ha_i_def ha_j_def ⊢
            dsimp only [rem]
            zify [hκi_ge, hM_ge]
            rw [ha_i_def, ha_j_def]
            ring
          have hgrow_ij : 10 * (3 * P.t + 1) * P.aPos i' < P.aPos j' :=
            P.pref.ha_lt_of_lt hq hlt
          have hrem_bound : 4 * (3 * P.t + 1) * rem < P.aPos j' := by
            have hle1 : (M - 5) * P.aPos i' ≤ M * P.aPos i' :=
              Nat.mul_le_mul_right _ (Nat.sub_le M 5)
            have hle2 : 10 * (4 * (3 * P.t + 1) * (M * rem)) ≤
                200 * (3 * P.t + 1) * P.aPos j' + 40 * (3 * P.t + 1) * M * P.aPos i' := by
              rw [hM_rem]
              have hmul := Nat.mul_le_mul_left (40 * (3 * P.t + 1)) hle1
              linarith
            have hlt3 : 40 * (3 * P.t + 1) * M * P.aPos i' < 4 * M * P.aPos j' := by
              have hM_pos : 0 < 4 * M := by dsimp [M]; omega
              have hmul := Nat.mul_lt_mul_of_pos_left hgrow_ij hM_pos
              have hl : 4 * M * (10 * (3 * P.t + 1) * P.aPos i') =
                  40 * (3 * P.t + 1) * M * P.aPos i' := by ring
              linarith
            have hlt4 : 200 * (3 * P.t + 1) * P.aPos j' + 4 * M * P.aPos j' <
                10 * M * P.aPos j' := by
              have ha_posj : 0 < P.aPos j' := by have := P.haPos_ge j'; omega
              have hc : 200 * (3 * P.t + 1) + 4 * M < 10 * M := by dsimp [M]; omega
              have hmul := Nat.mul_lt_mul_of_pos_right hc ha_posj
              linarith
            have h2 : 10 * M * (4 * (3 * P.t + 1) * rem) < 10 * M * P.aPos j' := by
              have heq : 10 * M * (4 * (3 * P.t + 1) * rem) =
                  10 * (4 * (3 * P.t + 1) * (M * rem)) := by ring
              linarith
            exact Nat.lt_of_mul_lt_mul_left h2
          have hrem_lt : rem < P.aPos j' := by
            have : rem ≤ 4 * (3 * P.t + 1) * rem := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have hℓ_eq : ℓ = rem := by
            dsimp only [ℓ, e]
            rw [hai, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          rw [hai, hℓ_eq]
          refine ⟨hrem_bound, ?_⟩
          have h1 := P.haPos_mod3 i'
          have h2 := P.haPos_mod3 j'
          have h3 := P.pref.hκ_mod3 i'
          have h4 := P.pref.hκ_mod3 j'
          have hmod : (P.pref.κ j' * P.aPos i') % 3 =
              ((P.pref.κ i' - 1) * P.aPos j' + rem) % 3 :=
            congrArg (· % 3) hdecomp
          have hκi_sub : (P.pref.κ i' - 1) % 3 = 2 := by omega
          have hL3 : (P.pref.κ j' * P.aPos i') % 3 = 0 := by rw [Nat.mul_mod, h4, h1]
          have hR3 : ((P.pref.κ i' - 1) * P.aPos j' + rem) % 3 = (1 + rem % 3) % 3 := by
            rw [Nat.add_mod, Nat.mul_mod, hκi_sub, h2]
          rw [hL3, hR3] at hmod
          omega
        · have hc := P.pref.hcompat j' i' hgt'
          have hc5 : P.pref.κ j' * P.aPos i' ≡ 5 [MOD P.aPos j'] := by
            dsimp only [aPos]
            have hmul := hc.mul_left' 5
            simpa [mul_left_comm, mul_assoc] using hmul
          have h5_lt : 5 < P.aPos j' := by have := P.haPos_ge j'; omega
          have hℓ_eq : ℓ = 5 := by
            dsimp only [ℓ, e]
            rw [hai]
            rw [Nat.ModEq, Nat.mod_eq_of_lt h5_lt] at hc5
            exact hc5
          rw [hai, hℓ_eq]
          refine ⟨?_, ?_⟩
          · have hd := P.pref.hd_def j'
            have hκ := P.pref.hκ_ge j'
            have h1 : P.aPos j' = 150 * (3 * P.t + 1) * (P.pref.κ j' - 1) + 5 := by
              dsimp [aPos]; rw [hd]; ring
            have h2 : 5 ≤ P.pref.κ j' - 1 := by omega
            have h3 : 150 * (3 * P.t + 1) * 5 ≤ 150 * (3 * P.t + 1) * (P.pref.κ j' - 1) :=
              Nat.mul_le_mul_left _ h2
            omega
          · have := P.haPos_mod3 i'; omega
    refine ⟨hR_pos, ?_, ?_⟩
    · have hmul : 4 * (3 * P.t + 1) * (P.aPos j' * R) < 4 * P.aPos j' * P.n := by
        rw [hR_mul]
        have h1 : 4 * (3 * P.t + 1) * ℓ * P.n < P.aPos j' * P.n :=
          Nat.mul_lt_mul_of_pos_right hkey.1 P.hn_pos
        have ha_ge1 : 1 ≤ P.aPos j' := by have := P.haPos_ge j'; omega
        have h2 : P.n ≤ P.aPos j' * P.n := Nat.le_mul_of_pos_left P.n ha_ge1
        linarith
      have hmul' : 4 * P.aPos j' * ((3 * P.t + 1) * R) < 4 * P.aPos j' * P.n := by linarith
      exact Nat.lt_of_mul_lt_mul_left hmul'
    · have hmod := congrArg (· % 3) hR_mul
      have hL3 : (P.aPos j' * R) % 3 = (2 * (R % 3)) % 3 := by
        rw [Nat.mul_mod, P.haPos_mod3 j']
      have hR3 : (P.aNat i + ℓ * P.n) % 3 = (P.aNat i + ℓ) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, P.hn_mod3, mul_one, Nat.mod_mod, ← Nat.add_mod]
      rw [hL3, hR3, hkey.2] at hmod
      change R % 3 = 2
      omega

/-- Existence of the full parameter bundle for any `r ≥ 1`. -/
lemma exists_params (r : ℕ) (hr : 1 ≤ r) : Nonempty (Params r) := by
  let t : ℕ := if 5 ∣ (3 * r + 1) then r + 1 else r
  have ht : r ≤ t := by dsimp [t]; split_ifs <;> omega
  let q : ℕ := 3 * t + 1
  have hq_ge : 4 ≤ q := by omega
  have hq_mod3 : q % 3 = 1 := by omega
  have hq_ndvd5 : ¬ 5 ∣ q := by
    dsimp only [q, t]
    split_ifs with h5
    · rcases h5 with ⟨c, hc⟩; omega
    · exact h5
  have hcop_q_3 : Nat.Coprime q 3 := coprime_of_mod_eq_one hq_mod3
  have hcop_q_5 : Nat.Coprime q 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hq_ndvd5).symm
  have hcop_q_15 : Nat.Coprime q 15 := Nat.Coprime.mul_right hcop_q_3 hcop_q_5
  obtain ⟨pref⟩ := ParamPrefix.exists_prefix q hq_ge (3 * t)
  let Pprod : ℕ := 5 * ∏ j : Fin (3 * t), pref.d j
  let L : ℕ := 3 * Pprod
  let moduli : Fin (3 * t + 3) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then q
    else if h2 : idx.1 = 2 then 5
    else pref.d ⟨idx.1 - 3, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx
    dsimp only [moduli]
    split_ifs
    · omega
    · omega
    · omega
    · exact pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij
    dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_q_3.symm
    · exact hcop35
    · exact (pref.hd_coprime_3 _).symm
    · exact hcop_q_3
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_q_5
    · exact (pref.hd_coprime_q _).symm
    · exact hcop35.symm
    · exact hcop_q_5.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (pref.hd_coprime_5 _).symm
    · exact pref.hd_coprime_3 _
    · exact pref.hd_coprime_q _
    · exact pref.hd_coprime_5 _
    · exact pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (3 * t + 3) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 1
    else if h1 : idx.1 = 1 then 0
    else if h2 : idx.1 = 2 then 4
    else
      let j : Fin (3 * t) := ⟨idx.1 - 3, by omega⟩
      have : NeZero (pref.d j) := ⟨by have := pref.hd_pos j; omega⟩
      (-((pref.κ j : ZMod (pref.d j))⁻¹)).val
  let B : ℕ := 1000 * (r + 1) * q * L ^ 2
  obtain ⟨n, hn_gt, hn_crt⟩ := exists_crt_gt moduli target hmod_pos hmod_cop B
  refine ⟨{
    hr := hr
    t := t
    ht := ht
    hcop_q_15 := hcop_q_15
    pref := pref
    n := n
    hn_mod3 := by
      have h := hn_crt ⟨0, by omega⟩
      simpa only [moduli, target, ↓reduceDIte, Nat.ModEq] using h
    hn_dvd_q := by
      have h := hn_crt ⟨1, by omega⟩
      have hne0 : (1 : ℕ) ≠ 0 := by omega
      simp only [moduli, target, hne0, ↓reduceDIte] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    hn_mod5 := by
      have h := hn_crt ⟨2, by omega⟩
      have hne0 : (2 : ℕ) ≠ 0 := by omega
      have hne1 : (2 : ℕ) ≠ 1 := by omega
      simpa only [moduli, target, hne0, hne1, ↓reduceDIte, Nat.ModEq] using h
    hn_compat := fun j => by
      have h := hn_crt ⟨j.1 + 3, by omega⟩
      have hne0 : j.1 + 3 ≠ 0 := by omega
      have hne1 : j.1 + 3 ≠ 1 := by omega
      have hne2 : j.1 + 3 ≠ 2 := by omega
      have hmod_eq : moduli ⟨j.1 + 3, by omega⟩ = pref.d j := by
        dsimp only [moduli]
        simp only [hne0, hne1, hne2, ↓reduceDIte]
        rfl
      have htar_eq : target ⟨j.1 + 3, by omega⟩ = (-((pref.κ j : ZMod (pref.d j))⁻¹)).val := by
        dsimp only [target]
        simp only [hne0, hne1, hne2, ↓reduceDIte]
        have hfin : (⟨j.1 + 3 - 3, by omega⟩ : Fin (3 * t)) = j := Fin.ext (by dsimp; omega)
        simp only [hfin]
      rw [hmod_eq, htar_eq] at h
      have : NeZero (pref.d j) := ⟨by have := pref.hd_pos j; omega⟩
      rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
      rw [ZMod.natCast_zmod_val] at h
      push_cast
      rw [h, mul_neg, zmod_mul_inv_of_coprime (pref.hκ_coprime_d hq_ge j), neg_add_cancel]
    hn_gt := hn_gt
  }⟩

/-! ## Section 3: Core `S` and Generic Classes `R` (Paper Section 4) -/

/-- The base allowed set `N_n` of residues modulo `n`. -/
def inN {r : ℕ} (P : Params r) (u : ZMod P.n) : Prop :=
  u.val = 1 ∨ u.val = P.n - 1 ∨ (0 < u.val ∧ u.val % 3 = 2)

instance instDecidableInN {r : ℕ} (P : Params r) (u : ZMod P.n) : Decidable (P.inN u) := by
  unfold inN; infer_instance

lemma inN_neg {r : ℕ} (P : Params r) {u : ZMod P.n} (hu : P.inN u) : P.inN (-u) := by
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have hlt := ZMod.val_lt u
  have hn3 := P.hn_mod3
  have hn_gt : 3 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have hneg_val : ∀ (x : ZMod P.n), 0 < x.val → (-x).val = P.n - x.val := by
    intro x hx
    rw [ZMod.neg_val]
    have hne : x ≠ 0 := by intro h0; subst h0; simp at hx
    simp [hne]
  rcases hu with h1 | h2 | ⟨hpos, hmod⟩
  · right; left; rw [hneg_val u (by omega), h1]
  · left; rw [hneg_val u (by omega), h2]; omega
  · right; right; rw [hneg_val u hpos]; omega

/-- The core direction set `S` (equation 24). -/
def S {r : ℕ} (P : Params r) : Finset (ZMod P.n) :=
  Finset.univ.filter fun s =>
    (∀ i : Fin (3 * P.t + 1), P.inN ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * s)) ∧
      s + s ≠ 0

lemma S_symm {r : ℕ} (P : Params r) : ∀ s ∈ P.S, -s ∈ P.S := by
  intro s hs
  rw [S, Finset.mem_filter] at hs ⊢
  refine ⟨Finset.mem_univ _, fun i => ?_, ?_⟩
  · rw [mul_neg]; exact P.inN_neg (hs.2.1 i)
  · intro h
    apply hs.2.2
    have : -(s + s) = 0 := by rwa [neg_add]
    exact neg_eq_zero.mp this

lemma S_no_zero {r : ℕ} (P : Params r) : (0 : ZMod P.n) ∉ P.S := by
  rw [S, Finset.mem_filter]
  rintro ⟨_, _, hne⟩
  exact hne (add_zero 0)

lemma S_no_inv {r : ℕ} (P : Params r) : ∀ s ∈ P.S, s + s ≠ 0 := by
  intro s hs
  rw [S, Finset.mem_filter] at hs
  exact hs.2.2

lemma S_has_a {r : ℕ} (P : Params r) : ∀ i : Fin (3 * P.t + 1), (P.aUnit i : ZMod P.n) ∈ P.S := by
  intro i
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      left
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
      have : Fact (1 < P.n) := ⟨hn_gt1⟩
      exact ZMod.val_one P.n
    · have h := P.ratio_short_and_mod3 i j hij
      rw [mul_comm]
      exact Or.inr (Or.inr ⟨h.1, h.2.2⟩)
  · intro h
    have h2 : (2 : ZMod P.n) * (P.aUnit i : ZMod P.n) = 0 := by
      rw [two_mul]; exact h
    have h20 : (2 : ZMod P.n) = 0 := by
      have h' := congrArg (· * (((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)) h2
      simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h'
      exact h'
    have hdvd : P.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.n).mp (by simpa using h20)
    have hle : P.n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have := P.hq_lt_n; have := P.hq_ge; omega

lemma a_distinct {r : ℕ} (P : Params r) :
    ∀ i j : Fin (3 * P.t + 1), i ≠ j →
      (P.aUnit i : ZMod P.n) ≠ (P.aUnit j : ZMod P.n) ∧
      (P.aUnit i : ZMod P.n) ≠ -(P.aUnit j : ZMod P.n) := by
  intro i j hij
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have : Fact (1 < P.n) := ⟨hn_gt1⟩
  have h := P.ratio_short_and_mod3 i j hij
  constructor
  · intro heq
    have h1 : (P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      rw [heq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv := h.2.2
    rw [h1, ZMod.val_one] at hv
    omega
  · intro heq
    have h1 : (P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = -1 := by
      rw [heq, neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv := h.2.2
    rw [h1, ZMod.neg_val, ite_eq_right (by intro h0; exact one_ne_zero h0), ZMod.val_one] at hv
    have := P.hn_mod3
    omega

lemma cond_i {r : ℕ} (P : Params r) :
    ∀ i : Fin (3 * P.t + 1), ∀ s ∈ P.S,
      let u := ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * s).val
      u = 1 ∨ u = P.n - 1 ∨ (0 < u ∧ u < P.n ∧ u % 3 = 2) := by
  intro i s hs
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter] at hs
  rcases hs.2.1 i with h1 | h2 | ⟨hpos, hmod⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hpos, ZMod.val_lt _, hmod⟩)

lemma cond_ii {r : ℕ} (P : Params r) :
    ∀ i j : Fin (3 * P.t + 1), i ≠ j →
      ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 3 * P.t + 1 → ℓ % 3 = 1 →
        (((ℓ : ZMod P.n) * (P.aUnit i : ZMod P.n) *
          (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val) % 3 = 2 := by
  intro i j hij ℓ _ hℓle hℓmod
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have h := P.ratio_short_and_mod3 i j hij
  set u := ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val
  have hu_lt : ℓ * u < P.n := lt_of_le_of_lt (Nat.mul_le_mul_right u hℓle) h.2.1
  have hmul : (ℓ : ZMod P.n) * (P.aUnit i : ZMod P.n) *
      (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = ((ℓ * u : ℕ) : ZMod P.n) := by
    rw [mul_assoc, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mul_mod, hℓmod, h.2.2]

/-- Generic residue condition (equation 26). -/
def IsGeneric {r : ℕ} (P : Params r) (s : ℕ) : Prop :=
  s % 3 = 2 ∧ ∀ j : Fin (3 * P.t), P.e j s % 3 = 2

lemma isGeneric_of_modEq {r : ℕ} (P : Params r) {s1 s2 : ℕ} (hmod : s1 ≡ s2 [MOD P.L]) :
    P.IsGeneric s1 ↔ P.IsGeneric s2 := by
  have h3 : s1 ≡ s2 [MOD 3] := hmod.of_dvd ⟨P.Pprod, rfl⟩
  have he : ∀ j : Fin (3 * P.t), P.e j s1 = P.e j s2 := by
    intro j
    have ha : s1 ≡ s2 [MOD P.aPos j] := hmod.of_dvd (P.haPos_dvd_L j)
    exact ha.mul_left (P.pref.κ j)
  constructor <;> rintro ⟨h, hj⟩ <;> refine ⟨?_, fun j => ?_⟩
  · rw [← h3]; exact h
  · rw [← he j]; exact hj j
  · rw [h3]; exact h
  · rw [he j]; exact hj j

lemma mem_S_of_isGeneric {r : ℕ} (P : Params r) {s : ℕ} (hs0 : 0 < s) (hsn : s < P.n)
    (hgen : P.IsGeneric s) (hnoinv : (s : ZMod P.n) + (s : ZMod P.n) ≠ 0) :
    (s : ZMod P.n) ∈ P.S := by
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_, hnoinv⟩
  by_cases hi0 : i.1 = 0
  · have ha_i : P.aNat i = 1 := by simp [aNat, hi0]
    have hinv : (((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self i
      rw [ha_i, Nat.cast_one, mul_one] at h2
      exact h2
    rw [hinv, one_mul]
    right; right
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
    exact ⟨hs0, hgen.1⟩
  · let j : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
    have hi_mk : i = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hi_mk]
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j hs0 hsn
    right; right
    rw [hval]
    set v := (s + P.e j s * P.n) / P.aPos j
    have hv_mul : P.aPos j * v = s + P.e j s * P.n := Nat.mul_div_cancel' hdvd
    have hv_pos : 0 < v := by
      by_contra h0
      have : v = 0 := by omega
      rw [this, mul_zero] at hv_mul
      omega
    have hv_mod : v % 3 = 2 := by
      have hm := congrArg (· % 3) hv_mul
      have hL3 : (P.aPos j * v) % 3 = (2 * (v % 3)) % 3 := by
        rw [Nat.mul_mod, P.haPos_mod3 j]
      have hR3 : (s + P.e j s * P.n) % 3 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hgen.1, hgen.2 j, P.hn_mod3]
      rw [hL3, hR3] at hm
      omega
    exact ⟨hv_pos, hv_mod⟩

/-- Helper CRT on the `3 * t + 2` pairwise coprime moduli `{3, 5, d_0, ..., d_{3t-1}}`. -/
lemma exists_crt_L {r : ℕ} (P : Params r) (r3 r5 : ℕ) (E : Fin (3 * P.t) → ℕ)
    (hE5 : ∀ j, E j % 5 = r5 % 5) (hElt : ∀ j, E j < P.aPos j) :
    ∃ s : ℕ, s < P.L ∧ s % 3 = r3 % 3 ∧ s % 5 = r5 % 5 ∧ ∀ j, P.e j s = E j := by
  let moduli : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then 5
    else P.pref.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx; dsimp only [moduli]
    split_ifs
    · omega
    · omega
    · exact P.pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij; dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop35
    · exact (P.pref.hd_coprime_3 _).symm
    · exact hcop35.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.pref.hd_coprime_5 _).symm
    · exact P.pref.hd_coprime_3 _
    · exact P.pref.hd_coprime_5 _
    · exact P.pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then r3
    else if h1 : idx.1 = 1 then r5
    else
      let j : Fin (3 * P.t) := ⟨idx.1 - 2, by omega⟩
      have : NeZero (P.pref.d j) := ⟨by have := P.pref.hd_pos j; omega⟩
      (((P.pref.κ j : ZMod (P.pref.d j))⁻¹) * (E j : ZMod (P.pref.d j))).val
  obtain ⟨s0, _, hs0⟩ := exists_crt_gt moduli target hmod_pos hmod_cop 0
  let s : ℕ := s0 % P.L
  have hs_modL : s ≡ s0 [MOD P.L] := Nat.mod_modEq s0 P.L
  have h5_dvd_L : 5 ∣ P.L := ⟨3 * ∏ k : Fin (3 * P.t), P.pref.d k, by dsimp [L, Pprod]; ring⟩
  have hs5_eq : s ≡ r5 [MOD 5] := by
    have h1 := hs0 ⟨1, by omega⟩
    have hne0 : (1 : ℕ) ≠ 0 := by omega
    simp only [moduli, target, hne0, ↓reduceDIte] at h1
    exact (hs_modL.of_dvd h5_dvd_L).trans h1
  refine ⟨s, Nat.mod_lt _ P.hL_pos, ?_, hs5_eq, ?_⟩
  · have h1 := hs0 ⟨0, by omega⟩
    simp only [moduli, target, ↓reduceDIte] at h1
    exact (hs_modL.of_dvd ⟨P.Pprod, rfl⟩).trans h1
  · intro j
    have hκs5 : P.pref.κ j * s ≡ E j [MOD 5] := by
      rw [Nat.ModEq, Nat.mul_mod, P.pref.hκ_mod5 j, one_mul, Nat.mod_mod, hs5_eq, hE5 j]
    have hds : s ≡ target ⟨j.1 + 2, by omega⟩ [MOD P.pref.d j] := by
      have h1 := hs0 ⟨j.1 + 2, by omega⟩
      have hne0 : j.1 + 2 ≠ 0 := by omega
      have hne1 : j.1 + 2 ≠ 1 := by omega
      have hm : moduli ⟨j.1 + 2, by omega⟩ = P.pref.d j := by
        dsimp only [moduli]; simp only [hne0, hne1, ↓reduceDIte]
        rfl
      rw [hm] at h1
      exact (hs_modL.of_dvd (dvd_mul_of_dvd_right (P.hd_dvd_Pprod j) 3)).trans h1
    have hκsd : P.pref.κ j * s ≡ E j [MOD P.pref.d j] := by
      have : NeZero (P.pref.d j) := ⟨by have := P.pref.hd_pos j; omega⟩
      have htar : target ⟨j.1 + 2, by omega⟩ =
          (((P.pref.κ j : ZMod (P.pref.d j))⁻¹) * (E j : ZMod (P.pref.d j))).val := by
        dsimp only [target]
        have hne0 : j.1 + 2 ≠ 0 := by omega
        have hne1 : j.1 + 2 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte]
        have hfin : (⟨j.1 + 2 - 2, by omega⟩ : Fin (3 * P.t)) = j := Fin.ext (by dsimp; omega)
        simp only [hfin]
      rw [htar] at hds
      rw [← ZMod.natCast_eq_natCast_iff] at hds ⊢
      rw [ZMod.natCast_zmod_val] at hds
      push_cast
      rw [hds, ← mul_assoc, zmod_mul_inv_of_coprime (P.pref.hκ_coprime_d P.hq_ge j), one_mul]
    have hκsa : P.pref.κ j * s ≡ E j [MOD P.aPos j] :=
      modEq_mul_of_coprime (P.pref.hd_coprime_5 j).symm hκs5 hκsd
    dsimp only [e]
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hElt j)] at hκsa
    exact hκsa

/-- Block size `m_j = (d_j - 1) / 3`. -/
def mBlock {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : ℕ := (P.pref.d j - 1) / 3

lemma h3_mBlock {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    3 * P.mBlock j + 1 = P.pref.d j := by
  have := P.pref.hd_mod3 j
  have := P.pref.hd_pos j
  dsimp only [mBlock]; omega

lemma hmBlock_pos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : 1 ≤ P.mBlock j := by
  have := P.pref.hd_ge P.hq_ge j
  dsimp only [mBlock]; omega

/-- 5-block CRT parameterization of generic residues (equations 27-28). -/
lemma exists_generic_block {r : ℕ} (P : Params r) (h : Fin 5) (y : Fin (3 * P.t) → ℕ)
    (hy : ∀ j, y j ≤ if h.1 = 0 then P.mBlock j else P.mBlock j - 1) :
    ∃ s : ℕ, s < P.L ∧ P.IsGeneric s ∧ s % 3 = 2 ∧ s % 5 = (2 + 3 * h.1) % 5 ∧
      ∀ j, P.e j s = 2 + 3 * h.1 + 15 * y j := by
  let E : Fin (3 * P.t) → ℕ := fun j => 2 + 3 * h.1 + 15 * y j
  have hE5 : ∀ j, E j % 5 = (2 + 3 * h.1) % 5 := fun j => by dsimp only [E]; omega
  have hElt : ∀ j, E j < P.aPos j := fun j => by
    have h3m := P.h3_mBlock j
    have hyj := hy j
    have hh := h.2
    have hmpos := P.hmBlock_pos j
    dsimp only [E, aPos]
    split_ifs at hyj with hh0
    · rw [hh0]; omega
    · omega
  obtain ⟨s, hsL, hs3, hs5, hse⟩ := P.exists_crt_L 2 (2 + 3 * h.1) E hE5 hElt
  refine ⟨s, hsL, ⟨by omega, fun j => by rw [hse j]; dsimp only [E]; omega⟩, by omega, hs5, hse⟩

/-! ## Section 4: Rational Fractional-Part & Deficit Helpers + Exact Character Rigidity (Sec 5) -/

/-- Congruence modulo `ℤ` in `ℚ`: `x - y ∈ ℤ`. -/
def ModOne (x y : ℚ) : Prop := ∃ k : ℤ, x - y = (k : ℚ)

lemma modOne_refl (x : ℚ) : ModOne x x := ⟨0, by simp⟩

lemma modOne_symm {x y : ℚ} (h : ModOne x y) : ModOne y x := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

lemma modOne_trans {x y z : ℚ} (h1 : ModOne x y) (h2 : ModOne y z) : ModOne x z := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by push_cast; linarith⟩

lemma modOne_add {x1 y1 x2 y2 : ℚ} (h1 : ModOne x1 y1) (h2 : ModOne x2 y2) :
    ModOne (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by push_cast; linarith⟩

lemma modOne_sub {x1 y1 x2 y2 : ℚ} (h1 : ModOne x1 y1) (h2 : ModOne x2 y2) :
    ModOne (x1 - x2) (y1 - y2) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by push_cast; linarith⟩

lemma modOne_intCast (k : ℤ) : ModOne (k : ℚ) 0 := ⟨k, by simp⟩

lemma modOne_fract (x : ℚ) : ModOne x (Int.fract x) :=
  ⟨⌊x⌋, by unfold Int.fract; ring⟩

lemma fract_eq_of_modOne {x y : ℚ} (h : ModOne x y) : Int.fract x = Int.fract y := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + (k : ℚ) := by linarith
  rw [hx, Int.fract_add_intCast]

lemma modOne_div_of_dvd {a b : ℤ} {m : ℕ} (hm : 0 < m) (hdvd : (m : ℤ) ∣ (a - b)) :
    ModOne ((a : ℚ) / (m : ℚ)) ((b : ℚ) / (m : ℚ)) := by
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]
  exact_mod_cast hq

lemma modOne_sum {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i ∈ s, ModOne (f i) (g i)) : ModOne (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact modOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma fract_sub_eq_of_Icc {x y d : ℚ} (hmod : ModOne (x - y) d)
    (hx1 : (1 / 3 : ℚ) ≤ Int.fract x) (hx2 : Int.fract x ≤ 2 / 3)
    (hy1 : (1 / 3 : ℚ) ≤ Int.fract y) (hy2 : Int.fract y ≤ 2 / 3)
    (hd : |d| < 1 / 2) : Int.fract x - Int.fract y = d := by
  have h1 : ModOne (Int.fract x - Int.fract y) (x - y) :=
    modOne_sub (modOne_symm (modOne_fract x)) (modOne_symm (modOne_fract y))
  rcases modOne_trans h1 hmod with ⟨k, hk⟩
  have habs : |(Int.fract x - Int.fract y) - d| < 1 := by
    have hxy : |Int.fract x - Int.fract y| ≤ 1 / 3 := by
      rw [abs_le]; constructor <;> linarith
    calc |(Int.fract x - Int.fract y) - d|
        ≤ |Int.fract x - Int.fract y| + |d| := abs_sub _ _
      _ < 1 / 3 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  exact eq_of_sub_eq_int_of_abs_lt_one hk habs

lemma fract_div_nat_eq (z : ℤ) {n : ℕ} (hn : 0 < n) :
    Int.fract ((z : ℚ) / (n : ℚ)) = (((z % (n : ℤ)).toNat : ℕ) : ℚ) / (n : ℚ) := by
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hmod_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hpos
  have htoNat : ((z % (n : ℤ)).toNat : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv : z = (n : ℤ) * (z / (n : ℤ)) + ((z % (n : ℤ)).toNat : ℤ) := by
    rw [htoNat]
    exact (Int.mul_ediv_add_emod z (n : ℤ)).symm
  have hdivQ : (z : ℚ) = (n : ℚ) * ((z / (n : ℤ) : ℤ) : ℚ) +
      (((z % (n : ℤ)).toNat : ℕ) : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) hdiv
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  have hq : (z : ℚ) / (n : ℚ) =
      (((z % (n : ℤ)).toNat : ℕ) : ℚ) / (n : ℚ) + ((z / (n : ℤ) : ℤ) : ℚ) := by
    field_simp [hne]
    linarith
  rw [hq, Int.fract_add_intCast, Int.fract_eq_self]
  constructor
  · positivity
  · rw [div_lt_one (by exact_mod_cast hn)]
    have : ((z % (n : ℤ)).toNat : ℤ) < (n : ℤ) := by omega
    exact_mod_cast this

lemma deficit_neg_s {n : ℕ} (hn : 0 < n) (K : ℤ) (s : ZMod n) :
    WS42Common.deficit n K (-s) = WS42Common.deficit n K s := by
  have : NeZero n := ⟨by omega⟩
  by_cases hs : s = 0
  · subst hs; simp
  · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs ((ZMod.val_eq_zero s).mp h0)
    have hs_lt : s.val < n := ZMod.val_lt s
    have hneg_val : (-s).val = n - s.val := by rw [ZMod.neg_val, ite_eq_right hs]
    dsimp only [WS42Common.deficit]
    rw [hneg_val]
    set x : ℤ := (K * (s.val : ℤ)) % (n : ℤ)
    have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hx_lt : x < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hsub : (K * ((n - s.val : ℕ) : ℤ)) % (n : ℤ) = (-x) % (n : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hs_lt)]
      have heq : K * ((n : ℤ) - (s.val : ℤ)) = K * (n : ℤ) + -(K * (s.val : ℤ)) := by ring
      rw [heq, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
      have h1 : (-(K * (s.val : ℤ))) % (n : ℤ) = (-x) % (n : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod (K * (s.val : ℤ)) (n : ℤ)
        have h2 : -(K * (s.val : ℤ)) = (n : ℤ) * (-(K * (s.val : ℤ) / (n : ℤ))) + (-x) := by
          dsimp only [x]; linarith
        rw [h2, Int.mul_add_emod_self_left]
      exact h1
    rw [hsub]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hmod_neg : (-x) % (n : ℤ) = (n : ℤ) - x := by
        have h1 : (-x) % (n : ℤ) = ((n : ℤ) - x) % (n : ℤ) := by
          have : (n : ℤ) - x = (n : ℤ) * 1 + (-x) := by ring
          rw [this, Int.mul_add_emod_self_left]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod_neg]
      have h1 : ((n : ℤ) - x).toNat = n - x.toNat := by omega
      rw [h1]
      have h2 : n - (n - x.toNat) = x.toNat := by omega
      rw [h2, min_comm]

lemma deficit_eq_one_of_mul_modEq {n : ℕ} (hn : 1 < n) (hn3 : n % 3 = 1) (K : ℤ) (s : ZMod n)
    (h : K * (s.val : ℤ) ≡ (((n - 1) / 3 : ℕ) : ℤ) [ZMOD n] ∨
         K * (s.val : ℤ) ≡ -(((n - 1) / 3 : ℕ) : ℤ) [ZMOD n]) :
    WS42Common.deficit n K s = 1 := by
  dsimp only [WS42Common.deficit]
  set m : ℕ := (n - 1) / 3
  have h3m : 3 * m + 1 = n := by omega
  have hm_pos : 0 < m := by omega
  rcases h with h1 | h2
  · have hm_mod : ((m : ℤ)) % (n : ℤ) = (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.ModEq, hm_mod] at h1
    rw [h1, Int.toNat_natCast]
    have hmin : min m (n - m) = m := min_eq_left (by omega)
    rw [hmin]; omega
  · have hmod_neg : (-((m : ℤ))) % (n : ℤ) = ((n - m : ℕ) : ℤ) := by
      have h1 : (-((m : ℤ))) % (n : ℤ) = ((n : ℤ) - (m : ℤ)) % (n : ℤ) := by
        have : (n : ℤ) - (m : ℤ) = (n : ℤ) * 1 + (-((m : ℤ))) := by ring
        rw [this, Int.mul_add_emod_self_left]
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega), Nat.cast_sub (by omega)]
    rw [Int.ModEq, hmod_neg] at h2
    rw [h2, Int.toNat_natCast]
    have hmin : min (n - m) (n - (n - m)) = m := by omega
    rw [hmin]; omega

lemma modOne_mul_mod_div (a : ℤ) (s m : ℕ) (hm : 0 < m) :
    ModOne ((a : ℚ) * (s : ℚ) / (m : ℚ)) ((a : ℚ) * ((s % m : ℕ) : ℚ) / (m : ℚ)) := by
  refine ⟨a * ((s / m : ℕ) : ℤ), ?_⟩
  have hdiv : (s : ℚ) = (m : ℚ) * ((s / m : ℕ) : ℚ) + ((s % m : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod s m).symm
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdiv, Int.cast_mul, Int.cast_natCast]
  field_simp [hne]
  ring

/-- Partial-fraction decomposition of `(p : ℚ) / (P.L : ℚ)` into `3, 5, d_j` terms. -/
lemma partial_fraction_L {r : ℕ} (P : Params r) (p : ℤ) :
    ∃ (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ),
      (p : ℚ) / (P.L : ℚ) =
        (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ) ∧
      (∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j)) ∧
      (∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
        ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
          ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ))) := by
  let moduli : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then 5
    else P.pref.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx; dsimp only [moduli]; split_ifs <;> first | omega | exact P.pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij; dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop35
    · exact (P.pref.hd_coprime_3 _).symm
    · exact hcop35.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.pref.hd_coprime_5 _).symm
    · exact P.pref.hd_coprime_3 _
    · exact P.pref.hd_coprime_5 _
    · exact P.pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  have hprod : (∏ idx : Fin (3 * P.t + 2), (moduli idx : ℚ)) = (P.L : ℚ) := by
    have hnat : (∏ idx : Fin (3 * P.t + 2), moduli idx) = P.L := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : moduli 0 = 3 := rfl
      have h1 : moduli (Fin.succ 0) = 5 := rfl
      have hrest :
          (∏ j : Fin (3 * P.t), moduli j.succ.succ) = ∏ j : Fin (3 * P.t), P.pref.d j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [moduli, Fin.succ]
        have hne0 : j.1 + 1 + 1 ≠ 0 := by omega
        have hne1 : j.1 + 1 + 1 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte]
        rfl
      rw [h0, h1, hrest]
      rfl
    rw [← hnat]; push_cast; rfl
  obtain ⟨W, z0, hW⟩ := exists_partial_fraction_mod_int moduli hmod_pos hmod_cop p
  rw [hprod] at hW
  let u : ℤ := W 0
  let v : ℤ := W (Fin.succ 0)
  let w : Fin (3 * P.t) → ℤ := fun j => W j.succ.succ
  have hsumW : (∑ idx : Fin (3 * P.t + 2), (W idx : ℚ) / (moduli idx : ℚ)) =
      (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (moduli 0 : ℚ) = 3 := by norm_num [moduli]
    have h1 : (moduli (Fin.succ 0) : ℚ) = 5 := by norm_num [moduli]
    have hrest : (∑ j : Fin (3 * P.t), (W j.succ.succ : ℚ) / (moduli j.succ.succ : ℚ)) =
        ∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [moduli, w, Fin.succ]
      have hne0 : j.1 + 1 + 1 ≠ 0 := by omega
      have hne1 : j.1 + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceDIte]
      rfl
    rw [h0, h1, hrest]; ring
  rw [hsumW] at hW
  have hinv : ∀ j : Fin (3 * P.t), ∃ inv : ℕ, P.pref.κ j * inv ≡ 1 [MOD P.pref.d j] :=
    fun j => exists_nat_mul_modEq_one (P.pref.hd_pos j) (P.pref.hκ_coprime_d P.hq_ge j)
  choose κinv hκinv using hinv
  let c : Fin (3 * P.t) → ℤ := fun j => w j * (κinv j : ℤ)
  have hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j) := by
    intro j
    have h1 : P.pref.κ j * κinv j ≡ 1 [MOD P.pref.d j] := hκinv j
    have h2 : (P.pref.d j : ℤ) ∣ ((P.pref.κ j : ℤ) * (κinv j : ℤ) - 1) := by
      rw [← Int.modEq_iff_dvd]
      have h1' := Int.natCast_modEq_iff.mpr h1
      simpa using h1'.symm
    rcases h2 with ⟨q0, hq0⟩
    refine ⟨w j * q0, ?_⟩
    dsimp only [c]
    have : w j * (κinv j : ℤ) * (P.pref.κ j : ℤ) - w j =
        w j * ((P.pref.κ j : ℤ) * (κinv j : ℤ) - 1) := by ring
    rw [this, hq0]; ring
  refine ⟨u, v, w, c, z0, by linarith, hcdvd, ?_⟩
  intro s
  have hexp : ((p : ℚ) / (P.L : ℚ)) * (s : ℚ) =
      ((z0 * (s : ℤ) : ℤ) : ℚ) + (u : ℚ) * (s : ℚ) / 3 + (v : ℚ) * (s : ℚ) / 5 +
      ∑ j : Fin (3 * P.t), (w j * (s : ℤ) : ℚ) / (P.pref.d j : ℚ) := by
    rw [hW]
    simp only [add_mul, Finset.sum_mul, div_mul_eq_mul_div]
    push_cast
    ring
  rw [hexp]
  have hz0 : ModOne ((z0 * (s : ℤ) : ℤ) : ℚ) 0 := modOne_intCast _
  have hu3 : ModOne ((u : ℚ) * (s : ℚ) / 3) ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3) := by
    simpa using modOne_mul_mod_div u s 3 (by omega)
  have hv5 : ModOne ((v : ℚ) * (s : ℚ) / 5) ((v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5) := by
    simpa using modOne_mul_mod_div v s 5 (by omega)
  have hsum : ModOne (∑ j : Fin (3 * P.t), (w j * (s : ℤ) : ℚ) / (P.pref.d j : ℚ))
      (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) := by
    refine modOne_sum Finset.univ _ _ fun j _ => ?_
    have he_mod : (P.pref.d j : ℤ) ∣ ((P.e j s : ℤ) - (P.pref.κ j : ℤ) * (s : ℤ)) := by
      have h1 : P.e j s ≡ P.pref.κ j * s [MOD P.aPos j] := Nat.mod_modEq _ _
      have h2 : P.e j s ≡ P.pref.κ j * s [MOD P.pref.d j] := h1.of_dvd ⟨5, by dsimp [aPos]; ring⟩
      rw [← Int.modEq_iff_dvd]
      exact (Int.natCast_modEq_iff.mpr h2).symm
    rcases he_mod with ⟨q1, hq1⟩
    rcases hcdvd j with ⟨q2, hq2⟩
    have hdvd : (P.pref.d j : ℤ) ∣ (w j * (s : ℤ) - c j * (P.e j s : ℤ)) := by
      refine ⟨-(c j * q1 + (s : ℤ) * q2), ?_⟩
      have h1 : (P.e j s : ℤ) = (P.pref.κ j : ℤ) * (s : ℤ) + (P.pref.d j : ℤ) * q1 := by linarith
      have h2 : c j * (P.pref.κ j : ℤ) = w j + (P.pref.d j : ℤ) * q2 := by linarith
      rw [h1]
      calc w j * (s : ℤ) - c j * ((P.pref.κ j : ℤ) * (s : ℤ) + (P.pref.d j : ℤ) * q1)
          = (w j - c j * (P.pref.κ j : ℤ)) * (s : ℤ) - c j * (P.pref.d j : ℤ) * q1 := by ring
        _ = (P.pref.d j : ℤ) * -(c j * q1 + (s : ℤ) * q2) := by rw [h2]; ring
    simpa [mul_div_assoc] using modOne_div_of_dvd (P.pref.hd_pos j) hdvd
  have htot := modOne_add (modOne_add (modOne_add hz0 hu3) hv5) hsum
  simpa only [zero_add] using htot

/-- Block formula modulo `1` when `j0` is the sole active coordinate with
`d_{j0} ∣ 15 c_{j0} - 1`. -/
lemma rigidity_one_active_block_mod {r : ℕ} (P : Params r) (p u v : ℤ)
    (c : Fin (3 * P.t) → ℤ) (j0 : Fin (3 * P.t))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i)
    (h : Fin 5) (y0 s : ℕ) (hs3 : s % 3 = 2) (hs5 : s % 5 = (2 + 3 * h.1) % 5)
    (hse : P.e j0 s = 2 + 3 * h.1 + 15 * y0) :
    ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((2 * (u : ℚ)) / 3 + ((3 * v - 1 : ℤ) : ℚ) * ((2 + 3 * h.1 : ℕ) : ℚ) / 15 +
        ((2 + 3 * h.1 : ℕ) : ℚ) / (15 * (P.pref.d j0 : ℚ)) + (y0 : ℚ) / (P.pref.d j0 : ℚ)) := by
  have hd_pos : 0 < P.pref.d j0 := P.pref.hd_pos j0
  have hd_mod15 : P.pref.d j0 % 15 = 1 := P.pref.hd_mod15 j0
  have hdQ_ne : (P.pref.d j0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 : ℤ := (1 - (P.pref.d j0 : ℤ)) / 15
  have hc0_mul : 15 * c0 = 1 - (P.pref.d j0 : ℤ) := by dsimp only [c0]; omega
  have hc_mod : (P.pref.d j0 : ℤ) ∣ (c j0 - c0) := by
    have h15 : (P.pref.d j0 : ℤ) ∣ 15 * (c j0 - c0) := by
      rcases hactive with ⟨q0, hq0⟩
      exact ⟨q0 + 1, by linarith⟩
    have hcop15 : IsCoprime (P.pref.d j0 : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 j0) (P.pref.hd_coprime_5 j0)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  have hsum_single : ModOne (∑ i : Fin (3 * P.t), (c i : ℚ) * (P.e i s : ℚ) / (P.pref.d i : ℚ))
      ((c j0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hrest0 : ModOne (∑ i ∈ Finset.univ.erase j0,
        (c i : ℚ) * (P.e i s : ℚ) / (P.pref.d i : ℚ)) 0 := by
      rw [show (0 : ℚ) = ∑ _i ∈ Finset.univ.erase j0, (0 : ℚ) by simp]
      refine modOne_sum _ _ _ fun i hi => ?_
      rcases hzero i (Finset.mem_erase.mp hi).1 with ⟨qi, hqi⟩
      refine ⟨qi * (P.e i s : ℤ), ?_⟩
      have hdi_ne : (P.pref.d i : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos i; omega)
      have hqiQ : (c i : ℚ) = (P.pref.d i : ℚ) * (qi : ℚ) := by exact_mod_cast hqi
      rw [hqiQ]; field_simp [hdi_ne]; push_cast; ring
    simpa only [add_zero] using modOne_add (modOne_refl _) hrest0
  have h3eq : (u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 = (2 * (u : ℚ)) / 3 := by
    rw [hs3]; push_cast; ring
  have h5mod : ModOne ((v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5)
      ((v : ℚ) * ((2 + 3 * h.1 : ℕ) : ℚ) / 5) := by
    rw [hs5]
    exact modOne_symm (by simpa using modOne_mul_mod_div v (2 + 3 * h.1) 5 (by omega))
  have hc0_step : ModOne ((c j0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ))
      ((c0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ)) := by
    rcases hc_mod with ⟨qc, hqc⟩
    refine ⟨qc * (P.e j0 s : ℤ), ?_⟩
    have hqcQ : (c j0 : ℚ) - (c0 : ℚ) = (P.pref.d j0 : ℚ) * (qc : ℚ) := by exact_mod_cast hqc
    field_simp [hdQ_ne]; push_cast
    linear_combination (P.e j0 s : ℚ) * hqcQ
  have hc0_alg : ModOne ((c0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ))
      (-((2 + 3 * h.1 : ℕ) : ℚ) / 15 + ((2 + 3 * h.1 : ℕ) : ℚ) / (15 * (P.pref.d j0 : ℚ)) +
        (y0 : ℚ) / (P.pref.d j0 : ℚ)) := by
    rw [hse]
    refine ⟨-(y0 : ℤ), ?_⟩
    have hc0Q : (15 : ℚ) * (c0 : ℚ) = 1 - (P.pref.d j0 : ℚ) := by exact_mod_cast hc0_mul
    push_cast; field_simp [hdQ_ne]
    linear_combination ((2 + 3 * (h.1 : ℚ)) + 15 * (y0 : ℚ)) * hc0Q
  have hcomb := modOne_trans (hdecomp s)
    (modOne_add (modOne_add (by rw [h3eq]; exact modOne_refl _) h5mod)
      (modOne_trans hsum_single (modOne_trans hc0_step hc0_alg)))
  refine modOne_trans hcomb ⟨0, ?_⟩
  push_cast; ring

/-- Deduce `u ≡ 1 [3]`, `v ≡ 2 [5]`, and `-2/(3a) ≤ β ≤ 1/a` in the single-active case. -/
lemma rigidity_one_active_uv_bounds {r : ℕ} (P : Params r) (p : ℤ) (β : ℚ)
    (u v : ℤ) (c : Fin (3 * P.t) → ℤ) (j0 : Fin (3 * P.t))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i) :
    ∃ (qu qv : ℤ), u = 3 * qu + 1 ∧ v = 5 * qv + 2 ∧
      -(2 : ℚ) / (3 * (P.aPos j0 : ℚ)) ≤ β ∧ β ≤ 1 / (P.aPos j0 : ℚ) := by
  have hblock := P.rigidity_one_active_block_mod p u v c j0 hdecomp hactive hzero
  set d : ℕ := P.pref.d j0
  set m : ℕ := P.mBlock j0
  have hd_ge : 601 ≤ d := P.pref.hd_ge P.hq_ge j0
  have h3m : 3 * m + 1 = d := P.h3_mBlock j0
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hdQ_ne : (d : ℚ) ≠ 0 := ne_of_gt hdQ_pos
  have hex_hy : ∀ (h : Fin 5) (y0 : ℕ), y0 ≤ (if h.1 = 0 then m else m - 1) →
      ∃ s : ℕ, P.IsGeneric s ∧ s % 3 = 2 ∧ s % 5 = (2 + 3 * h.1) % 5 ∧
        P.e j0 s = 2 + 3 * h.1 + 15 * y0 := by
    intro h y0 hy0
    let y : Fin (3 * P.t) → ℕ := Function.update (fun _ => 0) j0 y0
    have hy : ∀ j, y j ≤ if h.1 = 0 then P.mBlock j else P.mBlock j - 1 := by
      intro j; dsimp only [y]
      by_cases hjj : j = j0
      · subst hjj; rw [Function.update_self]; exact hy0
      · rw [Function.update_of_ne hjj]; exact Nat.zero_le _
    obtain ⟨s, _, hgen, hs3, hs5, hse⟩ := P.exists_generic_block h y hy
    refine ⟨s, hgen, hs3, hs5, ?_⟩
    have := hse j0; dsimp only [y] at this; rw [Function.update_self] at this; exact this
  have htele : ∀ (h : Fin 5) (y0 : ℕ) (_hy0 : y0 ≤ if h.1 = 0 then m else m - 1)
      (s0 sy : ℕ), P.IsGeneric s0 → P.IsGeneric sy →
      s0 % 3 = 2 → s0 % 5 = (2 + 3 * h.1) % 5 → P.e j0 s0 = 2 + 3 * h.1 →
      sy % 3 = 2 → sy % 5 = (2 + 3 * h.1) % 5 → P.e j0 sy = 2 + 3 * h.1 + 15 * y0 →
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (sy : ℚ)) =
        Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) + (y0 : ℚ) / (d : ℚ) := by
    intro h y0
    induction y0 with
    | zero =>
      intro _ s0 sy _ _ hs03 hs05 hs0e hsy3 hsy5 hsye
      have h1 := hblock h 0 s0 hs03 hs05 (by simpa using hs0e)
      have h2 := hblock h 0 sy hsy3 hsy5 (by simpa using hsye)
      have heq := fract_eq_of_modOne (modOne_trans h2 (modOne_symm h1))
      simp [heq]
    | succ k ih =>
      intro hk s0 sy hgs0 hgsy hs03 hs05 hs0e hsy3 hsy5 hsye
      have hk_le : k ≤ if h.1 = 0 then m else m - 1 := by omega
      obtain ⟨sk, hgsk, hsk3, hsk5, hske⟩ := hex_hy h k hk_le
      have hih := ih hk_le s0 sk hgs0 hgsk hs03 hs05 hs0e hsk3 hsk5 hske
      have hmod_step : ModOne (((p : ℚ) / (P.L : ℚ)) * (sy : ℚ) -
          ((p : ℚ) / (P.L : ℚ)) * (sk : ℚ)) (1 / (d : ℚ)) := by
        refine modOne_trans (modOne_sub (hblock h (k + 1) sy hsy3 hsy5 hsye)
          (hblock h k sk hsk3 hsk5 hske)) ⟨0, ?_⟩
        push_cast; field_simp [hdQ_ne]; ring
      have hd_small : |(1 : ℚ) / (d : ℚ)| < 1 / 2 := by
        rw [abs_of_pos (by positivity), div_lt_div_iff₀ hdQ_pos (by norm_num)]
        have : (2 : ℚ) < (d : ℚ) := by exact_mod_cast (show 2 < d by omega)
        linarith
      have hstep := fract_sub_eq_of_Icc hmod_step (hB sy hgsy).1 (hB sy hgsy).2.1
        (hB sk hgsk).1 (hB sk hgsk).2.1 hd_small
      push_cast; rw [add_div]; linarith
  obtain ⟨s0, hgs0, hs03, hs05, hs0e⟩ := hex_hy 0 0 (by simp)
  obtain ⟨sm, hgsm, hsm3, hsm5, hsme⟩ := hex_hy 0 m (by simp)
  obtain ⟨s1, hgs1, hs13, hs15, hs1e⟩ := hex_hy 1 0 (by simp)
  obtain ⟨s1m, hgs1m, hs1m3, hs1m5, hs1me⟩ := hex_hy 1 (m - 1) (by simp)
  have hm_eq : (m : ℚ) / (d : ℚ) = 1 / 3 - 1 / (3 * (d : ℚ)) := by
    have h3mQ : (3 : ℚ) * (m : ℚ) + 1 = (d : ℚ) := by exact_mod_cast h3m
    field_simp [hdQ_ne]; linarith
  have hm1_eq : ((m - 1 : ℕ) : ℚ) / (d : ℚ) = 1 / 3 - 4 / (3 * (d : ℚ)) := by
    have h3mQ : (3 : ℚ) * ((m - 1 : ℕ) : ℚ) + 4 = (d : ℚ) := by
      exact_mod_cast (show 3 * (m - 1) + 4 = d by omega)
    field_simp [hdQ_ne]; linarith
  set P0 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
  set P1 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
  have htele0 := htele 0 m (by simp) s0 sm hgs0 hgsm hs03 hs05 (by simpa using hs0e) hsm3 hsm5 hsme
  have htele1 := htele 1 (m - 1) (by simp) s1 s1m hgs1 hgs1m hs13 hs15 (by simpa using hs1e)
    hs1m3 hs1m5 hs1me
  have hP0_lo : (1 / 3 : ℚ) ≤ P0 := (hB s0 hgs0).1
  have hP0_hi : P0 ≤ 1 / 3 + 1 / (3 * (d : ℚ)) := by
    have := (hB sm hgsm).2.1; linarith
  have hP1_lo : (1 / 3 : ℚ) ≤ P1 := (hB s1 hgs1).1
  have hP1_hi : P1 ≤ 1 / 3 + 4 / (3 * (d : ℚ)) := by
    have := (hB s1m hgs1m).2.1; linarith
  have hdiff_mod : ModOne (P1 - P0) (((3 * v - 1 : ℤ) : ℚ) / 5 + 1 / (5 * (d : ℚ))) := by
    have h3 := modOne_sub
      (modOne_trans (modOne_symm (modOne_fract _)) (hblock 1 0 s1 hs13 hs15 hs1e))
      (modOne_trans (modOne_symm (modOne_fract _)) (hblock 0 0 s0 hs03 hs05 hs0e))
    refine modOne_trans h3 ⟨0, ?_⟩
    simp only [Fin.val_one, Fin.val_zero]; push_cast; field_simp [hdQ_ne]; ring
  have hv_mod5 : (5 : ℤ) ∣ (3 * v - 1) := by
    set r5 : ℤ := (3 * v - 1) % 5
    have hr5_nn : 0 ≤ r5 := Int.emod_nonneg _ (by omega)
    have hr5_lt : r5 < 5 := Int.emod_lt_of_pos _ (by omega)
    have hdiv5 : (5 : ℤ) ∣ ((3 * v - 1) - r5) := by
      have := Int.mul_ediv_add_emod (3 * v - 1) 5
      exact ⟨(3 * v - 1) / 5, by dsimp [r5]; linarith⟩
    rcases modOne_trans hdiff_mod
      (modOne_add (modOne_div_of_dvd (m := 5) (by omega) hdiv5) (modOne_refl _)) with ⟨k5, hk5⟩
    have h1d_pos : (0 : ℚ) < 1 / (3 * (d : ℚ)) := by positivity
    have h4d_eq : (4 : ℚ) / (3 * (d : ℚ)) = 4 * (1 / (3 * (d : ℚ))) := by ring
    have hPdiff : |P1 - P0| ≤ 4 / (3 * (d : ℚ)) := by
      rw [abs_le]; constructor <;> linarith
    have h15d_pos : (0 : ℚ) < 1 / (5 * (d : ℚ)) := by positivity
    have hbound : |(r5 : ℚ) / 5 + (k5 : ℚ)| ≤ 4 / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) := by
      have htri : |(r5 : ℚ) / 5 + (k5 : ℚ)| = |(P1 - P0) - 1 / (5 * (d : ℚ))| := by
        congr 1; linarith
      rw [htri]
      calc |(P1 - P0) - 1 / (5 * (d : ℚ))|
          ≤ |P1 - P0| + |1 / (5 * (d : ℚ))| := abs_sub _ _
        _ ≤ 4 / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) := by rw [abs_of_pos h15d_pos]; linarith
    have hsmall : (4 : ℚ) / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) < 1 / 5 := by
      have hdQ : (601 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge
      rw [div_add_div _ _ (by positivity) (by positivity),
          div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hlt5 : |(r5 : ℚ) + 5 * (k5 : ℚ)| < 1 := by
      have h1 : |(r5 : ℚ) / 5 + (k5 : ℚ)| < 1 / 5 := lt_of_le_of_lt hbound hsmall
      have h2 : |(r5 : ℚ) + 5 * (k5 : ℚ)| = 5 * |(r5 : ℚ) / 5 + (k5 : ℚ)| := by
        rw [show (5 : ℚ) = |(5 : ℚ)| by norm_num, ← abs_mul]; congr 1; ring
      linarith
    have hzero5 : r5 + 5 * k5 = 0 := by
      have h1' : (-1 : ℤ) < r5 + 5 * k5 := by
        exact_mod_cast (show (-1 : ℚ) < ((r5 + 5 * k5 : ℤ) : ℚ) by
          push_cast; exact (abs_lt.mp hlt5).1)
      have h2' : r5 + 5 * k5 < (1 : ℤ) := by
        exact_mod_cast (show ((r5 + 5 * k5 : ℤ) : ℚ) < 1 by
          push_cast; exact (abs_lt.mp hlt5).2)
      omega
    exact Int.dvd_of_emod_eq_zero (by omega : r5 = 0)
  obtain ⟨qv, hqv⟩ : ∃ qv : ℤ, v = 5 * qv + 2 := by
    rcases hv_mod5 with ⟨qv, hqv⟩; exact ⟨(v - 2) / 5, by omega⟩
  have hP0_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
      ((2 * (u : ℚ)) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) := by
    refine modOne_trans (hblock 0 0 s0 hs03 hs05 hs0e) ⟨2 * qv, ?_⟩
    simp only [Fin.val_zero, hqv]; push_cast; field_simp [hdQ_ne]; ring
  obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, u = 3 * qu + 1 := by
    set r3 : ℤ := u % 3
    have hr3_nn : 0 ≤ r3 := Int.emod_nonneg u (by omega)
    have hr3_lt : r3 < 3 := Int.emod_lt_of_pos u (by omega)
    have hqu0 : u = 3 * (u / 3) + r3 := (Int.mul_ediv_add_emod u 3).symm
    have hP0_r3 : P0 = Int.fract ((2 * (r3 : ℚ)) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) := by
      refine fract_eq_of_modOne (modOne_trans hP0_mod ⟨2 * (u / 3), ?_⟩)
      have hquQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + (r3 : ℚ) := by
        have h := congrArg (Int.cast (R := ℚ)) hqu0
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
      rw [hquQ, Int.cast_mul, Int.cast_ofNat]; ring
    have h2_small : (2 : ℚ) / (15 * (d : ℚ)) < 1 / 3 := by
      have hdQ : (601 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2_pos : (0 : ℚ) < 2 / (15 * (d : ℚ)) := by positivity
    have hr3_eq : r3 = 1 := by
      have hcases : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0, Int.cast_zero] at hP0_r3
        have hfr : Int.fract (2 * (0 : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) =
            2 / 3 + 2 / (15 * (d : ℚ)) := by
          rw [show 2 * (0 : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ)) =
            2 / 3 + 2 / (15 * (d : ℚ)) by ring, Int.fract_eq_self]
          constructor <;> linarith
        rw [hfr] at hP0_r3; linarith [(hB s0 hgs0).2.1]
      · exact h1
      · rw [h2] at hP0_r3
        have hfr : Int.fract (2 * ((2 : ℤ) : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) =
            2 / (15 * (d : ℚ)) := by
          have : 2 * ((2 : ℤ) : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ)) =
              2 / (15 * (d : ℚ)) + ((2 : ℤ) : ℚ) := by push_cast; ring
          rw [this, Int.fract_add_intCast, Int.fract_eq_self]; constructor <;> linarith
        rw [hfr] at hP0_r3; linarith [hP0_lo]
    exact ⟨u / 3, by omega⟩
  have haQ : (P.aPos j0 : ℚ) = 5 * (d : ℚ) := by dsimp only [aPos, d]; push_cast; ring
  have haQ_ne : (P.aPos j0 : ℚ) ≠ 0 := by rw [haQ]; positivity
  have hP0_val : P0 = 1 / 3 + 2 / (3 * (P.aPos j0 : ℚ)) := by
    have h1 : P0 = Int.fract (1 / 3 + 2 / (3 * (P.aPos j0 : ℚ))) := by
      refine fract_eq_of_modOne (modOne_trans hP0_mod ⟨2 * qu + 1, ?_⟩)
      have hquQ : (u : ℚ) = 3 * (qu : ℚ) + 1 := by exact_mod_cast hqu
      rw [hquQ, haQ]; push_cast; field_simp [hdQ_ne]; ring
    rw [h1, Int.fract_eq_self]
    have ha_ge : (3005 : ℚ) ≤ (P.aPos j0 : ℚ) := by exact_mod_cast P.haPos_ge j0
    constructor
    · positivity
    · rw [show (1 / 3 : ℚ) + 2 / (3 * (P.aPos j0 : ℚ)) =
          ((P.aPos j0 : ℚ) + 2) / (3 * (P.aPos j0 : ℚ)) by field_simp [haQ_ne],
          div_lt_one (by positivity)]
      linarith
  have hPm_val : Int.fract (((p : ℚ) / (P.L : ℚ)) * (sm : ℚ)) =
      2 / 3 - 1 / (P.aPos j0 : ℚ) := by
    change Int.fract (((p : ℚ) / (P.L : ℚ)) * (sm : ℚ)) = P0 + (m : ℚ) / (d : ℚ) at htele0
    rw [htele0, hP0_val, hm_eq, haQ]; field_simp [hdQ_ne]; ring
  refine ⟨qu, qv, hqu, hqv, ?_, ?_⟩
  · have := (hB s0 hgs0).2.2.1; change (1 / 3 : ℚ) ≤ P0 + β at this; rw [neg_div]; linarith
  · have := (hB sm hgsm).2.2.2; linarith

/-- Case of one active coordinate with positive step `δ_j = 1 / d_j` (Lemma 5.1, Case 2). -/
lemma rigidity_one_active_pos {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ) (j0 : Fin (3 * P.t))
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hW : (p : ℚ) / (P.L : ℚ) =
      (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ))
    (hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i) :
    K * ((P.aUnit ⟨j0.1 + 1, by omega⟩ : ZMod P.n).val : ℤ) ≡
      -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  obtain ⟨qu, qv, hqu, hqv, hβ_lo, hβ_hi⟩ :=
    P.rigidity_one_active_uv_bounds p β u v c j0 hdecomp hB hactive hzero
  set d : ℕ := P.pref.d j0
  set a : ℕ := P.aPos j0
  have hd_pos : 0 < d := P.pref.hd_pos j0
  have hd_mod15 : d % 15 = 1 := P.pref.hd_mod15 j0
  have ha_eq : a = 5 * d := rfl
  have hdQ_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haQ_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have haQ_ne : (a : ℚ) ≠ 0 := ne_of_gt haQ_pos
  let c0 : ℤ := (1 - (d : ℤ)) / 15
  have hc0_mul : 15 * c0 = 1 - (d : ℤ) := by dsimp only [c0]; omega
  have hc_mod : (d : ℤ) ∣ (c j0 - c0) := by
    have h15 : (d : ℤ) ∣ 15 * (c j0 - c0) := by
      rcases hactive with ⟨q0, hq0⟩; exact ⟨q0 + 1, by linarith⟩
    have hcop15 : IsCoprime (d : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 j0) (P.pref.hd_coprime_5 j0)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  have hα_mod : ModOne ((p : ℚ) / (P.L : ℚ)) (1 / 3 + (P.pref.κ j0 : ℚ) / (3 * (a : ℚ))) := by
    have hw_zero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ w i := by
      intro i hi
      rcases hzero i hi with ⟨qi, hqi⟩
      rcases hcdvd i with ⟨q2, hq2⟩
      exact ⟨qi * (P.pref.κ i : ℤ) - q2, by rw [hqi] at hq2; linarith⟩
    have hsum_w : ModOne (∑ i : Fin (3 * P.t), (w i : ℚ) / (P.pref.d i : ℚ))
        ((w j0 : ℚ) / (d : ℚ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hrest0 : ModOne (∑ i ∈ Finset.univ.erase j0, (w i : ℚ) / (P.pref.d i : ℚ)) 0 := by
        rw [show (0 : ℚ) = ∑ _i ∈ Finset.univ.erase j0, (0 : ℚ) by simp]
        refine modOne_sum _ _ _ fun i hi => ?_
        rcases hw_zero i (Finset.mem_erase.mp hi).1 with ⟨qi, hqi⟩
        refine ⟨qi, ?_⟩
        have hdi_ne : (P.pref.d i : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos i; omega)
        have hqiQ : (w i : ℚ) = (P.pref.d i : ℚ) * (qi : ℚ) := by exact_mod_cast hqi
        rw [hqiQ]; field_simp [hdi_ne]; ring
      simpa only [add_zero] using modOne_add (modOne_refl _) hrest0
    have hw_j0 : (d : ℤ) ∣ (w j0 - c0 * (P.pref.κ j0 : ℤ)) := by
      rcases hcdvd j0 with ⟨q1, hq1⟩
      rcases hc_mod with ⟨q2, hq2⟩
      change c j0 * (P.pref.κ j0 : ℤ) - w j0 = (d : ℤ) * q1 at hq1
      exact ⟨q2 * (P.pref.κ j0 : ℤ) - q1, by linear_combination (P.pref.κ j0 : ℤ) * hq2 - hq1⟩
    have hw_mod : ModOne ((w j0 : ℚ) / (d : ℚ)) ((c0 : ℚ) * (P.pref.κ j0 : ℚ) / (d : ℚ)) := by
      simpa [mul_div_assoc] using modOne_div_of_dvd hd_pos hw_j0
    have hκ15 : (15 : ℤ) ∣ ((P.pref.κ j0 : ℤ) - 6) := by
      have := P.pref.hκ_mod15 j0
      exact ⟨((P.pref.κ j0 : ℤ) - 6) / 15, by omega⟩
    rcases hκ15 with ⟨qκ, hqκ⟩
    have hstep1 : ModOne ((p : ℚ) / (P.L : ℚ))
        ((u : ℚ) / 3 + (v : ℚ) / 5 + (c0 : ℚ) * (P.pref.κ j0 : ℚ) / (d : ℚ)) := by
      rw [hW]
      have h3 := modOne_add (modOne_add (modOne_intCast z0)
        (modOne_refl ((u : ℚ) / 3 + (v : ℚ) / 5))) (modOne_trans hsum_w hw_mod)
      simpa only [zero_add, add_assoc] using h3
    refine modOne_trans hstep1 ⟨qu + qv - qκ, ?_⟩
    have hquQ : (u : ℚ) = 3 * (qu : ℚ) + 1 := by exact_mod_cast hqu
    have hqvQ : (v : ℚ) = 5 * (qv : ℚ) + 2 := by exact_mod_cast hqv
    have hc0Q : (15 : ℚ) * (c0 : ℚ) = 1 - (d : ℚ) := by exact_mod_cast hc0_mul
    have hκQ : (P.pref.κ j0 : ℚ) - 6 = 15 * (qκ : ℚ) := by exact_mod_cast hqκ
    have haQ : (a : ℚ) = 5 * (d : ℚ) := by exact_mod_cast ha_eq
    rw [hquQ, hqvQ, haQ]; push_cast; field_simp [hdQ_ne]
    linear_combination (P.pref.κ j0 : ℚ) * hc0Q - (d : ℚ) * hκQ
  rcases hα_mod with ⟨Mint, hMint⟩
  have hα_eq : (p : ℚ) / (P.L : ℚ) = (Mint : ℚ) + 1 / 3 + (P.pref.κ j0 : ℚ) / (3 * (a : ℚ)) := by
    linarith
  have hdvd_3a : (3 * a) ∣ ((a + P.pref.κ j0) * P.n + 1) := by
    have ha_dvd : a ∣ ((a + P.pref.κ j0) * P.n + 1) := by
      rw [show (a + P.pref.κ j0) * P.n + 1 = a * P.n + (P.pref.κ j0 * P.n + 1) by ring]
      exact dvd_add (dvd_mul_right a P.n) (P.hcompat_aPos j0)
    have h3_dvd : 3 ∣ ((a + P.pref.κ j0) * P.n + 1) := by
      have h1 := P.haPos_mod3 j0
      have h2 := P.pref.hκ_mod3 j0
      have h3 := P.hn_mod3
      have hadd : (a + P.pref.κ j0) % 3 = 2 := by omega
      have hmul : ((a + P.pref.κ j0) * P.n) % 3 = 2 := by rw [Nat.mul_mod, hadd, h3]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hcop3a : Nat.Coprime 3 a := by
      have ha3 := P.haPos_mod3 j0
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
    exact hcop3a.mul_dvd_of_dvd_of_dvd h3_dvd ha_dvd
  rcases hdvd_3a with ⟨Qnat, hQnat⟩
  have hβ_sub : β - 1 / (3 * (a : ℚ)) = ((K - Mint * (P.n : ℤ) - (Qnat : ℤ) : ℤ) : ℚ) := by
    have hQ : ((a : ℚ) + (P.pref.κ j0 : ℚ)) * (P.n : ℚ) + 1 = 3 * (a : ℚ) * (Qnat : ℚ) := by
      exact_mod_cast hQnat
    rw [hα_eq] at hK; push_cast; field_simp [haQ_ne] at hK ⊢
    linear_combination -hK - hQ
  have hβ_abs : |β - 1 / (3 * (a : ℚ))| < 1 := by
    have haQ : (3005 : ℚ) ≤ (a : ℚ) := by exact_mod_cast P.haPos_ge j0
    rw [abs_lt]; constructor
    · have h1 : -(1 : ℚ) < -(1 : ℚ) / (a : ℚ) := by
        rw [neg_div, neg_lt_neg_iff, div_lt_one haQ_pos]; linarith
      have h2 : -(1 : ℚ) / (a : ℚ) = -(2 : ℚ) / (3 * (a : ℚ)) - 1 / (3 * (a : ℚ)) := by
        field_simp [haQ_ne]; ring
      linarith
    · have h1 : (2 : ℚ) / (3 * (a : ℚ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have h2 : (1 : ℚ) / (a : ℚ) - 1 / (3 * (a : ℚ)) = 2 / (3 * (a : ℚ)) := by
        field_simp [haQ_ne]; ring
      linarith
  have hβ_eq : β = 1 / (3 * (a : ℚ)) := eq_of_sub_eq_int_of_abs_lt_one hβ_sub hβ_abs
  have h3Ka : (3 : ℤ) * (a : ℤ) * K =
      (3 * (a : ℤ) * Mint + (a : ℤ) + (P.pref.κ j0 : ℤ)) * (P.n : ℤ) + 1 := by
    have hQ : (3 : ℚ) * (a : ℚ) * (K : ℚ) =
        (3 * (a : ℚ) * (Mint : ℚ) + (a : ℚ) + (P.pref.κ j0 : ℚ)) * (P.n : ℚ) + 1 := by
      rw [hK, hα_eq, hβ_eq]; field_simp [haQ_ne]
    exact_mod_cast hQ
  have ha_val : (P.aUnit ⟨j0.1 + 1, by omega⟩ : ZMod P.n).val = a := by
    rw [P.aUnit_coe]
    have haNat_eq : P.aNat ⟨j0.1 + 1, by omega⟩ = a := by
      dsimp only [aNat]; simp only [Nat.succ_ne_zero, ↓reduceDIte]; rfl
    rw [haNat_eq, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := P.haPos_le_Pprod j0
    have h2 : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
    have h3 : P.L ≤ P.L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos
    have hgt := P.hn_gt_L
    have h4 : P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 :=
      Nat.le_mul_of_pos_left _ (by have := P.hq_ge; positivity)
    omega
  rw [ha_val]
  set mn : ℕ := (P.n - 1) / 3
  have h3mn : 3 * mn + 1 = P.n := by have := P.hn_mod3; have := P.hn_pos; omega
  have h3_dvd : (P.n : ℤ) ∣ (3 * (K * (a : ℤ) + (mn : ℤ))) := by
    refine ⟨3 * (a : ℤ) * Mint + (a : ℤ) + (P.pref.κ j0 : ℤ) + 1, ?_⟩
    have h3mnZ : (3 : ℤ) * (mn : ℤ) + 1 = (P.n : ℤ) := by exact_mod_cast h3mn
    linarith
  have hcop_n3 : IsCoprime (P.n : ℤ) 3 := (coprime_of_mod_eq_one P.hn_mod3).isCoprime
  rcases hcop_n3.dvd_of_dvd_mul_left h3_dvd with ⟨qfin, hqfin⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-qfin, by linarith⟩

/-- Width bound on the `h = 0` product box: each centered step `z_j ∈ {-1, 0, 1}` and
at most one `z_j` is nonzero (Lemma 5.1, equation 32). -/
lemma rigidity_width_bounds {r : ℕ} (P : Params r) (p u v : ℤ) (c : Fin (3 * P.t) → ℤ)
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ≤ 2 / 3) :
    ∃ z : Fin (3 * P.t) → ℤ,
      (∀ j, (P.pref.d j : ℤ) ∣ (15 * c j - z j)) ∧
      (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
      (∀ i j, z i ≠ 0 → z j ≠ 0 → i = j) := by
  let z : Fin (3 * P.t) → ℤ := fun j =>
    let rj := (15 * c j) % (P.pref.d j : ℤ)
    if 2 * rj < (P.pref.d j : ℤ) then rj else rj - (P.pref.d j : ℤ)
  have hz_dvd : ∀ j, (P.pref.d j : ℤ) ∣ (15 * c j - z j) := by
    intro j
    have h1 : (P.pref.d j : ℤ) ∣ (15 * c j - (15 * c j) % (P.pref.d j : ℤ)) :=
      ⟨(15 * c j) / (P.pref.d j : ℤ), by
        have := Int.mul_ediv_add_emod (15 * c j) (P.pref.d j : ℤ); linarith⟩
    dsimp only [z]
    split_ifs
    · exact h1
    · rcases h1 with ⟨q1, hq1⟩; exact ⟨q1 + 1, by linarith⟩
  have hz_small : ∀ j, |(z j : ℚ) / (P.pref.d j : ℚ)| < 1 / 2 := by
    intro j
    have hd_pos : 0 < P.pref.d j := P.pref.hd_pos j
    have hd_odd : P.pref.d j % 2 = 1 := by
      have h1 := P.pref.hd_def j
      have h2 : 30 * (3 * P.t + 1) * (P.pref.κ j - 1) =
          2 * (15 * (3 * P.t + 1) * (P.pref.κ j - 1)) := by ring
      omega
    have hr_nn : 0 ≤ (15 * c j) % (P.pref.d j : ℤ) := Int.emod_nonneg _ (by omega)
    have hr_lt : (15 * c j) % (P.pref.d j : ℤ) < (P.pref.d j : ℤ) :=
      Int.emod_lt_of_pos _ (by omega)
    have h2z : 2 * |z j| < (P.pref.d j : ℤ) := by
      dsimp only [z]
      split_ifs with hlt
      · rw [abs_of_nonneg hr_nn]; exact hlt
      · rw [abs_of_neg (by omega)]; omega
    have h2zQ : 2 * |(z j : ℚ)| < (P.pref.d j : ℚ) := by
      have : |(z j : ℚ)| = ((|z j| : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact_mod_cast h2z
    have hdQ : (0 : ℚ) < (P.pref.d j : ℚ) := by exact_mod_cast hd_pos
    rw [abs_div, abs_of_pos hdQ, div_lt_div_iff₀ hdQ (by norm_num)]
    linarith
  obtain ⟨s0, _, hgs0, hs03, hs05, hs0e⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  have haff : ∀ (N : ℕ) (y : Fin (3 * P.t) → ℕ), (∑ j, y j = N) → (∀ j, y j ≤ P.mBlock j) →
      ∀ s : ℕ, P.IsGeneric s → s % 3 = 2 → s % 5 = 2 →
      (∀ j, P.e j s = 2 + 15 * y j) →
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) =
        Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) +
        ∑ j : Fin (3 * P.t), (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) := by
    intro N
    induction N with
    | zero =>
      intro y hsum _ s _ hs3 hs5 hse
      have hy0 : ∀ j, y j = 0 := fun j =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans (le_of_eq hsum))
      have hmod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) := by
        refine modOne_trans (hdecomp s) (modOne_trans ?_ (modOne_symm (hdecomp s0)))
        have h3 : s % 3 = s0 % 3 := by omega
        have h5 : s % 5 = s0 % 5 := by simp only [Fin.val_zero, mul_zero, add_zero] at hs05; omega
        have he : ∀ j, P.e j s = P.e j s0 := fun j => by rw [hse j, hs0e j, hy0 j]; simp
        simp only [h3, h5, he]; exact modOne_refl _
      rw [fract_eq_of_modOne hmod]; simp [hy0]
    | succ N ih =>
      intro y hsum hy_le s hgs hs3 hs5 hse
      have hex : ∃ j0 : Fin (3 * P.t), 0 < y j0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin (3 * P.t), y j = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      rcases hex with ⟨j0, hj0⟩
      let y' : Fin (3 * P.t) → ℕ := Function.update y j0 (y j0 - 1)
      have hy'_le : ∀ j, y' j ≤ P.mBlock j := by
        intro j; dsimp only [y']
        by_cases hjj : j = j0
        · subst hjj; rw [Function.update_self]; have := hy_le j; omega
        · rw [Function.update_of_ne hjj]; exact hy_le j
      have hy'_sum : ∑ j, y' j = N := by
        have h1 : ∑ j, y j = y j0 + ∑ j ∈ Finset.univ.erase j0, y j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        have h2 : ∑ j, y' j = y' j0 + ∑ j ∈ Finset.univ.erase j0, y' j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        have h3 : ∑ j ∈ Finset.univ.erase j0, y' j = ∑ j ∈ Finset.univ.erase j0, y j :=
          Finset.sum_congr rfl fun j hj => by
            dsimp only [y']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have h4 : y' j0 = y j0 - 1 := Function.update_self _ _ _
        omega
      obtain ⟨s', _, hgs', hs'3, hs'5, hs'e⟩ := P.exists_generic_block 0 y' (by simpa using hy'_le)
      have hih := ih y' hy'_sum hy'_le s' hgs' hs'3 (by simpa using hs'5) (by simpa using hs'e)
      have hstep_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ) -
          ((p : ℚ) / (P.L : ℚ)) * (s' : ℚ)) ((z j0 : ℚ) / (P.pref.d j0 : ℚ)) := by
        have hsub1 := modOne_sub (hdecomp s) (hdecomp s')
        have h3eq : s % 3 = s' % 3 := by omega
        have h5eq : s % 5 = s' % 5 := by simp at hs'5; omega
        have hdiff_sum : (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) -
            (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s' : ℚ) / (P.pref.d j : ℚ)) =
            (15 * (c j0 : ℚ)) / (P.pref.d j0 : ℚ) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hzero_rest : ∑ j ∈ Finset.univ.erase j0,
              ((c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ) -
               (c j : ℚ) * (P.e j s' : ℚ) / (P.pref.d j : ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne := (Finset.mem_erase.mp hj).1
            have heq : P.e j s = P.e j s' := by rw [hse j, hs'e j]; simp [y', hne]
            rw [heq, sub_self]
          rw [hzero_rest, add_zero, hse j0, hs'e j0]
          simp only [Fin.val_zero, mul_zero, add_zero, y', Function.update_self]
          have hsub_y : (y j0 : ℚ) - ((y j0 - 1 : ℕ) : ℚ) = 1 := by
            rw [Nat.cast_sub hj0]; push_cast; ring
          push_cast
          have hlin : (c j0 : ℚ) * (2 + 15 * (y j0 : ℚ)) / (P.pref.d j0 : ℚ) -
              (c j0 : ℚ) * (2 + 15 * ((y j0 - 1 : ℕ) : ℚ)) / (P.pref.d j0 : ℚ) =
              15 * (c j0 : ℚ) * ((y j0 : ℚ) - ((y j0 - 1 : ℕ) : ℚ)) / (P.pref.d j0 : ℚ) := by ring
          rw [hlin, hsub_y, mul_one]
        have hstep_c : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ) -
            ((p : ℚ) / (P.L : ℚ)) * (s' : ℚ)) ((15 * (c j0 : ℚ)) / (P.pref.d j0 : ℚ)) := by
          refine modOne_trans hsub1 ⟨0, ?_⟩
          rw [h3eq, h5eq]
          have hcancel : ((u : ℚ) * ↑(s' % 3) / 3 + (v : ℚ) * ↑(s' % 5) / 5 +
              ∑ j, (c j : ℚ) * ↑(P.e j s) / ↑(P.pref.d j)) -
              ((u : ℚ) * ↑(s' % 3) / 3 + (v : ℚ) * ↑(s' % 5) / 5 +
              ∑ j, (c j : ℚ) * ↑(P.e j s') / ↑(P.pref.d j)) =
              (∑ j, (c j : ℚ) * ↑(P.e j s) / ↑(P.pref.d j)) -
              (∑ j, (c j : ℚ) * ↑(P.e j s') / ↑(P.pref.d j)) := by ring
          rw [hcancel, hdiff_sum]; simp
        exact modOne_trans hstep_c
          (by simpa using modOne_div_of_dvd (P.pref.hd_pos j0) (hz_dvd j0))
      have hstep := fract_sub_eq_of_Icc hstep_mod (hB s hgs).1 (hB s hgs).2
        (hB s' hgs').1 (hB s' hgs').2 (hz_small j0)
      have hsum_step : (∑ j : Fin (3 * P.t), (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) =
          (∑ j : Fin (3 * P.t), (y' j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) +
          (z j0 : ℚ) / (P.pref.d j0 : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0, (y' j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) =
            ∑ j ∈ Finset.univ.erase j0, (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) :=
          Finset.sum_congr rfl fun j hj => by
            dsimp only [y']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hrest]
        have hy'j : (y' j0 : ℚ) = (y j0 : ℚ) - 1 := by
          simp only [y', Function.update_self, Nat.cast_sub hj0, Nat.cast_one]
        rw [hy'j]; ring
      linarith
  let ymax : Fin (3 * P.t) → ℕ := fun j => if 0 ≤ z j then P.mBlock j else 0
  let ymin : Fin (3 * P.t) → ℕ := fun j => if 0 ≤ z j then 0 else P.mBlock j
  have hymax_le : ∀ j, ymax j ≤ P.mBlock j := fun j => by dsimp [ymax]; split_ifs <;> omega
  have hymin_le : ∀ j, ymin j ≤ P.mBlock j := fun j => by dsimp [ymin]; split_ifs <;> omega
  obtain ⟨smax, _, hgsmax, hsmax3, hsmax5, hsmaxe⟩ :=
    P.exists_generic_block 0 ymax (by simpa using hymax_le)
  obtain ⟨smin, _, hgsmin, hsmin3, hsmin5, hsmine⟩ :=
    P.exists_generic_block 0 ymin (by simpa using hymin_le)
  have haff_max := haff (∑ j, ymax j) ymax rfl hymax_le smax hgsmax hsmax3
    (by simpa using hsmax5) (by simpa using hsmaxe)
  have haff_min := haff (∑ j, ymin j) ymin rfl hymin_le smin hgsmin hsmin3
    (by simpa using hsmin5) (by simpa using hsmine)
  have hwidth :
      (∑ j : Fin (3 * P.t), (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ)) ≤ 1 / 3 := by
    have hdiff : (∑ j : Fin (3 * P.t), (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ)) =
        (∑ j : Fin (3 * P.t), (ymax j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) -
        (∑ j : Fin (3 * P.t), (ymin j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ymax, ymin]
      split_ifs with h0
      · rw [abs_of_nonneg (by exact_mod_cast h0)]; simp
      · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge h0))]; simp; ring
    rw [hdiff]; linarith [(hB smax hgsmax).2, (hB smin hgsmin).1]
  have hterm_nn : ∀ j : Fin (3 * P.t),
      0 ≤ (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) := fun j => by positivity
  have hz_tri : ∀ j : Fin (3 * P.t), z j = -1 ∨ z j = 0 ∨ z j = 1 := by
    intro j
    by_contra hnot
    have hge2Z : (2 : ℤ) ≤ |z j| := by
      rcases le_or_gt 0 (z j) with hnn | hneg
      · rw [abs_of_nonneg hnn]; omega
      · rw [abs_of_neg hneg]; omega
    have hge2 : (2 : ℚ) ≤ |(z j : ℚ)| := by
      have : (2 : ℚ) ≤ ((|z j| : ℤ) : ℚ) := by exact_mod_cast hge2Z
      simpa using this
    have hsingle : (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) ≤ 1 / 3 :=
      (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ j)).trans hwidth
    have h3m : (3 : ℚ) * (P.mBlock j : ℚ) + 1 = (P.pref.d j : ℚ) := by
      exact_mod_cast P.h3_mBlock j
    have hdQ : (601 : ℚ) ≤ (P.pref.d j : ℚ) := by exact_mod_cast P.pref.hd_ge P.hq_ge j
    have h2 : (P.mBlock j : ℚ) * 2 / (P.pref.d j : ℚ) ≤
        (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) := by gcongr
    have h3 : (P.mBlock j : ℚ) * 2 ≤ (P.pref.d j : ℚ) / 3 := by
      have : (P.mBlock j : ℚ) * 2 / (P.pref.d j : ℚ) ≤ 1 / 3 := le_trans h2 hsingle
      rw [div_le_div_iff₀ (by linarith) (by norm_num)] at this; linarith
    linarith
  refine ⟨z, hz_dvd, hz_tri, ?_⟩
  intro i j hi hj
  by_contra hij
  have habs_one : ∀ k : Fin (3 * P.t), z k ≠ 0 → |(z k : ℚ)| = 1 := by
    intro k hk
    rcases hz_tri k with h1 | h0 | h2
    · rw [h1]; norm_num
    · exact absurd h0 hk
    · rw [h2]; norm_num
  have hpair : (P.mBlock i : ℚ) / (P.pref.d i : ℚ) + (P.mBlock j : ℚ) / (P.pref.d j : ℚ) ≤
      1 / 3 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin (3 * P.t)))) (fun k _ _ => hterm_nn k)
    rw [Finset.sum_pair hij, habs_one i hi, habs_one j hj, mul_one, mul_one] at hle
    exact le_trans hle hwidth
  have hm_gt : ∀ k : Fin (3 * P.t), (1 / 4 : ℚ) < (P.mBlock k : ℚ) / (P.pref.d k : ℚ) := by
    intro k
    have h3m : (3 : ℚ) * (P.mBlock k : ℚ) + 1 = (P.pref.d k : ℚ) := by
      exact_mod_cast P.h3_mBlock k
    have hdQ : (601 : ℚ) ≤ (P.pref.d k : ℚ) := by exact_mod_cast P.pref.hd_ge P.hq_ge k
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith [hm_gt i, hm_gt j]

/-- Case 1 of Lemma 5.1: no active coordinate forces `K ≡ ± (n - 1) / 3 [ZMOD n]`. -/
lemma rigidity_no_active {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ)
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hW : (p : ℚ) / (P.L : ℚ) =
      (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ))
    (hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hc_all : ∀ j, (P.pref.d j : ℤ) ∣ c j) :
    K * ((P.aUnit ⟨0, by omega⟩ : ZMod P.n).val : ℤ) ≡ (((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] ∨
    K * ((P.aUnit ⟨0, by omega⟩ : ZMod P.n).val : ℤ) ≡ -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  have hw_all : ∀ j, (P.pref.d j : ℤ) ∣ w j := fun j => by
    rcases hc_all j with ⟨qj, hqj⟩
    rcases hcdvd j with ⟨q2, hq2⟩
    exact ⟨qj * (P.pref.κ j : ℤ) - q2, by rw [hqj] at hq2; linarith⟩
  have hα_uv : ModOne ((p : ℚ) / (P.L : ℚ)) ((u : ℚ) / 3 + (v : ℚ) / 5) := by
    rw [hW]
    have hsum0 : ModOne (∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ)) 0 := by
      rw [show (0 : ℚ) = ∑ _j : Fin (3 * P.t), (0 : ℚ) by simp]
      refine modOne_sum _ _ _ fun j _ => ?_
      rcases hw_all j with ⟨qj, hqj⟩
      refine ⟨qj, ?_⟩
      have hdj_ne : (P.pref.d j : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos j; omega)
      have hqjQ : (w j : ℚ) = (P.pref.d j : ℚ) * (qj : ℚ) := by exact_mod_cast hqj
      rw [hqjQ]; field_simp [hdj_ne]; ring
    simpa only [zero_add, add_zero, add_assoc] using
      modOne_add (modOne_add (modOne_intCast z0) (modOne_refl ((u : ℚ) / 3 + (v : ℚ) / 5))) hsum0
  have hsum_c0 : ∀ s : ℕ,
      ModOne (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) 0 := by
    intro s
    rw [show (0 : ℚ) = ∑ _j : Fin (3 * P.t), (0 : ℚ) by simp]
    refine modOne_sum _ _ _ fun j _ => ?_
    rcases hc_all j with ⟨qj, hqj⟩
    refine ⟨qj * (P.e j s : ℤ), ?_⟩
    have hdj_ne : (P.pref.d j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos j; omega)
    have hqjQ : (c j : ℚ) = (P.pref.d j : ℚ) * (qj : ℚ) := by exact_mod_cast hqj
    rw [hqjQ]; field_simp [hdj_ne]; push_cast; ring
  obtain ⟨s0, _, hgs0, hs03, hs05, _⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  have hv5 : (5 : ℤ) ∣ v := by
    by_contra hndvd
    have hvr_ne : v % 5 ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    set q5v : ℤ := v / 5
    have hv_div : v = 5 * q5v + v % 5 := (Int.mul_ediv_add_emod v 5).symm
    have hex_h : ∃ h1 : Fin 5, (5 : ℤ) ∣ (v * ((2 + 3 * h1.1 : ℕ) : ℤ) - (v * 2 + 2)) := by
      have hmod : v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by
        have := Int.emod_nonneg v (by omega : (5 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos v (by omega : (0 : ℤ) < 5)
        omega
      rcases hmod with h1 | h2 | h3 | h4
      · refine ⟨⟨4, by omega⟩, ⟨12 * q5v + 2, ?_⟩⟩; rw [hv_div, h1]; push_cast; ring
      · refine ⟨⟨2, by omega⟩, ⟨6 * q5v + 2, ?_⟩⟩; rw [hv_div, h2]; push_cast; ring
      · refine ⟨⟨3, by omega⟩, ⟨9 * q5v + 5, ?_⟩⟩; rw [hv_div, h3]; push_cast; ring
      · refine ⟨⟨1, by omega⟩, ⟨3 * q5v + 2, ?_⟩⟩; rw [hv_div, h4]; push_cast; ring
    rcases hex_h with ⟨h1, hh1⟩
    obtain ⟨s1, _, hgs1, hs13, hs15, _⟩ :=
      P.exists_generic_block h1 (fun _ => 0) (fun _ => by simp)
    have hf0_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
        ((u : ℚ) * 2 / 3 + (v : ℚ) * 2 / 5) := by
      refine modOne_trans (hdecomp s0) ?_
      have h5 : (s0 % 5 : ℕ) = 2 := by simpa using hs05
      rw [hs03, h5]; push_cast
      simpa only [add_zero] using modOne_add (modOne_refl _) (hsum_c0 s0)
    have hf1_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
        ((u : ℚ) * 2 / 3 + (v : ℚ) * 2 / 5 + 2 / 5) := by
      have h5_1 : ModOne ((v : ℚ) * ((s1 % 5 : ℕ) : ℚ) / 5)
          ((v : ℚ) * ((2 + 3 * h1.1 : ℕ) : ℚ) / 5) := by
        rw [hs15]
        exact modOne_symm (by simpa using modOne_mul_mod_div v (2 + 3 * h1.1) 5 (by omega))
      have h5_2 : ModOne ((v : ℚ) * ((2 + 3 * h1.1 : ℕ) : ℚ) / 5)
          ((v : ℚ) * 2 / 5 + 2 / 5) := by
        refine modOne_trans
          (by simpa [mul_div_assoc] using modOne_div_of_dvd (m := 5) (by omega) hh1)
          ⟨0, ?_⟩
        push_cast; ring
      have hstep := modOne_trans (hdecomp s1) (by
        rw [hs13]; push_cast
        simpa only [add_zero] using
          modOne_add (modOne_add (modOne_refl _) (modOne_trans h5_1 h5_2)) (hsum_c0 s1))
      refine modOne_trans hstep ⟨0, ?_⟩; ring
    set f0 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
    set f1 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
    have hf1_eq : f1 = Int.fract (f0 + 2 / 5) := by
      refine fract_eq_of_modOne (modOne_trans hf1_mod ?_)
      exact modOne_add (modOne_trans (modOne_symm hf0_mod) (modOne_fract _)) (modOne_refl (2 / 5))
    have hf0_1 := (hB s0 hgs0).1
    have hf0_2 := (hB s0 hgs0).2.1
    have hf1_1 := (hB s1 hgs1).1
    have hf1_2 := (hB s1 hgs1).2.1
    by_cases hlt1 : f0 + 2 / 5 < 1
    · have : Int.fract (f0 + 2 / 5) = f0 + 2 / 5 := by
        rw [Int.fract_eq_self]; constructor <;> linarith
      linarith
    · have : Int.fract (f0 + 2 / 5) = f0 + 2 / 5 - 1 := by
        have heq : f0 + 2 / 5 = (f0 + 2 / 5 - 1) + ((1 : ℤ) : ℚ) := by push_cast; ring
        conv_lhs => rw [heq]
        rw [Int.fract_add_intCast, Int.fract_eq_self]; constructor <;> linarith
      linarith
  rcases hv5 with ⟨qv, hqv⟩
  have hα_u : ModOne ((p : ℚ) / (P.L : ℚ)) ((u : ℚ) / 3) :=
    modOne_trans hα_uv ⟨qv, by
      have hqvQ : (v : ℚ) = 5 * (qv : ℚ) := by exact_mod_cast hqv
      rw [hqvQ]; ring⟩
  rcases hα_u with ⟨Mint, hMint⟩
  have hα_eq : (p : ℚ) / (P.L : ℚ) = (Mint : ℚ) + (u : ℚ) / 3 := by linarith
  have hf0_u : Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) = Int.fract (2 * (u : ℚ) / 3) := by
    refine fract_eq_of_modOne ?_
    rw [hα_eq, add_mul]
    have h1 : ModOne ((Mint : ℚ) * (s0 : ℚ)) 0 := ⟨Mint * (s0 : ℤ), by push_cast; ring⟩
    have h2 : ModOne ((u : ℚ) / 3 * (s0 : ℚ)) (2 * (u : ℚ) / 3) := by
      have hm := modOne_mul_mod_div u s0 3 (by omega)
      rw [hs03] at hm
      refine modOne_trans ⟨0, by ring⟩ (modOne_trans hm ⟨0, by push_cast; ring⟩)
    simpa only [zero_add] using modOne_add h1 h2
  set r3 : ℤ := u % 3
  have hu_eq : u = 3 * (u / 3) + r3 := (Int.mul_ediv_add_emod u 3).symm
  have hr3_cases : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by
    have := Int.emod_nonneg u (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < 3)
    omega
  have ha0_val : (P.aUnit ⟨0, by omega⟩ : ZMod P.n).val = 1 := by
    rw [P.aUnit_coe]
    have : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := P.hq_lt_n; have := P.hq_ge; omega)]
  set mn : ℕ := (P.n - 1) / 3
  have h3mn : 3 * mn + 1 = P.n := by have := P.hn_mod3; have := P.hn_pos; omega
  have h3mnQ : (3 : ℚ) * (mn : ℚ) + 1 = (P.n : ℚ) := by exact_mod_cast h3mn
  rw [ha0_val, Nat.cast_one, mul_one]
  rcases hr3_cases with h0 | h1 | h2
  · have hf0_0 : Int.fract (2 * (u : ℚ) / 3) = 0 := by
      have : 2 * (u : ℚ) / 3 = ((2 * (u / 3) : ℤ) : ℚ) := by
        have hu0 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) by omega)
          simpa only [Int.cast_mul, Int.cast_ofNat] using h
        rw [hu0]; push_cast; ring
      rw [this, Int.fract_intCast]
    linarith [(hB s0 hgs0).1, hf0_u, hf0_0]
  · have hf0_23 : Int.fract (2 * (u : ℚ) / 3) = 2 / 3 := by
      have : 2 * (u : ℚ) / 3 = (2 / 3 : ℚ) + ((2 * (u / 3) : ℤ) : ℚ) := by
        have hu1 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 1 := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 1 by omega)
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
        rw [hu1]; push_cast; ring
      rw [this, Int.fract_add_intCast, Int.fract_eq_self]; norm_num
    have hβ_le0 : β ≤ 0 := by linarith [(hB s0 hgs0).2.2.2, hf0_u, hf0_23]
    have hβ_ge : -(1 / 3 : ℚ) ≤ β := by linarith [(hB s0 hgs0).2.2.1, hf0_u, hf0_23]
    have hK_eq : (K : ℚ) = (((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) : ℤ) : ℚ) + (1 / 3 + β) := by
      have huQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 1 := by
        have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 1 by omega)
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
      rw [hK, hα_eq, huQ]; push_cast
      linear_combination -(1 / 3 : ℚ) * h3mnQ
    have hβ_val : β = -(1 / 3 : ℚ) := by
      have hsub : (1 / 3 + β) - 0 =
          ((K - ((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ)) : ℤ) : ℚ) := by
        push_cast at hK_eq ⊢; linarith [hK_eq]
      have habs : |(1 / 3 + β) - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith
      linarith [eq_of_sub_eq_int_of_abs_lt_one hsub habs]
    left
    rw [hβ_val] at hK_eq
    have hKZ : K = (Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) := by
      exact_mod_cast (show (K : ℚ) = (((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) : ℤ) : ℚ) by
        linarith [hK_eq])
    rw [Int.modEq_iff_dvd]; exact ⟨-(Mint + u / 3), by linarith⟩
  · have hf0_13 : Int.fract (2 * (u : ℚ) / 3) = 1 / 3 := by
      have : 2 * (u : ℚ) / 3 = (1 / 3 : ℚ) + ((2 * (u / 3) + 1 : ℤ) : ℚ) := by
        have hu2 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 2 := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 2 by omega)
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
        rw [hu2]; push_cast; ring
      rw [this, Int.fract_add_intCast, Int.fract_eq_self]; norm_num
    have hβ_ge0 : 0 ≤ β := by linarith [(hB s0 hgs0).2.2.1, hf0_u, hf0_13]
    have hβ_le : β ≤ 1 / 3 := by linarith [(hB s0 hgs0).2.2.2, hf0_u, hf0_13]
    have hK_eq :
        (K : ℚ) = (((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) : ℤ) : ℚ) + (β - 1 / 3) := by
      have huQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 2 := by
        have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 2 by omega)
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
      rw [hK, hα_eq, huQ]; push_cast
      linear_combination (1 / 3 : ℚ) * h3mnQ
    have hβ_val : β = 1 / 3 := by
      have hsub : (β - 1 / 3) - 0 =
          ((K - ((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ)) : ℤ) : ℚ) := by
        push_cast at hK_eq ⊢; linarith [hK_eq]
      have habs : |(β - 1 / 3) - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith
      linarith [eq_of_sub_eq_int_of_abs_lt_one hsub habs]
    right
    rw [hβ_val] at hK_eq
    have hKZ : K = (Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) := by
      exact_mod_cast (show (K : ℚ) = (((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) : ℤ) : ℚ) by
        linarith [hK_eq])
    rw [Int.modEq_iff_dvd]; exact ⟨-(Mint + u / 3 + 1), by linarith⟩

/-- Lemma 5.1: Exact rigidity of the periodic part. -/
lemma exact_character_rigidity {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3) :
    ∃ i : Fin (3 * P.t + 1),
      K * ((P.aUnit i : ZMod P.n).val : ℤ) ≡ (((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] ∨
      K * ((P.aUnit i : ZMod P.n).val : ℤ) ≡ -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  obtain ⟨u, v, w, c, z0, hW, hcdvd, hdecomp⟩ := P.partial_fraction_L p
  obtain ⟨z, hz_dvd, hz_tri, hz_unique⟩ :=
    P.rigidity_width_bounds p u v c hdecomp (fun s hgs => ⟨(hB s hgs).1, (hB s hgs).2.1⟩)
  have hdvd_c_of_z0 : ∀ i : Fin (3 * P.t), z i = 0 → (P.pref.d i : ℤ) ∣ c i := by
    intro i hzi
    have h15 : (P.pref.d i : ℤ) ∣ 15 * c i := by have := hz_dvd i; rwa [hzi, sub_zero] at this
    have hcop15 : IsCoprime (P.pref.d i : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 i) (P.pref.hd_coprime_5 i)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  by_cases hall0 : ∀ j : Fin (3 * P.t), z j = 0
  · exact ⟨⟨0, by omega⟩, P.rigidity_no_active K p β u v w c z0 hK hW hcdvd hdecomp hB
      (fun j => hdvd_c_of_z0 j (hall0 j))⟩
  · push Not at hall0
    rcases hall0 with ⟨j0, hj0_ne⟩
    have hzero_other : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i := by
      intro i hi
      by_cases hzi : z i = 0
      · exact hdvd_c_of_z0 i hzi
      · exact absurd (hz_unique i j0 hzi hj0_ne) hi
    refine ⟨⟨j0.1 + 1, by omega⟩, ?_⟩
    rcases hz_tri j0 with hzm1 | hz0 | hz1
    · left
      have hK_neg : ((-K : ℤ) : ℚ) = (((-p : ℤ) : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + (-β) := by
        push_cast; rw [neg_div, neg_mul]; linarith
      have hW_neg : ((-p : ℤ) : ℚ) / (P.L : ℚ) =
          ((-z0 : ℤ) : ℚ) + ((-u : ℤ) : ℚ) / 3 + ((-v : ℤ) : ℚ) / 5 +
          ∑ j, ((-w j : ℤ) : ℚ) / (P.pref.d j : ℚ) := by
        push_cast; simp only [neg_div, Finset.sum_neg_distrib]; linarith
      have hcdvd_neg : ∀ j, (P.pref.d j : ℤ) ∣ ((-c j) * (P.pref.κ j : ℤ) - (-w j)) := fun j => by
        rcases hcdvd j with ⟨qj, hqj⟩; exact ⟨-qj, by linarith⟩
      have hdecomp_neg : ∀ s : ℕ, ModOne ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (((-u : ℤ) : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + ((-v : ℤ) : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
            ∑ j, ((-c j : ℤ) : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) := by
        intro s; rcases hdecomp s with ⟨ks, hks⟩
        refine ⟨-ks, ?_⟩; push_cast; simp only [neg_div, neg_mul, Finset.sum_neg_distrib]; linarith
      have hB_neg : ∀ s : ℕ, P.IsGeneric s →
          let f := Int.fract ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + (-β) ∧ f + (-β) ≤ 2 / 3 := by
        intro s hgs
        have hBs := hB s hgs
        have hpos : Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ≠ 0 := by linarith [hBs.1]
        have hneg_eq : Int.fract ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ)) =
            1 - Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) := by
          rw [show (((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ) = -(((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) by
            push_cast; ring, Int.fract_neg hpos]
        dsimp only; rw [hneg_eq]
        exact ⟨by linarith [hBs.2.1], by linarith [hBs.1],
               by linarith [hBs.2.2.2], by linarith [hBs.2.2.1]⟩
      have hact_neg : (P.pref.d j0 : ℤ) ∣ (15 * (-c j0) - 1) := by
        rcases hz_dvd j0 with ⟨qj, hqj⟩; rw [hzm1] at hqj; exact ⟨-qj, by linarith⟩
      have hres := P.rigidity_one_active_pos (-K) (-p) (-β) (-u) (-v) (fun j => -w j)
        (fun j => -c j) (-z0) j0 hK_neg hW_neg hcdvd_neg hdecomp_neg hB_neg hact_neg
        (fun i hi => dvd_neg.mpr (hzero_other i hi))
      rw [Int.modEq_iff_dvd] at hres ⊢
      rcases hres with ⟨qfin, hqfin⟩; exact ⟨-qfin, by linarith⟩
    · exact absurd hz0 hj0_ne
    · right
      have hact : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1) := by have := hz_dvd j0; rwa [hz1] at this
      exact P.rigidity_one_active_pos K p β u v w c z0 j0 hK hW hcdvd hdecomp hB hact hzero_other

/-! ## Section 5: Finite Rounding & Condition (iv) (Paper Section 6, Proposition 6.1) -/

/-- Step 1–3 of Proposition 6.1: uniform band on `S` and periodic/slope split `K = (p/L)n + β`
with `|β| < 1 / 2`. -/
lemma cond_iv_band_and_beta {r : ℕ} (P : Params r) (K : ℤ)
    (hsum : (∑ s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n),
      WS42Common.deficit P.n K s) ≤ r) :
    ∃ (p : ℤ) (β : ℚ),
      (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β ∧
      |β| < 1 / 2 ∧
      (∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
        1 / 3 - (r : ℚ) / (3 * (P.n : ℚ)) ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
        Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + (r : ℚ) / (3 * (P.n : ℚ))) := by
  have hdef_le : ∀ s ∈ P.S, WS42Common.deficit P.n K s ≤ r := by
    intro s hs
    have hs0 : s ≠ 0 := fun h0 => P.S_no_zero (h0 ▸ hs)
    have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs0 ((ZMod.val_eq_zero s).mp h0)
    have hs_lt : s.val < P.n := ZMod.val_lt s
    have hnoinv : 2 * s.val ≠ P.n := by
      intro h2
      apply P.S_no_inv s hs
      have hcast : ((2 * s.val : ℕ) : ZMod P.n) = (P.n : ZMod P.n) := by rw [h2]
      push_cast at hcast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, two_mul] at hcast
      exact hcast
    by_cases hlt : 2 * s.val < P.n
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hs, hs_pos, hlt⟩)).trans hsum
    · have hneg_mem : -s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n) := by
        rw [Finset.mem_filter]
        have hneg_val : (-s).val = P.n - s.val := by rw [ZMod.neg_val, ite_eq_right hs0]
        exact ⟨P.S_symm s hs, by omega, by omega⟩
      rw [← deficit_neg_s P.hn_pos K s]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hneg_mem).trans hsum
  set ε : ℚ := (r : ℚ) / (3 * (P.n : ℚ))
  have hnQ_pos : (0 : ℚ) < (P.n : ℚ) := by exact_mod_cast P.hn_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast P.hL_pos
  have hS_band : ∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
      1 / 3 - ε ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
      Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + ε := by
    intro s _ hsn hsS
    have hdef := hdef_le (s : ZMod P.n) hsS
    have hval : ((s : ZMod P.n).val) = s := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
    dsimp only [WS42Common.deficit] at hdef; rw [hval] at hdef
    set x : ℕ := ((K * (s : ℤ)) % (P.n : ℤ)).toNat
    have hx_lt : x < P.n := by
      have := Int.emod_lt_of_pos (K * (s : ℤ)) (by omega : (0 : ℤ) < P.n)
      have := Int.emod_nonneg (K * (s : ℤ)) (by omega : (P.n : ℤ) ≠ 0)
      omega
    have hfr : Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) = (x : ℚ) / (P.n : ℚ) := by
      rw [show (K : ℚ) * (s : ℚ) / (P.n : ℚ) = ((K * (s : ℤ) : ℤ) : ℚ) / (P.n : ℚ) by
        push_cast; rfl, fract_div_nat_eq (K * (s : ℤ)) P.hn_pos]
    rw [hfr]
    have h3min : P.n ≤ 3 * min x (P.n - x) + r := by omega
    have h3xQ : (P.n : ℚ) ≤ 3 * (x : ℚ) + (r : ℚ) := by
      have : min x (P.n - x) ≤ x := min_le_left _ _
      exact_mod_cast (show P.n ≤ 3 * x + r by omega)
    have h3nxQ : 3 * (x : ℚ) ≤ 2 * (P.n : ℚ) + (r : ℚ) := by
      have : min x (P.n - x) ≤ P.n - x := min_le_right _ _
      exact_mod_cast (show 3 * x ≤ 2 * P.n + r by omega)
    dsimp only [ε]; constructor
    · rw [show (1 / 3 : ℚ) - (r : ℚ) / (3 * (P.n : ℚ)) = ((P.n : ℚ) - (r : ℚ)) / (3 * (P.n : ℚ)) by
        field_simp [ne_of_gt hnQ_pos]]
      rw [div_le_div_iff₀ (by positivity) hnQ_pos]; nlinarith
    · rw [show (2 / 3 : ℚ) + (r : ℚ) / (3 * (P.n : ℚ)) =
        (2 * (P.n : ℚ) + (r : ℚ)) / (3 * (P.n : ℚ)) by field_simp [ne_of_gt hnQ_pos]]
      rw [div_le_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hgt := P.hn_gt_L
  have hq_ge := P.hq_ge
  have hL_ge := P.hL_ge
  have h4r_6L_lt_n : 4 * r + 6 * P.L < P.n := by
    have h1 : P.L ≤ P.L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos
    have ha : 4 * P.L ≤ (3 * P.t + 1) * P.L ^ 2 := Nat.mul_le_mul hq_ge h1
    have h2 : 1000 * (r + 1) * (4 * P.L) ≤ 1000 * (r + 1) * ((3 * P.t + 1) * P.L ^ 2) :=
      Nat.mul_le_mul_left _ ha
    have h2' : 4000 * (r + 1) * P.L ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by linarith
    nlinarith
  have h2L_lt_n : 2 * P.L < P.n := by omega
  obtain ⟨ρa, hρaL, hρag, _, hρa5, _⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  obtain ⟨ρb, hρbL, hρbg, _, hρb5, _⟩ := P.exists_generic_block 1 (fun _ => 0) (fun _ => by simp)
  have hex_ρ0 : ∃ ρ0 : ℕ, 0 < ρ0 ∧ ρ0 < P.L ∧ P.IsGeneric ρ0 ∧ ρ0 % 5 ≠ (P.n / 2) % 5 := by
    by_cases h5 : ρa % 5 ≠ (P.n / 2) % 5
    · exact ⟨ρa, by have := hρag.1; omega, hρaL, hρag, h5⟩
    · refine ⟨ρb, by have := hρbg.1; omega, hρbL, hρbg, ?_⟩
      simp only [Fin.val_zero, mul_zero, add_zero, Fin.val_one] at hρa5 hρb5; omega
  rcases hex_ρ0 with ⟨ρ0, hρ0_pos, hρ0_lt, hρ0_gen, hρ0_no5⟩
  have hρ0_inS : ∀ k : ℕ, ρ0 + k * P.L < P.n → ((ρ0 + k * P.L : ℕ) : ZMod P.n) ∈ P.S := by
    intro k hklt
    have hgen : P.IsGeneric (ρ0 + k * P.L) :=
      (P.isGeneric_of_modEq (by
        rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod])).mpr hρ0_gen
    refine P.mem_S_of_isGeneric (by omega) hklt hgen ?_
    intro hinv
    have h2 : 2 * (ρ0 + k * P.L) = P.n := by
      have hcast : ((2 * (ρ0 + k * P.L) : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
      rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
      have hc1 : c = 1 := by nlinarith
      subst hc1; omega
    have h5L : 5 ∣ P.L := ⟨3 * ∏ j : Fin (3 * P.t), P.pref.d j, by dsimp [L, Pprod]; ring⟩
    rcases h5L with ⟨q5, hq5⟩
    have hmod5 : (ρ0 + k * P.L) % 5 = ρ0 % 5 := by
      rw [hq5, show k * (5 * q5) = 5 * (k * q5) by ring, Nat.add_mul_mod_self_left]
    omega
  let N : ℕ := (P.n - 1 - ρ0) / P.L
  have hN_lt : ρ0 + N * P.L < P.n := by
    have h1 : N * P.L ≤ P.n - 1 - ρ0 := Nat.div_mul_le_self (P.n - 1 - ρ0) P.L
    omega
  have hN_ge : P.n ≤ (N + 2) * P.L := by
    have h1 : P.L * N + (P.n - 1 - ρ0) % P.L = P.n - 1 - ρ0 := Nat.div_add_mod (P.n - 1 - ρ0) P.L
    have h2 : (P.n - 1 - ρ0) % P.L < P.L := Nat.mod_lt (P.n - 1 - ρ0) P.hL_pos
    have h3 : (N + 2) * P.L = P.L * N + 2 * P.L := by ring
    omega
  set w : ℚ := 1 / 3 + 2 * ε
  have hw_lt : w < 1 / 2 := by
    dsimp only [w, ε]
    have : 4 * (r : ℚ) < (P.n : ℚ) := by exact_mod_cast (by omega : 4 * r < P.n)
    rw [show (1 / 3 : ℚ) + 2 * ((r : ℚ) / (3 * (P.n : ℚ))) =
        ((P.n : ℚ) + 2 * (r : ℚ)) / (3 * (P.n : ℚ)) by field_simp [ne_of_gt hnQ_pos]]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let p : ℤ := ⌊(K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2⌋
  let δ : ℚ := (K : ℚ) * (P.L : ℚ) / (P.n : ℚ) - (p : ℚ)
  have hδ_le : |δ| ≤ 1 / 2 := by
    have h1 := Int.floor_le ((K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2)
    rw [abs_le]; dsimp only [δ, p] at h1 h2 ⊢; constructor <;> linarith
  have hprog_step : ∀ k : ℕ, k ≤ N →
      Int.fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ)) =
        Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + (k : ℚ) * δ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := by omega
      have hlt_k : ρ0 + k * P.L < P.n := by
        have := Nat.mul_le_mul_right P.L hk_le; omega
      have hlt_k1 : ρ0 + (k + 1) * P.L < P.n := by
        have := Nat.mul_le_mul_right P.L hk; omega
      have hb_k := hS_band (ρ0 + k * P.L) (by omega) hlt_k (hρ0_inS k hlt_k)
      have hb_k1 := hS_band (ρ0 + (k + 1) * P.L) (by omega) hlt_k1 (hρ0_inS (k + 1) hlt_k1)
      set fk := Int.fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ))
      set fk1 := Int.fract ((K : ℚ) * ((ρ0 + (k + 1) * P.L : ℕ) : ℚ) / (P.n : ℚ))
      have hdiff_mod : ModOne (fk1 - fk) δ := by
        have h1 := modOne_sub
          (modOne_symm (modOne_fract ((K : ℚ) * ((ρ0 + (k + 1) * P.L : ℕ) : ℚ) / (P.n : ℚ))))
          (modOne_symm (modOne_fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ))))
        refine modOne_trans h1 ⟨p, ?_⟩
        dsimp only [δ]; push_cast; ring
      rcases hdiff_mod with ⟨kint, hkint⟩
      have habs : |(fk1 - fk) - δ| < 1 := by
        have hfw : |fk1 - fk| ≤ w := by
          rw [abs_le]; dsimp only [w]; constructor <;> linarith [hb_k.1, hb_k.2, hb_k1.1, hb_k1.2]
        calc |(fk1 - fk) - δ| ≤ |fk1 - fk| + |δ| := abs_sub _ _
          _ ≤ w + 1 / 2 := by linarith
          _ < 1 := by linarith
      have hstep : fk1 - fk = δ := eq_of_sub_eq_int_of_abs_lt_one hkint habs
      have hih : fk = Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + (k : ℚ) * δ := ih hk_le
      change fk1 = Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + ((k + 1 : ℕ) : ℚ) * δ
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  let β : ℚ := (P.n : ℚ) * δ / (P.L : ℚ)
  refine ⟨p, β, ?_, ?_, hS_band⟩
  · dsimp only [β, δ]; field_simp [ne_of_gt hLQ_pos, ne_of_gt hnQ_pos]; ring
  · have hb0 := hS_band ρ0 hρ0_pos (by omega) (by simpa using hρ0_inS 0 (by omega))
    have hbN := hS_band (ρ0 + N * P.L) (by omega) hN_lt (hρ0_inS N hN_lt)
    have htele := hprog_step N le_rfl
    have hNδ : (N : ℚ) * |δ| ≤ w := by
      have h1 : |(N : ℚ) * δ| ≤ w := by
        rw [show (N : ℚ) * δ = Int.fract ((K : ℚ) * ((ρ0 + N * P.L : ℕ) : ℚ) / (P.n : ℚ)) -
            Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) by linarith]
        rw [abs_le]; dsimp only [w]; constructor <;> linarith [hb0.1, hb0.2, hbN.1, hbN.2]
      rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (N : ℚ))] at h1
    have hNL_ge : (P.n : ℚ) - 2 * (P.L : ℚ) ≤ (N : ℚ) * (P.L : ℚ) := by
      have : (P.n : ℚ) ≤ ((N + 2 : ℕ) : ℚ) * (P.L : ℚ) := by exact_mod_cast hN_ge
      push_cast at this; linarith
    have hβ_abs : |β| = (P.n : ℚ) * |δ| / (P.L : ℚ) := by
      dsimp only [β]; rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hLQ_pos]
    have hmul : ((P.n : ℚ) - 2 * (P.L : ℚ)) * |β| ≤ (P.n : ℚ) * w := by
      have h1 : ((P.n : ℚ) - 2 * (P.L : ℚ)) * |β| ≤ (N : ℚ) * (P.L : ℚ) * |β| :=
        mul_le_mul_of_nonneg_right hNL_ge (abs_nonneg β)
      have h2 : (N : ℚ) * (P.L : ℚ) * |β| = (P.n : ℚ) * ((N : ℚ) * |δ|) := by
        rw [hβ_abs]; field_simp [ne_of_gt hLQ_pos]
      have h3 : (P.n : ℚ) * ((N : ℚ) * |δ|) ≤ (P.n : ℚ) * w :=
        mul_le_mul_of_nonneg_left hNδ (le_of_lt hnQ_pos)
      linarith
    have hpos_den : (0 : ℚ) < (P.n : ℚ) - 2 * (P.L : ℚ) := by
      have : 2 * (P.L : ℚ) < (P.n : ℚ) := by exact_mod_cast h2L_lt_n
      linarith
    have hnw : 2 * ((P.n : ℚ) * w) < (P.n : ℚ) - 2 * (P.L : ℚ) := by
      have h1 : (P.n : ℚ) * w = (P.n : ℚ) / 3 + 2 * (r : ℚ) / 3 := by
        dsimp only [w, ε]; field_simp [ne_of_gt hnQ_pos]
      have h2 : 4 * (r : ℚ) + 6 * (P.L : ℚ) < (P.n : ℚ) := by exact_mod_cast h4r_6L_lt_n
      linarith
    nlinarith

/-- Grid snapping on the `1 / L` grid (equation 40): since `3 ∣ L`, any grid point within
`< 1 / L` of `[1/3, 2/3]` lies inside `[1/3, 2/3]`. -/
lemma cond_iv_grid_snap {r : ℕ} (P : Params r) (z : ℤ) (Δ : ℚ)
    (hmod : ModOne Δ ((z : ℚ) / (P.L : ℚ)))
    (hlo : 1 / 3 - 1 / (P.L : ℚ) < Δ) (hhi : Δ < 2 / 3 + 1 / (P.L : ℚ)) :
    (1 / 3 : ℚ) ≤ Int.fract ((z : ℚ) / (P.L : ℚ)) ∧
    Int.fract ((z : ℚ) / (P.L : ℚ)) ≤ 2 / 3 := by
  have hLpos := P.hL_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast hLpos
  have hPpos : (0 : ℚ) < (P.Pprod : ℚ) := by exact_mod_cast P.hPprod_pos
  set m : ℕ := (z % (P.L : ℤ)).toNat
  have hfr : Int.fract ((z : ℚ) / (P.L : ℚ)) = (m : ℚ) / (P.L : ℚ) :=
    fract_div_nat_eq z hLpos
  rw [hfr]
  have hm_lt : m < P.L := by
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < P.L)
    have := Int.emod_nonneg z (by omega : (P.L : ℤ) ≠ 0)
    omega
  have hΔ_01 : 0 < Δ ∧ Δ < 1 := by
    have hLQ : (15 : ℚ) ≤ (P.L : ℚ) := by exact_mod_cast P.hL_ge
    have h1L : (1 : ℚ) / (P.L : ℚ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]; linarith
    constructor <;> linarith
  have hΔ_eq : Δ = (m : ℚ) / (P.L : ℚ) := by
    have hm1 : ModOne Δ ((m : ℚ) / (P.L : ℚ)) := by
      rw [← hfr]; exact modOne_trans hmod (modOne_fract _)
    rcases hm1 with ⟨k, hk⟩
    have habs : |Δ - (m : ℚ) / (P.L : ℚ)| < 1 := by
      have hm0 : (0 : ℚ) ≤ (m : ℚ) / (P.L : ℚ) := by positivity
      have hm1' : (m : ℚ) / (P.L : ℚ) < 1 := by
        rw [div_lt_one hLQ_pos]; exact_mod_cast hm_lt
      rw [abs_lt]; constructor <;> linarith
    exact eq_of_sub_eq_int_of_abs_lt_one hk habs
  rw [hΔ_eq] at hlo hhi
  have hL3P : (P.L : ℚ) = 3 * (P.Pprod : ℚ) := by dsimp only [L]; push_cast; rfl
  have hm_gt : (P.Pprod : ℚ) - 1 < (m : ℚ) := by
    rw [div_sub_div _ _ (by norm_num) (ne_of_gt hLQ_pos),
        div_lt_div_iff₀ (by positivity) hLQ_pos] at hlo
    nlinarith
  have hm_lt2 : (m : ℚ) < 2 * (P.Pprod : ℚ) + 1 := by
    rw [div_add_div _ _ (by norm_num) (ne_of_gt hLQ_pos),
        div_lt_div_iff₀ hLQ_pos (by positivity)] at hhi
    nlinarith
  have hm_lo_nat : P.Pprod ≤ m := by
    have : (P.Pprod : ℤ) - 1 < (m : ℤ) := by
      exact_mod_cast (show ((P.Pprod : ℤ) - 1 : ℚ) < (m : ℚ) by push_cast; linarith)
    omega
  have hm_hi_nat : m ≤ 2 * P.Pprod := by
    have : m < 2 * P.Pprod + 1 := by
      exact_mod_cast (show (m : ℚ) < ((2 * P.Pprod + 1 : ℕ) : ℚ) by push_cast; linarith)
    omega
  constructor
  · rw [hL3P, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (P.Pprod : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_lo_nat
    linarith
  · rw [hL3P, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℚ) ≤ 2 * (P.Pprod : ℚ) := by exact_mod_cast hm_hi_nat
    linarith

/-- Step 4 of Proposition 6.1: snap every generic residue class onto `[1/3, 2/3]` for both
`α ρ` and `α ρ + β`. -/
lemma cond_iv_exact_band {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (hK_eq : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hβ_lt_half : |β| < 1 / 2)
    (hS_band : ∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
      1 / 3 - (r : ℚ) / (3 * (P.n : ℚ)) ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
      Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + (r : ℚ) / (3 * (P.n : ℚ))) :
    ∀ ρ : ℕ, P.IsGeneric ρ →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3 := by
  have hnQ_pos : (0 : ℚ) < (P.n : ℚ) := by exact_mod_cast P.hn_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast P.hL_pos
  have hgrid_ineq : 2 * r * P.L + 3 * P.L ^ 2 < 6 * P.n := by
    have hgt := P.hn_gt_L
    have hq_ge := P.hq_ge
    have h1 : (r + 1) * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have ha : 1 ≤ 1000 * (3 * P.t + 1) := by omega
      have hb := Nat.le_mul_of_pos_left ((r + 1) * P.L ^ 2) ha
      linarith
    have h2 : r * P.L ≤ r * P.L ^ 2 :=
      Nat.mul_le_mul_left r (by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos)
    nlinarith
  have h2L_lt_n : 2 * P.L < P.n := by
    have hL_ge := P.hL_ge; nlinarith
  have herr_small : (r : ℚ) / (3 * (P.n : ℚ)) + (P.L : ℚ) / (2 * (P.n : ℚ)) < 1 / (P.L : ℚ) := by
    have hQ : 2 * (r : ℚ) * (P.L : ℚ) + 3 * (P.L : ℚ) ^ 2 < 6 * (P.n : ℚ) := by
      exact_mod_cast hgrid_ineq
    rw [div_add_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) hLQ_pos]
    nlinarith
  intro ρ hρgen
  set ρ' : ℕ := ρ % P.L
  have hρ'_lt : ρ' < P.L := Nat.mod_lt ρ P.hL_pos
  have hρ'_gen : P.IsGeneric ρ' := (P.isGeneric_of_modEq (Nat.mod_modEq ρ P.L)).mpr hρgen
  have hρ'_pos : 0 < ρ' := by have := hρ'_gen.1; omega
  have hα_same : Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ : ℚ)) =
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) := by
    refine fract_eq_of_modOne ⟨p * ((ρ / P.L : ℕ) : ℤ), ?_⟩
    have hdiv : (ρ : ℚ) - (ρ' : ℚ) = (P.L : ℚ) * ((ρ / P.L : ℕ) : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod ρ P.L)
      simp only [Nat.cast_add, Nat.cast_mul] at h
      change (P.L : ℚ) * ((ρ / P.L : ℕ) : ℚ) + (ρ' : ℚ) = (ρ : ℚ) at h
      linarith
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp [ne_of_gt hLQ_pos]
    linear_combination (p : ℚ) * hdiv
  have hs1_inS : (ρ' : ZMod P.n) ∈ P.S := by
    refine P.mem_S_of_isGeneric hρ'_pos (by omega) hρ'_gen ?_
    intro hinv
    have hcast : ((2 * ρ' : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    omega
  have hb1 := hS_band ρ' hρ'_pos (by omega) hs1_inS
  let Δ1 : ℚ := Int.fract ((K : ℚ) * (ρ' : ℚ) / (P.n : ℚ)) - β * (ρ' : ℚ) / (P.n : ℚ)
  have hΔ1_mod : ModOne Δ1 (((p * (ρ' : ℤ) : ℤ) : ℚ) / (P.L : ℚ)) := by
    refine modOne_trans (modOne_sub (modOne_symm (modOne_fract _)) (modOne_refl _)) ⟨0, ?_⟩
    rw [hK_eq]; push_cast; field_simp [ne_of_gt hnQ_pos, ne_of_gt hLQ_pos]; ring
  have hβ1_small : |β * (ρ' : ℚ) / (P.n : ℚ)| < (P.L : ℚ) / (2 * (P.n : ℚ)) := by
    have hρQ_pos : (0 : ℚ) < (ρ' : ℚ) := by exact_mod_cast hρ'_pos
    rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hρQ_pos]
    have hρQ : (ρ' : ℚ) < (P.L : ℚ) := by exact_mod_cast hρ'_lt
    have h1 : |β| * (ρ' : ℚ) < (1 / 2) * (P.L : ℚ) := by nlinarith [abs_nonneg β]
    rw [div_lt_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hf0_band : (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) ≤ 2 / 3 := by
    have hsnap := P.cond_iv_grid_snap (p * (ρ' : ℤ)) Δ1 hΔ1_mod
      (by dsimp only [Δ1]; linarith [(abs_lt.mp hβ1_small).2, hb1.1, herr_small])
      (by dsimp only [Δ1]; linarith [(abs_lt.mp hβ1_small).1, hb1.2, herr_small])
    have heq : (((p * (ρ' : ℤ) : ℤ) : ℚ) / (P.L : ℚ)) = ((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) := by
      push_cast; ring
    rwa [heq] at hsnap
  let klast : ℕ := (P.n - 1 - ρ') / P.L
  let s2 : ℕ := ρ' + klast * P.L
  have hs2_lt : s2 < P.n := by
    have h1 : klast * P.L ≤ P.n - 1 - ρ' := Nat.div_mul_le_self (P.n - 1 - ρ') P.L
    dsimp only [s2]; omega
  have hs2_ge : P.n - P.L ≤ s2 := by
    have h1 : P.L * klast + (P.n - 1 - ρ') % P.L = P.n - 1 - ρ' :=
      Nat.div_add_mod (P.n - 1 - ρ') P.L
    have h2 : (P.n - 1 - ρ') % P.L < P.L := Nat.mod_lt (P.n - 1 - ρ') P.hL_pos
    have h3 : klast * P.L = P.L * klast := mul_comm _ _
    dsimp only [s2]; omega
  have hs2_gen : P.IsGeneric s2 :=
    (P.isGeneric_of_modEq (by
      dsimp only [s2]
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod])).mpr hρ'_gen
  have hs2_inS : (s2 : ZMod P.n) ∈ P.S := by
    refine P.mem_S_of_isGeneric (by omega) hs2_lt hs2_gen ?_
    intro hinv
    have hcast : ((2 * s2 : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
    have : 2 * s2 > P.n := by omega
    have : 2 * s2 < 2 * P.n := by omega
    rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2 <;> nlinarith
  have hb2 := hS_band s2 (by omega) hs2_lt hs2_inS
  let Δ2 : ℚ := Int.fract ((K : ℚ) * (s2 : ℚ) / (P.n : ℚ)) +
    β * ((P.n - s2 : ℕ) : ℚ) / (P.n : ℚ)
  let z2 : ℤ := p * (ρ' : ℤ) + K * (P.L : ℤ) - p * (P.n : ℤ)
  have hΔ2_mod : ModOne Δ2 ((z2 : ℚ) / (P.L : ℚ)) := by
    refine modOne_trans (modOne_add (modOne_symm (modOne_fract _)) (modOne_refl _))
      ⟨p * (klast : ℤ), ?_⟩
    have hs2Q : (s2 : ℚ) = (ρ' : ℚ) + (klast : ℚ) * (P.L : ℚ) := by
      dsimp only [s2]; push_cast; ring
    have hsubQ : ((P.n - s2 : ℕ) : ℚ) = (P.n : ℚ) - (s2 : ℚ) := Nat.cast_sub (le_of_lt hs2_lt)
    dsimp only [z2]; rw [hsubQ, hs2Q]; push_cast; rw [hK_eq]
    field_simp [ne_of_gt hnQ_pos, ne_of_gt hLQ_pos]; ring
  have hβ2_small : |β * ((P.n - s2 : ℕ) : ℚ) / (P.n : ℚ)| < (P.L : ℚ) / (2 * (P.n : ℚ)) := by
    have hpos_sub : (0 : ℚ) < ((P.n - s2 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < P.n - s2 by omega)
    have hle_sub : ((P.n - s2 : ℕ) : ℚ) ≤ (P.L : ℚ) := by
      exact_mod_cast (show P.n - s2 ≤ P.L by omega)
    rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hpos_sub]
    have h1 : |β| * ((P.n - s2 : ℕ) : ℚ) < (1 / 2) * (P.L : ℚ) := by nlinarith [abs_nonneg β]
    rw [div_lt_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hf1_band : (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) ≤ 2 / 3 := by
    have hsnap := P.cond_iv_grid_snap z2 Δ2 hΔ2_mod
      (by dsimp only [Δ2]; linarith [(abs_lt.mp hβ2_small).1, hb2.1, herr_small])
      (by dsimp only [Δ2]; linarith [(abs_lt.mp hβ2_small).2, hb2.2, herr_small])
    have heq : (z2 : ℚ) / (P.L : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β := by
      dsimp only [z2]; push_cast; rw [hK_eq]; field_simp [ne_of_gt hLQ_pos]; ring
    rwa [heq] at hsnap
  have hdiff_eq : Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) -
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) = β :=
    fract_sub_eq_of_Icc ⟨0, by ring⟩ hf1_band.1 hf1_band.2 hf0_band.1 hf0_band.2 hβ_lt_half
  dsimp only; rw [hα_same]
  exact ⟨hf0_band.1, hf0_band.2, by linarith [hf1_band.1], by linarith [hf1_band.2]⟩

/-- Proposition 6.1: Finite deficits force exact rigidity, hence `cond_iv`. -/
lemma cond_iv {r : ℕ} (P : Params r) (K : ℤ)
    (hsum : (∑ s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n),
      WS42Common.deficit P.n K s) ≤ r) :
    ∃ i : Fin (3 * P.t + 1), 0 < WS42Common.deficit P.n K (P.aUnit i : ZMod P.n) := by
  obtain ⟨p, β, hK_eq, hβ_lt_half, hS_band⟩ := P.cond_iv_band_and_beta K hsum
  have hB := P.cond_iv_exact_band K p β hK_eq hβ_lt_half hS_band
  obtain ⟨i, hi⟩ := P.exact_character_rigidity K p β hK_eq hB
  refine ⟨i, ?_⟩
  have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have hdef1 := deficit_eq_one_of_mul_modEq hn_gt1 P.hn_mod3 K (P.aUnit i : ZMod P.n) hi
  omega

/-! ## Section 6: Disjoint 3-Step Words & Final Assembly (Paper Section 7, Lemma 7.1) -/

/-- Properties of the target sum `M_j` in equation (42)-(43) of Section 7. -/
private lemma word_crt_M_props {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n) (j : Fin (3 * P.t)) :
    let c : ℕ := if z.val = 1 then 2 else 1
    let W : ℕ := z.val + c * P.n
    let M : ℕ :=
      if z.val = 1 then P.aPos j + P.pref.κ j - 2
      else if z.val = P.aPos j then 2 * P.aPos j - 1
      else P.aPos j + P.e j z.val - 1
    P.aPos j < M ∧ M < 2 * P.aPos j ∧ M % 3 = 0 ∧
      M % 5 = (z.val + 5 - c) % 5 ∧ M ≡ P.pref.κ j * W [MOD P.aPos j] := by
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have ha_ge := P.haPos_ge j
  have ha_mod3 := P.haPos_mod3 j
  have ha_pos : 0 < P.aPos j := by omega
  have ha_mod5 : P.aPos j % 5 = 0 := by dsimp only [aPos]; omega
  have hκ_ge := P.pref.hκ_ge j
  have hκ_mod3 := P.pref.hκ_mod3 j
  have hκ_mod5 := P.pref.hκ_mod5 j
  have hκ_lt : P.pref.κ j < P.aPos j := by
    have h1 := P.hκ_lt_aPos j
    have h2 : P.pref.κ j ≤ 4 * (3 * P.t + 1) * P.pref.κ j :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha_half : 2 * P.aPos j < P.n := by
    have h1 : P.aPos j ≤ P.Pprod := P.haPos_le_Pprod j
    have h2 : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
    have h3 : P.L ≤ P.L ^ 2 := by nlinarith
    have h4 : 2 * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have hc : 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) := by nlinarith
      exact Nat.mul_le_mul_right (P.L ^ 2) hc
    omega
  have hcompat_zmod : ((P.pref.κ j * P.n + 1 : ℕ) : ZMod (P.aPos j)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (P.hcompat_aPos j)
  have hz_lt : z.val < P.n := ZMod.val_lt z
  have hz_cases : z.val = 1 ∨ z.val % 3 = 2 := by
    have h0 := P.cond_i ⟨0, by omega⟩ z hz
    have ha0 : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    have hinv0 : (((P.aUnit ⟨0, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self ⟨0, by omega⟩
      rw [ha0, Nat.cast_one, mul_one] at h2
      exact h2
    dsimp only at h0
    rw [hinv0, one_mul] at h0
    rcases h0 with h1 | h2 | ⟨_, _, hmod⟩
    · exact Or.inl h1
    · omega
    · exact Or.inr hmod
  dsimp only
  split_ifs with hz1 hza
  · have hM_lt : P.aPos j + P.pref.κ j - 2 < 2 * P.aPos j := by omega
    refine ⟨by omega, hM_lt, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (2 : ZMod (P.aPos j)))
    have hL_eq : ((P.aPos j + P.pref.κ j - 2 : ℕ) : ZMod (P.aPos j)) + 2 =
        ((P.aPos j + P.pref.κ j : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.aPos j + P.pref.κ j - 2 + 2 = P.aPos j + P.pref.κ j by omega)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h
    have hR_eq : ((P.pref.κ j * (z.val + 2 * P.n) : ℕ) : ZMod (P.aPos j)) + 2 =
        ((P.pref.κ j + 2 * (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 2 * P.n) + 2 =
          P.pref.κ j + 2 * (P.pref.κ j * P.n + 1) by rw [hz1]; ring)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, zero_add]
    have h0 : ((P.pref.κ j : ZMod (P.aPos j)) * (P.n : ZMod (P.aPos j)) + 1) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod
    rw [h0, mul_zero, add_zero]
  · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (1 : ZMod (P.aPos j)))
    have hL_eq : ((2 * P.aPos j - 1 : ℕ) : ZMod (P.aPos j)) + 1 =
        ((2 * P.aPos j : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show 2 * P.aPos j - 1 + 1 = 2 * P.aPos j by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hR_eq : ((P.pref.κ j * (z.val + 1 * P.n) : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.pref.κ j * P.aPos j + (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 1 * P.n) + 1 =
          P.pref.κ j * P.aPos j + (P.pref.κ j * P.n + 1) by rw [hza]; ring)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, mul_zero, zero_add]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod.symm
  · have hz_mod3 : z.val % 3 = 2 := hz_cases.resolve_left hz1
    let idx : Fin (3 * P.t + 1) := ⟨j.1 + 1, by omega⟩
    have ha_idx : P.aNat idx = P.aPos j := by
      dsimp only [aNat, idx]
      have hne : j.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]; rfl
    have hu_cond := P.cond_i idx z hz
    set u := ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z).val
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      have h1 : (((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z = 1 := by
        rw [← ZMod.natCast_zmod_val ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z)]
        change (u : ZMod P.n) = 1
        rw [hu1, Nat.cast_one]
      have hz_eq : z = (P.aPos j : ZMod P.n) := by
        calc
          z = (P.aUnit idx : ZMod P.n) *
              ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          _ = (P.aUnit idx : ZMod P.n) := by rw [h1, mul_one]
          _ = (P.aPos j : ZMod P.n) := by rw [P.aUnit_coe, ha_idx]
      have hval : z.val = P.aPos j := by
        rw [hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hza hval
    have hu_ne_neg1 : u ≠ P.n - 1 := by
      intro hu_neg
      have h1 : (((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z = -1 := by
        have hcast : ((P.n - 1 : ℕ) : ZMod P.n) = -1 := by
          rw [Nat.cast_sub (by have := P.hn_pos; omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [← ZMod.natCast_zmod_val ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z)]
        change (u : ZMod P.n) = -1
        rw [hu_neg, hcast]
      have hz_eq : z = -(P.aPos j : ZMod P.n) := by
        calc
          z = (P.aUnit idx : ZMod P.n) *
              ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          _ = -(P.aUnit idx : ZMod P.n) := by rw [h1, mul_neg_one]
          _ = -(P.aPos j : ZMod P.n) := by rw [P.aUnit_coe, ha_idx]
      have ha_ne0 : (P.aPos j : ZMod P.n) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        omega
      have hval : z.val = P.n - P.aPos j := by
        rw [hz_eq, ZMod.neg_val, ite_eq_right ha_ne0, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have hu_mod3 : u % 3 = 2 := by
      rcases hu_cond with h1 | h2 | ⟨_, _, hmod⟩
      · exact absurd h1 hu_ne1
      · exact absurd h2 hu_ne_neg1
      · exact hmod
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j hz0 hz_lt
    rw [ZMod.natCast_zmod_val] at hval
    have hu_eq : u = (z.val + P.e j z.val * P.n) / P.aPos j := hval
    have hmul : P.aPos j * u = z.val + P.e j z.val * P.n := by
      rw [hu_eq]; exact Nat.mul_div_cancel' hdvd
    have he_mod3 : P.e j z.val % 3 = 2 := by
      have hm := congrArg (· % 3) hmul
      have hL3 : (P.aPos j * u) % 3 = 1 := by rw [Nat.mul_mod, ha_mod3, hu_mod3]
      have hR3 : (z.val + P.e j z.val * P.n) % 3 = (2 + P.e j z.val % 3) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, hz_mod3, P.hn_mod3, mul_one, Nat.mod_mod]
      rw [hL3, hR3] at hm
      omega
    have he_lt := P.e_lt j z.val
    have he_mod5 : P.e j z.val % 5 = z.val % 5 := by
      have h1 : P.e j z.val ≡ P.pref.κ j * z.val [MOD P.aPos j] := Nat.mod_modEq _ _
      have h2 : P.e j z.val ≡ P.pref.κ j * z.val [MOD 5] :=
        h1.of_dvd ⟨P.pref.d j, rfl⟩
      rw [Nat.ModEq, Nat.mul_mod, hκ_mod5, one_mul, Nat.mod_mod] at h2
      exact h2
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (1 : ZMod (P.aPos j)))
    have hL_eq : ((P.aPos j + P.e j z.val - 1 : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.aPos j + P.e j z.val : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.aPos j + P.e j z.val - 1 + 1 = P.aPos j + P.e j z.val by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hR_eq : ((P.pref.κ j * (z.val + 1 * P.n) : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.pref.κ j * z.val + (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 1 * P.n) + 1 =
          P.pref.κ j * z.val + (P.pref.κ j * P.n + 1) by ring)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have he_zmod : (P.e j z.val : ZMod (P.aPos j)) =
        ((P.pref.κ j * z.val : ℕ) : ZMod (P.aPos j)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, zero_add]
    have h0 : ((P.pref.κ j : ZMod (P.aPos j)) * (P.n : ZMod (P.aPos j)) + 1) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod
    rw [h0, add_zero]
    simpa [Nat.cast_mul] using he_zmod

/-- CRT construction of generic residue classes `ρ₁, ρ₃ (mod L)` with `2ρ₁ + ρ₃ ≡ W [MOD L]`. -/
private lemma word_crt_classes {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n) :
    ∃ (W ρ1 ρ3 : ℕ), P.n < W ∧ W ≤ 2 * P.n + 1 ∧ (W : ZMod P.n) = z ∧
      ρ1 < P.L ∧ ρ3 < P.L ∧ P.IsGeneric ρ1 ∧ P.IsGeneric ρ3 ∧
      ρ1 + ρ1 + ρ3 ≡ W [MOD P.L] := by
  let c : ℕ := if z.val = 1 then 2 else 1
  let W : ℕ := z.val + c * P.n
  have hz_cases : z.val = 1 ∨ z.val % 3 = 2 := by
    have h0 := P.cond_i ⟨0, by omega⟩ z hz
    have ha0 : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    have hinv0 : (((P.aUnit ⟨0, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self ⟨0, by omega⟩
      rw [ha0, Nat.cast_one, mul_one] at h2
      exact h2
    dsimp only at h0
    rw [hinv0, one_mul] at h0
    rcases h0 with h1 | h2 | ⟨_, _, hmod⟩
    · exact Or.inl h1
    · omega
    · exact Or.inr hmod
  have hW_gt : P.n < W := by dsimp only [W, c]; split_ifs <;> omega
  have hW_le : W ≤ 2 * P.n + 1 := by dsimp only [W, c]; split_ifs <;> omega
  have hW_cast : (W : ZMod P.n) = z := by
    dsimp only [W]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hW_mod3 : W % 3 = 0 := by
    have hn3 := P.hn_mod3
    dsimp only [W, c]
    split_ifs with hz1
    · rw [hz1]; omega
    · have := hz_cases.resolve_left hz1; omega
  let M : Fin (3 * P.t) → ℕ := fun j =>
    if z.val = 1 then P.aPos j + P.pref.κ j - 2
    else if z.val = P.aPos j then 2 * P.aPos j - 1
    else P.aPos j + P.e j z.val - 1
  have hM : ∀ j, P.aPos j < M j ∧ M j < 2 * P.aPos j ∧ M j % 3 = 0 ∧
      M j % 5 = (z.val + 5 - c) % 5 ∧ M j ≡ P.pref.κ j * W [MOD P.aPos j] :=
    fun j => P.word_crt_M_props z hz hz0 hz_half j
  let E1 : Fin (3 * P.t) → ℕ := fun j => 2 + 15 * ((M j / 3 - 2) / 15)
  let E3 : Fin (3 * P.t) → ℕ := fun j => M j - 2 * E1 j
  have hE_props : ∀ j, E1 j < P.aPos j ∧ E3 j < P.aPos j ∧
      E1 j % 3 = 2 ∧ E3 j % 3 = 2 ∧ E1 j % 5 = 2 ∧
      E3 j % 5 = (z.val + 6 - c) % 5 ∧ 2 * E1 j + E3 j = M j := by
    intro j
    obtain ⟨hM_gt, hM_lt, hM3, hM5, _⟩ := hM j
    have ha_ge := P.haPos_ge j
    set m := M j / 3
    have h3m : M j = 3 * m := by omega
    set qm := (m - 2) / 15
    set bm := (m - 2) % 15
    have hbm_lt : bm < 15 := Nat.mod_lt _ (by omega)
    have hm_eq : m = 2 + 15 * qm + bm := by
      have hdiv := Nat.div_add_mod (m - 2) 15
      omega
    have hE1_eq : E1 j = 2 + 15 * qm := rfl
    have hE3_eq : E3 j = E1 j + 3 * bm := by
      dsimp only [E3]; omega
    have hsum : 2 * E1 j + E3 j = M j := by omega
    have hE1_lt : E1 j < P.aPos j := by omega
    have hE3_lt : E3 j < P.aPos j := by omega
    have hc_le : c ≤ 2 := by dsimp only [c]; split_ifs <;> omega
    refine ⟨hE1_lt, hE3_lt, by omega, by omega, by omega, by omega, hsum⟩
  obtain ⟨ρ1, hρ1_lt, hρ1_3, hρ1_5, hρ1_e⟩ := P.exists_crt_L 2 2 E1
    (fun j => (hE_props j).2.2.2.2.1) (fun j => (hE_props j).1)
  obtain ⟨ρ3, hρ3_lt, hρ3_3, hρ3_5, hρ3_e⟩ := P.exists_crt_L 2 (z.val + 6 - c) E3
    (fun j => (hE_props j).2.2.2.2.2.1) (fun j => (hE_props j).2.1)
  have hρ1_gen : P.IsGeneric ρ1 :=
    ⟨by omega, fun j => by rw [hρ1_e j]; exact (hE_props j).2.2.1⟩
  have hρ3_gen : P.IsGeneric ρ3 :=
    ⟨by omega, fun j => by rw [hρ3_e j]; exact (hE_props j).2.2.2.1⟩
  have hmod3 : ρ1 + ρ1 + ρ3 ≡ W [MOD 3] := by
    rw [Nat.ModEq]; omega
  have hmod5 : ρ1 + ρ1 + ρ3 ≡ W [MOD 5] := by
    have hn5 := P.hn_mod5
    rw [Nat.ModEq]
    dsimp only [W, c] at hρ3_5 ⊢
    split_ifs at hρ3_5 ⊢ <;> omega
  have hmod_d : ∀ j : Fin (3 * P.t), ρ1 + ρ1 + ρ3 ≡ W [MOD P.pref.d j] := by
    intro j
    have h1 : P.pref.κ j * ρ1 ≡ E1 j [MOD P.aPos j] := by
      rw [← hρ1_e j]; exact (Nat.mod_modEq _ _).symm
    have h3 : P.pref.κ j * ρ3 ≡ E3 j [MOD P.aPos j] := by
      rw [← hρ3_e j]; exact (Nat.mod_modEq _ _).symm
    have hsum_a : P.pref.κ j * (ρ1 + ρ1 + ρ3) ≡ P.pref.κ j * W [MOD P.aPos j] := by
      have hl : P.pref.κ j * (ρ1 + ρ1 + ρ3) =
          P.pref.κ j * ρ1 + P.pref.κ j * ρ1 + P.pref.κ j * ρ3 := by ring
      rw [hl]
      have hadd := (h1.add h1).add h3
      have hEsum : E1 j + E1 j + E3 j = M j := by
        have := (hE_props j).2.2.2.2.2.2; omega
      rw [hEsum] at hadd
      exact hadd.trans (hM j).2.2.2.2
    have hsum_d : P.pref.κ j * (ρ1 + ρ1 + ρ3) ≡ P.pref.κ j * W [MOD P.pref.d j] :=
      hsum_a.of_dvd ⟨5, by dsimp [aPos]; ring⟩
    exact Nat.ModEq.cancel_left_of_coprime (P.pref.hκ_coprime_d P.hq_ge j).symm hsum_d
  have hmod_prod : ρ1 + ρ1 + ρ3 ≡ W [MOD ∏ j : Fin (3 * P.t), P.pref.d j] :=
    modEq_prod_of_pairwise_coprime P.pref.hd_pairwise_coprime hmod_d
  have hcop5_prod : Nat.Coprime 5 (∏ j : Fin (3 * P.t), P.pref.d j) :=
    Nat.Coprime.prod_right fun j _ => (P.pref.hd_coprime_5 j).symm
  have hmod_Pprod : ρ1 + ρ1 + ρ3 ≡ W [MOD P.Pprod] :=
    modEq_mul_of_coprime hcop5_prod hmod5 hmod_prod
  have hcop3_Pprod : Nat.Coprime 3 P.Pprod :=
    Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right fun j _ => (P.pref.hd_coprime_3 j).symm)
  have hmod_L : ρ1 + ρ1 + ρ3 ≡ W [MOD P.L] :=
    modEq_mul_of_coprime hcop3_Pprod hmod3 hmod_Pprod
  exact ⟨W, ρ1, ρ3, hW_gt, hW_le, hW_cast, hρ1_lt, hρ3_lt, hρ1_gen, hρ3_gen, hmod_L⟩

/-- Lemma 7.1: Any `z ∈ J` admits a 3-step word in `S` avoiding any forbidden set of size
`≤ 6 * r + 2`. -/
lemma exists_word_avoiding {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n)
    (F : Finset (ZMod P.n)) (hF : F.card ≤ 6 * r + 2) :
    ∃ s1 s2 s3 : ZMod P.n,
      s1 ∈ P.S ∧ s2 ∈ P.S ∧ s3 ∈ P.S ∧
      s1 + s2 + s3 = z ∧ s1 ∉ F ∧ s2 ∉ F ∧ s3 ∉ F := by
  obtain ⟨W, ρ1, ρ3, hW_gt, hW_le, hW_cast, hρ1_lt, _, hρ1_gen, hρ3_gen, hmod_L⟩ :=
    P.word_crt_classes z hz hz0 hz_half
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have hspan_bound : 24 * ((12 * r + 8) * P.L + 1) < P.n := by
    have h1 : 4 * 15 * P.L ≤ (3 * P.t + 1) * P.L ^ 2 := by
      have hL15 : 15 * P.L ≤ P.L ^ 2 := by nlinarith
      nlinarith
    have h2 : 60000 * (r + 1) * P.L ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have := Nat.mul_le_mul_left (1000 * (r + 1)) h1
      linarith
    have h3 : 24 * (12 * r + 8) * P.L + 24 ≤ 60000 * (r + 1) * P.L := by nlinarith
    linarith
  let lo : ℕ := W / 3 - P.n / 24
  let k0 : ℕ := lo / P.L + 1
  let cand : Fin (12 * r + 7) → ℕ := fun k => ρ1 + (k0 + k.1) * P.L
  have hcand_bounds : ∀ k : Fin (12 * r + 7),
      W / 3 - P.n / 24 < cand k ∧ cand k < W / 3 := by
    intro k
    have hk_lt := k.2
    have hlo_lt : lo < k0 * P.L := by
      have hdiv := Nat.div_add_mod lo P.L
      have hmod := Nat.mod_lt lo P.hL_pos
      dsimp only [k0]
      nlinarith
    have hk0_le : k0 * P.L ≤ lo + P.L := by
      have hdiv := Nat.div_mul_le_self lo P.L
      dsimp only [k0]
      nlinarith
    have hcand_ge : k0 * P.L ≤ cand k := by
      dsimp only [cand]
      have : k0 * P.L ≤ (k0 + k.1) * P.L := Nat.mul_le_mul_right P.L (Nat.le_add_right k0 k.1)
      omega
    have hcand_lt : cand k < lo + (12 * r + 8) * P.L := by
      dsimp only [cand]
      have hk_le : k.1 * P.L ≤ (12 * r + 6) * P.L :=
        Nat.mul_le_mul_right P.L (by omega)
      nlinarith
    have hspan_lt : (12 * r + 8) * P.L < P.n / 24 := by omega
    refine ⟨by omega, ?_⟩
    have : P.n / 24 ≤ W / 3 := by omega
    dsimp only [lo] at hcand_lt
    omega
  have hcand_mod : ∀ k, cand k ≡ ρ1 [MOD P.L] := fun k => by
    dsimp only [cand]
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
  let F' : Finset (ZMod P.n) := insert ((P.n / 2 : ℕ) : ZMod P.n) F
  have hF'_card : F'.card ≤ 6 * r + 3 := by
    have := Finset.card_insert_le ((P.n / 2 : ℕ) : ZMod P.n) F
    dsimp only [F']
    omega
  let f1 : Fin (12 * r + 7) → ZMod P.n := fun k => (cand k : ZMod P.n)
  have hf1_inj : Function.Injective f1 := by
    intro k1 k2 heq
    have h1 := (hcand_bounds k1).2
    have h2 := (hcand_bounds k2).2
    have hval := congrArg ZMod.val heq
    dsimp only [f1] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    have hk_eq : k1.1 = k2.1 := by
      dsimp only [cand] at hval
      have hmul : (k0 + k1.1) * P.L = (k0 + k2.1) * P.L := by omega
      have hadd := Nat.eq_of_mul_eq_mul_right P.hL_pos hmul
      omega
    exact Fin.ext hk_eq
  have hex_k1 : ∃ k1 : Fin (12 * r + 7), f1 k1 ∉ F' := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.image f1 ⊆ F' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hnone k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_fin] at hcard
    omega
  obtain ⟨k1, hk1⟩ := hex_k1
  let f2 : Fin (12 * r + 7) → ZMod P.n := fun k => z - f1 k1 - f1 k
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    dsimp only [f2] at hab
    have : f1 a = f1 b := by linear_combination -hab
    exact hf1_inj this
  have hex_k2 : ∃ k2 : Fin (12 * r + 7), f1 k2 ∉ F' ∧ f2 k2 ∉ F' := by
    let bad1 := Finset.univ.filter (fun k : Fin (12 * r + 7) => f1 k ∈ F')
    let bad2 := Finset.univ.filter (fun k : Fin (12 * r + 7) => f2 k ∈ F')
    have hcard1 : bad1.card ≤ F'.card := by
      have hsub : bad1.image f1 ⊆ F' := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      simpa [Finset.card_image_of_injective _ hf1_inj] using Finset.card_le_card hsub
    have hcard2 : bad2.card ≤ F'.card := by
      have hsub : bad2.image f2 ⊆ F' := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      simpa [Finset.card_image_of_injective _ hf2_inj] using Finset.card_le_card hsub
    have hunion : (bad1 ∪ bad2).card < (Finset.univ : Finset (Fin (12 * r + 7))).card := by
      have hu := Finset.card_union_le bad1 bad2
      rw [Finset.card_fin]
      omega
    obtain ⟨k2, _, hk2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
    refine ⟨k2, ?_, ?_⟩
    · intro h1
      exact hk2_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · intro h2
      exact hk2_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
  obtain ⟨k2, hk2_1, hk2_2⟩ := hex_k2
  have hno_inv : ∀ x : ℕ, 0 < x → x < P.n → (x : ZMod P.n) ∉ F' →
      (x : ZMod P.n) + (x : ZMod P.n) ≠ 0 := by
    intro x hx0 hxn hxF hinv
    have hcast : ((2 * x : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2 <;> nlinarith
    have hx_half : x = P.n / 2 := by subst hc1; omega
    exact hxF (by rw [hx_half]; exact Finset.mem_insert_self _ _)
  let s1Nat : ℕ := cand k1
  let s2Nat : ℕ := cand k2
  let s3Nat : ℕ := W - s1Nat - s2Nat
  have hb1 := hcand_bounds k1
  have hb2 := hcand_bounds k2
  have hs1_pos : 0 < s1Nat := by omega
  have hs1_lt : s1Nat < P.n := by omega
  have hs2_pos : 0 < s2Nat := by omega
  have hs2_lt : s2Nat < P.n := by omega
  have hs3_pos : 0 < s3Nat := by dsimp only [s3Nat]; omega
  have hs3_lt : s3Nat < P.n := by dsimp only [s3Nat]; omega
  have hsum_nat : s1Nat + s2Nat + s3Nat = W := by dsimp only [s3Nat]; omega
  have hs3_cast : (s3Nat : ZMod P.n) = f2 k2 := by
    have h1 : (s1Nat : ZMod P.n) + (s2Nat : ZMod P.n) + (s3Nat : ZMod P.n) = z := by
      rw [← Nat.cast_add, ← Nat.cast_add, hsum_nat, hW_cast]
    dsimp only [f2, f1]
    linear_combination h1
  have hs1_inS : (s1Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs1_pos hs1_lt ((P.isGeneric_of_modEq (hcand_mod k1)).mpr hρ1_gen)
      (hno_inv s1Nat hs1_pos hs1_lt hk1)
  have hs2_inS : (s2Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs2_pos hs2_lt ((P.isGeneric_of_modEq (hcand_mod k2)).mpr hρ1_gen)
      (hno_inv s2Nat hs2_pos hs2_lt hk2_1)
  have hs3_mod : s3Nat ≡ ρ3 [MOD P.L] := by
    have h1 : s1Nat + s2Nat + s3Nat ≡ ρ1 + ρ1 + ρ3 [MOD P.L] := by
      rw [hsum_nat]; exact hmod_L.symm
    have h2 : s1Nat + s2Nat + ρ3 ≡ ρ1 + ρ1 + ρ3 [MOD P.L] :=
      ((hcand_mod k1).add (hcand_mod k2)).add_right ρ3
    exact Nat.ModEq.add_left_cancel' (s1Nat + s2Nat) (h1.trans h2.symm)
  have hs3_notF' : (s3Nat : ZMod P.n) ∉ F' := by rwa [hs3_cast]
  have hs3_inS : (s3Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs3_pos hs3_lt ((P.isGeneric_of_modEq hs3_mod).mpr hρ3_gen)
      (hno_inv s3Nat hs3_pos hs3_lt hs3_notF')
  refine ⟨(s1Nat : ZMod P.n), (s2Nat : ZMod P.n), (s3Nat : ZMod P.n),
    hs1_inS, hs2_inS, hs3_inS, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_add, ← Nat.cast_add, hsum_nat, hW_cast]
  · exact fun h => hk1 (Finset.mem_insert_of_mem h)
  · exact fun h => hk2_1 (Finset.mem_insert_of_mem h)
  · exact fun h => hs3_notF' (Finset.mem_insert_of_mem h)

/-- Condition (iii): `r` pairwise sign-disjoint 3-step words in `S` summing to `s`. -/
lemma cond_iii {r : ℕ} (P : Params r) :
    ∀ s ∈ P.S, 0 < s.val → 2 * s.val < P.n →
      ∃ w : Fin r → Fin 3 → ZMod P.n,
        (∀ m k, w m k ∈ P.S) ∧
        (∀ m, w m 0 + w m 1 + w m 2 = s) ∧
        (∀ m k, w m k ≠ s ∧ w m k ≠ -s) ∧
        (∀ m1 m2, m1 ≠ m2 → ∀ k1 k2, w m1 k1 ≠ w m2 k2 ∧ w m1 k1 ≠ -(w m2 k2)) := by
  intro s hs hs0 hs_half
  suffices h : ∀ m : ℕ, m ≤ r →
      ∃ w : Fin m → Fin 3 → ZMod P.n,
        (∀ i k, w i k ∈ P.S) ∧
        (∀ i, w i 0 + w i 1 + w i 2 = s) ∧
        (∀ i k, w i k ≠ s ∧ w i k ≠ -s) ∧
        (∀ i1 i2, i1 ≠ i2 → ∀ k1 k2, w i1 k1 ≠ w i2 k2 ∧ w i1 k1 ≠ -(w i2 k2)) from
    h r le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨w, hwS, hwSum, hwNe, hwDisj⟩ := ih (by omega)
    let F : Finset (ZMod P.n) :=
      ({s, -s} : Finset (ZMod P.n)) ∪
        Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 => ({w i k, -(w i k)} : Finset (ZMod P.n))))
    have hF_card : F.card ≤ 6 * r + 2 := by
      have h1 := Finset.card_union_le ({s, -s} : Finset (ZMod P.n))
        (Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 => ({w i k, -(w i k)} : Finset (ZMod P.n)))))
      have hpair : ({s, -s} : Finset (ZMod P.n)).card ≤ 2 := Finset.card_le_two
      have hbi : (Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 =>
            ({w i k, -(w i k)} : Finset (ZMod P.n))))).card ≤ 6 * m := by
        calc
          _ ≤ ∑ i : Fin m, (Finset.univ.biUnion (fun k : Fin 3 =>
                ({w i k, -(w i k)} : Finset (ZMod P.n)))).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin m, 6 := by
                refine Finset.sum_le_sum fun i _ => ?_
                calc
                  _ ≤ ∑ k : Fin 3, ({w i k, -(w i k)} : Finset (ZMod P.n)).card :=
                        Finset.card_biUnion_le
                  _ ≤ ∑ _k : Fin 3, 2 := Finset.sum_le_sum fun k _ => Finset.card_le_two
                  _ = 6 := by simp
          _ = 6 * m := by simp [mul_comm]
      dsimp only [F]
      omega
    obtain ⟨s1, s2, s3, hs1S, hs2S, hs3S, hsum, hs1F, hs2F, hs3F⟩ :=
      P.exists_word_avoiding s hs hs0 hs_half F hF_card
    let row : Fin 3 → ZMod P.n := fun k =>
      if k.1 = 0 then s1 else if k.1 = 1 then s2 else s3
    have hrowS : ∀ k, row k ∈ P.S := by
      intro k; fin_cases k <;> simp [row, hs1S, hs2S, hs3S]
    have hrowF : ∀ k, row k ∉ F := by
      intro k; fin_cases k <;> simp [row, hs1F, hs2F, hs3F]
    let w' : Fin (m + 1) → Fin 3 → ZMod P.n := fun i =>
      if hi : i.1 < m then w ⟨i.1, hi⟩ else row
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · intro i k
      dsimp only [w']
      split_ifs with hi
      · exact hwS ⟨i.1, hi⟩ k
      · exact hrowS k
    · intro i
      dsimp only [w']
      split_ifs with hi
      · exact hwSum ⟨i.1, hi⟩
      · simpa [row] using hsum
    · intro i k
      dsimp only [w']
      split_ifs with hi
      · exact hwNe ⟨i.1, hi⟩ k
      · have hnot := hrowF k
        refine ⟨fun heq => hnot ?_, fun heq => hnot ?_⟩
        · exact Finset.mem_union_left _ (by simp [heq])
        · exact Finset.mem_union_left _ (by simp [heq])
    · intro i1 i2 hij k1 k2
      dsimp only [w']
      split_ifs with h1 h2 h3
      · exact hwDisj ⟨i1.1, h1⟩ ⟨i2.1, h2⟩
          (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))) k1 k2
      · have hnot := hrowF k2
        have hmem1 : w ⟨i1.1, h1⟩ k1 ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i1.1, h1⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, by simp⟩⟩)
        have hmem2 : -(w ⟨i1.1, h1⟩ k1) ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i1.1, h1⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, by simp⟩⟩)
        refine ⟨fun heq => hnot (heq ▸ hmem1), fun heq => hnot ?_⟩
        have : row k2 = -(w ⟨i1.1, h1⟩ k1) := by rw [heq, neg_neg]
        rwa [this]
      · have hnot := hrowF k1
        have hmem1 : w ⟨i2.1, h3⟩ k2 ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i2.1, h3⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k2, Finset.mem_univ _, by simp⟩⟩)
        have hmem2 : -(w ⟨i2.1, h3⟩ k2) ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i2.1, h3⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k2, Finset.mem_univ _, by simp⟩⟩)
        exact ⟨fun heq => hnot (heq ▸ hmem1), fun heq => hnot (heq ▸ hmem2)⟩
      · exact absurd (Fin.ext (by omega)) hij

end Params

/-- Main Theorem of Part B: For every `r ≥ 1`, there exists cyclic arithmetic data
satisfying all four conditions of Theorem 2.1 for `k = 4`. -/
theorem exists_cyclicData (r : ℕ) (hr : 1 ≤ r) : Nonempty (WS42Common.CyclicData r) := by
  obtain ⟨P⟩ := Params.exists_params r hr
  exact ⟨{
    t := P.t
    ht := P.ht
    n := P.n
    hn_pos := P.hn_pos
    hn_mod3 := P.hn_mod3
    hq_dvd := P.hn_dvd_q
    hq_lt := P.hq_lt_n
    a := P.aUnit
    a_distinct := P.a_distinct
    S := P.S
    S_symm := P.S_symm
    S_no_zero := P.S_no_zero
    S_no_inv := P.S_no_inv
    S_has_a := P.S_has_a
    cond_i := P.cond_i
    cond_ii := P.cond_ii
    cond_iii := P.cond_iii
    cond_iv := P.cond_iv
  }⟩

end WS42K4Arith
