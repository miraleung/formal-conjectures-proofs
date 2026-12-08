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

public import IntegralBoxUniqueness.Defs

@[expose] public section

namespace Arxiv.«2602.02349»

private def counterexampleN : ℕ := 136923922283544
private def counterexampleS : ℕ := 8006489190

private def counterexampleBox1 : SideTuple counterexampleN 3 :=
  ![⟨45243, by unfold counterexampleN; omega⟩,
    ⟨53406, by unfold counterexampleN; omega⟩,
    ⟨56668, by unfold counterexampleN; omega⟩]

private def counterexampleBox2 : SideTuple counterexampleN 3 :=
  ![⟨47058, by unfold counterexampleN; omega⟩,
    ⟨49356, by unfold counterexampleN; omega⟩,
    ⟨58953, by unfold counterexampleN; omega⟩]

private theorem halfSurfaceArea_three {n : ℕ} (d : SideTuple n 3) :
    halfSurfaceArea d =
      (d 0 : ℕ) * (d 1 : ℕ) + (d 0 : ℕ) * (d 2 : ℕ) + (d 1 : ℕ) * (d 2 : ℕ) := by
  unfold halfSurfaceArea
  rw [Fin.sum_univ_three]
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  ring

private theorem counterexampleBox1_admissible : IsAdmissible counterexampleBox1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [counterexampleBox1]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [counterexampleBox1]
  · rw [Fin.prod_univ_three]
    simp [counterexampleBox1, counterexampleN]

private theorem counterexampleBox2_admissible : IsAdmissible counterexampleBox2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [counterexampleBox2]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [counterexampleBox2]
  · rw [Fin.prod_univ_three]
    simp [counterexampleBox2, counterexampleN]

private theorem counterexampleBox1_halfSurfaceArea :
    halfSurfaceArea counterexampleBox1 = counterexampleS := by
  rw [halfSurfaceArea_three]
  simp [counterexampleBox1, counterexampleS]

private theorem counterexampleBox2_halfSurfaceArea :
    halfSurfaceArea counterexampleBox2 = counterexampleS := by
  rw [halfSurfaceArea_three]
  simp [counterexampleBox2, counterexampleS]

private theorem counterexampleBox1_ne_box2 : counterexampleBox1 ≠ counterexampleBox2 := by
  intro h
  have h0 : (counterexampleBox1 0 : ℕ) = (counterexampleBox2 0 : ℕ) :=
    congrArg (fun f => (f 0 : ℕ)) h
  norm_num [counterexampleBox1, counterexampleBox2] at h0

private def stepDivs (hi p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, sub => sub
  | e + 1, sub =>
    let rest := stepDivs hi p e sub
    let cur := (sub.map fun d => p ^ (e + 1) * d).filter fun x => Nat.ble x hi
    cur ++ rest

private def divsLe (hi : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => stepDivs hi p e (divsLe hi rest)

private theorem mem_stepDivs {hi p e k d : ℕ} {sub : List ℕ}
    (hke : k ≤ e) (hd : d ∈ sub) (hle : p ^ k * d ≤ hi) :
    p ^ k * d ∈ stepDivs hi p e sub := by
  induction e with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hke
    subst hk
    simpa [stepDivs] using hd
  | succ e ih =>
    simp only [stepDivs, List.mem_append, List.mem_filter, List.mem_map, Nat.ble_eq]
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact Or.inl ⟨⟨d, hd, rfl⟩, hle⟩
    · exact Or.inr (ih (Nat.lt_succ_iff.mp hlt))

private theorem mem_divsLe_of_dvd (hi : ℕ) :
    ∀ (fs : List (ℕ × ℕ)), (∀ pe ∈ fs, Nat.Prime pe.1) →
      ∀ {d : ℕ}, d ∣ (fs.map fun pe => pe.1 ^ pe.2).prod → d ≤ hi → d ∈ divsLe hi fs
  | [], _, d, hd, _ => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    simp [divsLe, hd]
  | (p, e) :: rest, hprime, d, hd, hle => by
    simp only [List.map_cons, List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    have hp : Nat.Prime p := hprime (p, e) (List.mem_cons_self ..)
    obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have hb_le : b ≤ hi := le_trans (Nat.le_mul_of_pos_left b hpk_pos) hle
    have hb_mem : b ∈ divsLe hi rest :=
      mem_divsLe_of_dvd hi rest (fun pe hpe => hprime pe (List.mem_cons_of_mem _ hpe)) hb hb_le
    exact mem_stepDivs hke hb_mem hle

private def factorsN : List (ℕ × ℕ) :=
  [(2, 3), (3, 5), (11, 1), (23, 1), (31, 1), (43, 1), (457, 2)]

private theorem factorsN_prod : (factorsN.map fun pe => pe.1 ^ pe.2).prod = counterexampleN := by
  norm_num [factorsN, counterexampleN]

private theorem factorsN_prime : ∀ pe ∈ factorsN, Nat.Prime pe.1 := by
  intro pe hpe
  simp only [factorsN, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkCandidateBoxes (cands : List ℕ) : Bool :=
  cands.all fun d₁ =>
    cands.all fun d₂ =>
      if Nat.ble d₁ d₂ && Nat.ble (d₁ * d₂ * d₂) counterexampleN &&
          Nat.beq (counterexampleN % (d₁ * d₂)) 0 then
        Nat.ble counterexampleS (d₁ * d₂ + (d₁ + d₂) * (counterexampleN / (d₁ * d₂)))
      else
        true

private def candDivs : List ℕ :=
  (divsLe 55122 factorsN).filter fun d => Nat.ble 45063 d

private theorem checkCandidateBoxes_true : checkCandidateBoxes candDivs = true := by
  decide

private theorem bernstein_lower_bound (x : ℤ) (hlo : 17102 ≤ x) (hhi : x ≤ 45062) :
    ((counterexampleS : ℤ) * x - (counterexampleN : ℤ)) ^ 2 <
      4 * (counterexampleN : ℤ) * x ^ 3 := by
  have hid :
      (27960 : ℤ) ^ 3 *
          (4 * (counterexampleN : ℤ) * x ^ 3 -
            ((counterexampleS : ℤ) * x - (counterexampleN : ℤ)) ^ 2) =
        2739555022693401083387753712 * (45062 - x) ^ 3 +
        21653963724560669259243371856 * (45062 - x) ^ 2 * (x - 17102) +
        6942878681476608200738452176 * (45062 - x) * (x - 17102) ^ 2 +
        32112297123827469970032 * (x - 17102) ^ 3 := by
    unfold counterexampleN counterexampleS
    ring
  have ha : 0 ≤ 45062 - x := by omega
  have hb : 0 ≤ x - 17102 := by omega
  have hpos :
      0 < 2739555022693401083387753712 * (45062 - x) ^ 3 +
          21653963724560669259243371856 * (45062 - x) ^ 2 * (x - 17102) +
          6942878681476608200738452176 * (45062 - x) * (x - 17102) ^ 2 +
          32112297123827469970032 * (x - 17102) ^ 3 := by
    by_cases h1 : x = 17102
    · subst h1; norm_num
    · have hb' : 0 < x - 17102 := by omega
      have t1 : 0 ≤ 2739555022693401083387753712 * (45062 - x) ^ 3 := by positivity
      have t2 : 0 ≤ 21653963724560669259243371856 * (45062 - x) ^ 2 * (x - 17102) := by positivity
      have t3 : 0 ≤ 6942878681476608200738452176 * (45062 - x) * (x - 17102) ^ 2 := by positivity
      have t4 : 0 < 32112297123827469970032 * (x - 17102) ^ 3 := by positivity
      linarith
  nlinarith

private theorem counterexampleS_le_halfSurfaceArea (e : SideTuple counterexampleN 3)
    (he : IsAdmissible e) : counterexampleS ≤ halfSurfaceArea e := by
  by_contra hlt
  push Not at hlt
  rcases he with ⟨hpos, hmono, hvol⟩
  rw [Fin.prod_univ_three] at hvol
  rw [halfSurfaceArea_three] at hlt
  set d₁ : ℕ := (e 0 : ℕ)
  set d₂ : ℕ := (e 1 : ℕ)
  set d₃ : ℕ := (e 2 : ℕ)
  have hd₁_pos : 0 < d₁ := hpos 0
  have hd₁₂ : d₁ ≤ d₂ := hmono (by decide : (0 : Fin 3) ≤ 1)
  have hd₂₃ : d₂ ≤ d₃ := hmono (by decide : (1 : Fin 3) ≤ 2)
  have hd₁_le_U : d₁ ≤ 51541 := by
    by_contra hgt
    have hge : 51542 ≤ d₁ := by omega
    have hcube : d₁ * d₁ * d₁ ≤ d₁ * d₂ * d₃ := by
      have h1 : d₁ * d₁ ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ hd₁₂
      have h2 : d₁ ≤ d₃ := le_trans hd₁₂ hd₂₃
      exact Nat.mul_le_mul h1 h2
    have hbig : counterexampleN < 51542 * 51542 * 51542 := by decide
    have hlow : 51542 * 51542 * 51542 ≤ d₁ * d₁ * d₁ :=
      Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
    omega
  have hd₁_ge_17102 : 17102 ≤ d₁ := by
    have h1 : counterexampleN ≤ d₁ * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃) := by
      calc counterexampleN = d₁ * (d₂ * d₃) := by rw [← hvol]; ring
        _ ≤ d₁ * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃) := Nat.mul_le_mul_left d₁ (Nat.le_add_left _ _)
    have h2 : d₁ * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃) ≤ d₁ * counterexampleS :=
      Nat.mul_le_mul_left d₁ (le_of_lt hlt)
    have h3 : counterexampleN ≤ d₁ * counterexampleS := le_trans h1 h2
    unfold counterexampleN counterexampleS at h3
    omega
  have hd₁_ge_L : 45063 ≤ d₁ := by
    by_contra hltL
    have hd₁_le_45062 : d₁ ≤ 45062 := by omega
    have hbern := bernstein_lower_bound (d₁ : ℤ) (by omega) (by omega)
    have hvolZ : (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) = (counterexampleN : ℤ) := by exact_mod_cast hvol
    have hltZ : (d₁ : ℤ) * d₂ + d₁ * d₃ + d₂ * d₃ ≤ (counterexampleS : ℤ) := by
      exact_mod_cast le_of_lt hlt
    have hsum : (d₁ : ℤ) ^ 2 * ((d₂ : ℤ) + d₃) ≤ (counterexampleS : ℤ) * d₁ - counterexampleN := by
      have hmul : (d₁ : ℤ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃) ≤ (d₁ : ℤ) * counterexampleS :=
        mul_le_mul_of_nonneg_left hltZ (by omega)
      nlinarith
    have hsq1 :
        ((d₁ : ℤ) ^ 2 * ((d₂ : ℤ) + d₃)) ^ 2 ≤
          ((counterexampleS : ℤ) * d₁ - counterexampleN) ^ 2 := by
      have hnn : 0 ≤ (d₁ : ℤ) ^ 2 * ((d₂ : ℤ) + d₃) := by positivity
      nlinarith
    have hamgm : 4 * (d₂ : ℤ) * d₃ ≤ ((d₂ : ℤ) + d₃) ^ 2 := by
      nlinarith [sq_nonneg ((d₂ : ℤ) - d₃)]
    have hsq2 : 4 * (counterexampleN : ℤ) * (d₁ : ℤ) ^ 3 ≤ ((d₁ : ℤ) ^ 2 * ((d₂ : ℤ) + d₃)) ^ 2 := by
      have hnn : 0 ≤ (d₁ : ℤ) ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_left hamgm hnn
      nlinarith [hvolZ]
    linarith
  have hd₂_le_55122 : d₂ ≤ 55122 := by
    by_contra hgt
    have hge : 55123 ≤ d₂ := by omega
    have hprod : 45063 * (55123 * 55123) ≤ d₁ * (d₂ * d₃) := by
      have hsq : 55123 * 55123 ≤ d₂ * d₃ := Nat.mul_le_mul hge (le_trans hge hd₂₃)
      exact Nat.mul_le_mul hd₁_ge_L hsq
    have hbig : counterexampleN < 45063 * (55123 * 55123) := by decide
    have hvol' : d₁ * (d₂ * d₃) = counterexampleN := by rw [← hvol]; ring
    omega
  have hd₁_dvd : d₁ ∣ counterexampleN := ⟨d₂ * d₃, by rw [← hvol]; ring⟩
  have hd₂_dvd : d₂ ∣ counterexampleN := ⟨d₁ * d₃, by rw [← hvol]; ring⟩
  have hd₁_mem : d₁ ∈ candDivs := by
    simp only [candDivs, List.mem_filter, Nat.ble_eq]
    exact ⟨mem_divsLe_of_dvd 55122 factorsN factorsN_prime (by rwa [factorsN_prod]) (by omega),
      hd₁_ge_L⟩
  have hd₂_mem : d₂ ∈ candDivs := by
    simp only [candDivs, List.mem_filter, Nat.ble_eq]
    exact ⟨mem_divsLe_of_dvd 55122 factorsN factorsN_prime (by rwa [factorsN_prod]) hd₂_le_55122,
      le_trans hd₁_ge_L hd₁₂⟩
  have hcheck := checkCandidateBoxes_true
  simp only [checkCandidateBoxes, List.all_eq_true] at hcheck
  have hbox := hcheck d₁ hd₁_mem d₂ hd₂_mem
  have hcond1 : d₁ * d₂ * d₂ ≤ counterexampleN := by
    rw [← hvol]
    exact Nat.mul_le_mul_left (d₁ * d₂) hd₂₃
  have hcond2 : counterexampleN % (d₁ * d₂) = 0 := by
    rw [← hvol]
    exact Nat.mul_mod_right (d₁ * d₂) d₃
  have hdiv : counterexampleN / (d₁ * d₂) = d₃ := by
    rw [← hvol]
    exact Nat.mul_div_cancel_left d₃ (Nat.mul_pos hd₁_pos (lt_of_lt_of_le hd₁_pos hd₁₂))
  have hb1 : Nat.ble d₁ d₂ = true := Nat.ble_eq.mpr hd₁₂
  have hb2 : Nat.ble (d₁ * d₂ * d₂) counterexampleN = true := Nat.ble_eq.mpr hcond1
  have hb3 : Nat.beq (counterexampleN % (d₁ * d₂)) 0 = true := by
    rw [hcond2]; rfl
  simp only [hb1, hb2, hb3, Bool.and_self, ↓reduceIte, Nat.ble_eq, hdiv] at hbox
  have heq : d₁ * d₂ + (d₁ + d₂) * d₃ = d₁ * d₂ + d₁ * d₃ + d₂ * d₃ := by ring
  omega

private theorem counterexampleBox1_minimizer : IsMinimizer counterexampleBox1 :=
  ⟨counterexampleBox1_admissible, fun e he => by
    rw [counterexampleBox1_halfSurfaceArea]
    exact counterexampleS_le_halfSurfaceArea e he⟩

private theorem counterexampleBox2_minimizer : IsMinimizer counterexampleBox2 :=
  ⟨counterexampleBox2_admissible, fun e he => by
    rw [counterexampleBox2_halfSurfaceArea]
    exact counterexampleS_le_halfSurfaceArea e he⟩

theorem minimum_surface_box_unique_disproof :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  intro h
  obtain ⟨d, _, hd_uniq⟩ := h counterexampleN (by decide) 3 (by decide)
  exact counterexampleBox1_ne_box2
    ((hd_uniq counterexampleBox1 counterexampleBox1_minimizer).trans
      (hd_uniq counterexampleBox2 counterexampleBox2_minimizer).symm)

end Arxiv.«2602.02349»
