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

public import Green15.Defs
public import Mathlib

/-!
# Proof of Green's Open Problem 15

Proves `Green15.green_15` following Kohlmeyer and Kruer (2026) via a 4-uniform
6-letter substitution with base-3 endpoint tags and a finite-state descent invariant.
-/

section APLemmas

variable {α : Type*} [AddCommMonoid α]

namespace Set.IsAPOfLengthWith

variable {s : Set α} {l : ℕ∞} {a d : α}

private theorem card (h : s.IsAPOfLengthWith l a d) : ENat.card s = l := h.1

@[simp]
private theorem one : s.IsAPOfLengthWith 1 a d ↔ s = {a} := by simp +contextual [IsAPOfLengthWith]

end Set.IsAPOfLengthWith

namespace Set.IsAPOfLength

open Set.IsAPOfLengthWith

variable {s : Set α} {l : ℕ∞}

private theorem card (h : s.IsAPOfLength l) : ENat.card s = l := h.choose_spec.choose_spec.1

@[simp]
private theorem one : s.IsAPOfLength 1 ↔ ∃ a, s = {a} := by simp [IsAPOfLength]

private theorem congr {s : Set α} {l₁ l₂ : ℕ∞}
    (h₁ : s.IsAPOfLength l₁) (h₂ : s.IsAPOfLength l₂) :
    l₁ = l₂ := by
  rw [← h₁.card, h₂.card]

end Set.IsAPOfLength

end APLemmas

namespace Green15

private inductive Letter
  | la | lb | lc | ld | le | lf
  deriving DecidableEq

private inductive AIdx
  | neg | zero | pos
  deriving DecidableEq

private def AIdx.toNat : AIdx → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

private def AIdx.toInt : AIdx → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

private def sub (l : Letter) (r : Fin 4) : Letter :=
  match l, r with
  | .la, 0 => .la | .la, 1 => .lc | .la, 2 => .la | .la, 3 => .lb
  | .lb, 0 => .la | .lb, 1 => .le | .lb, 2 => .la | .lb, 3 => .lb
  | .lc, 0 => .la | .lc, 1 => .lc | .lc, 2 => .lf | .lc, 3 => .lb
  | .ld, 0 => .lf | .ld, 1 => .le | .ld, 2 => .la | .ld, 3 => .ld
  | .le, 0 => .lf | .le, 1 => .lc | .le, 2 => .lf | .le, 3 => .ld
  | .lf, 0 => .lf | .lf, 1 => .le | .lf, 2 => .lf | .lf, 3 => .ld

private def weight : Letter → ℤ
  | .la => 0 | .lb => 1 | .lc => 2 | .ld => 4 | .le => 5 | .lf => 6

private def tag : Letter → ℤ
  | .la => 0 | .lb => 1 | .lc => 3 | .ld => 4 | .le => 9 | .lf => 10

private def bShift (l : Letter) (r : Fin 4) : ℕ :=
  match l, r with
  | .la, 0 => 7  | .la, 1 => 4  | .la, 2 => 3  | .la, 3 => 0
  | .lb, 0 => 7  | .lb, 1 => 4  | .lb, 2 => 6  | .lb, 3 => 3
  | .lc, 0 => 7  | .lc, 1 => 4  | .lc, 2 => 3  | .lc, 3 => 6
  | .ld, 0 => 7  | .ld, 1 => 10 | .ld, 2 => 12 | .ld, 3 => 9
  | .le, 0 => 7  | .le, 1 => 10 | .le, 2 => 9  | .le, 3 => 12
  | .lf, 0 => 7  | .lf, 1 => 10 | .lf, 2 => 12 | .lf, 3 => 15

private def corrB (l : Letter) (r : Fin 4) : ℤ :=
  (bShift l r : ℤ) - 7

private def letter (n : ℕ) : Letter :=
  if h : n = 0 then .lf
  else sub (letter (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private def height (n : ℕ) : ℤ :=
  if h : n = 0 then 0
  else 3 * height (n / 4) + corrB (letter (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private def seqF (n : ℕ) : ℤ :=
  21 * (height n + 3 * (n : ℤ)) + tag (letter n) - 10

private lemma letter_zero : letter 0 = .lf := by
  rw [letter]; simp

private lemma height_zero : height 0 = 0 := by
  rw [height]; simp

private lemma letter_step (n : ℕ) (r : Fin 4) :
    letter (4 * n + r.val) = sub (letter n) r := by
  by_cases h : 4 * n + r.val = 0
  · have hn : n = 0 := by omega
    have hr : r = 0 := Fin.ext (by omega)
    subst hn hr
    simp [letter_zero, sub]
  · rw [letter, dif_neg h]
    have hdiv : (4 * n + r.val) / 4 = n := by omega
    have hmod : (4 * n + r.val) % 4 = r.val := by omega
    have hfin : (⟨(4 * n + r.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
      Fin.ext hmod
    rw [hdiv, hfin]

private lemma height_step (n : ℕ) (r : Fin 4) :
    height (4 * n + r.val) = 3 * height n + corrB (letter n) r := by
  by_cases h : 4 * n + r.val = 0
  · have hn : n = 0 := by omega
    have hr : r = 0 := Fin.ext (by omega)
    subst hn hr
    simp [height_zero, letter_zero, corrB, bShift]
  · rw [height, dif_neg h]
    have hdiv : (4 * n + r.val) / 4 = n := by omega
    have hmod : (4 * n + r.val) % 4 = r.val := by omega
    have hfin : (⟨(4 * n + r.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
      Fin.ext hmod
    rw [hdiv, hfin]

private lemma letter_div_mod (n : ℕ) :
    letter n = sub (letter (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩ := by
  simpa [Nat.div_add_mod] using letter_step (n / 4) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private lemma height_div_mod (n : ℕ) :
    height n = 3 * height (n / 4) +
      corrB (letter (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩ := by
  simpa [Nat.div_add_mod] using height_step (n / 4) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private lemma corrB_diff (l : Letter) (r : Fin 4) (hr : r.val < 3) :
    corrB l ⟨r.val + 1, by omega⟩ - corrB l r = weight (sub l r) - 3 := by
  fin_cases r
  · cases l <;> rfl
  · cases l <;> rfl
  · cases l <;> rfl
  · exact absurd hr (by decide)

private lemma corrB_wrap (l : Letter) :
    3 * (weight l - 3) - corrB l 3 = weight (sub l 3) - 3 := by
  cases l <;> decide

private lemma corrB_zero (l : Letter) : corrB l 0 = 0 := by
  cases l <;> rfl

private lemma height_succ (n : ℕ) :
    height (n + 1) - height n = weight (letter n) - 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let r : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
    have hr_val : r.val = n % 4 := rfl
    have hgn : height n = 3 * height (n / 4) + corrB (letter (n / 4)) r := height_div_mod n
    have hun : letter n = sub (letter (n / 4)) r := letter_div_mod n
    by_cases hr : r.val < 3
    · have hn1 : n + 1 = 4 * (n / 4) + (⟨r.val + 1, by omega⟩ : Fin 4).val := by
        dsimp; omega
      have hgn1 : height (n + 1) =
          3 * height (n / 4) + corrB (letter (n / 4)) ⟨r.val + 1, by omega⟩ := by
        rw [hn1, height_step]
      have hd := corrB_diff (letter (n / 4)) r hr
      rw [hgn1, hgn, hun]
      omega
    · have hr3 : r = 3 := Fin.ext (by omega)
      have hn1 : n + 1 = 4 * (n / 4 + 1) + (0 : Fin 4).val := by
        simp only [Fin.val_zero]; omega
      have hgn1 : height (n + 1) = 3 * height (n / 4 + 1) := by
        rw [hn1, height_step, corrB_zero, add_zero]
      have hmn : n / 4 < n := by omega
      have ihm := ih (n / 4) hmn
      have hw := corrB_wrap (letter (n / 4))
      rw [hr3] at hgn hun
      rw [hgn1, hgn, hun]
      omega

private lemma seqF_succ (n : ℕ) :
    seqF (n + 1) - seqF n =
      21 * weight (letter n) + tag (letter (n + 1)) - tag (letter n) := by
  have hh := height_succ n
  simp only [seqF]
  push_cast
  omega

private def isEvenLetter : Letter → Bool
  | .la | .lf => true
  | _ => false

private lemma isEvenLetter_sub (l : Letter) (r : Fin 4) :
    isEvenLetter (sub l r) = decide (r.val % 2 = 0) := by
  cases l <;> fin_cases r <;> rfl

private lemma letter_parity (n : ℕ) :
    isEvenLetter (letter n) = decide (n % 2 = 0) := by
  rw [letter_div_mod n, isEvenLetter_sub]
  have hmod : (n % 4) % 2 = n % 2 := by omega
  simp [hmod]

private lemma pair_step_bound (a b : Letter)
    (hpar : isEvenLetter a ≠ isEvenLetter b) :
    1 ≤ 21 * weight a + tag b - tag a ∧ 21 * weight a + tag b - tag a ≤ 125 := by
  cases a <;> cases b <;> simp_all [isEvenLetter, weight, tag]

private lemma seqF_succ_bounds (n : ℕ) :
    1 ≤ seqF (n + 1) - seqF n ∧ seqF (n + 1) - seqF n ≤ 125 := by
  rw [seqF_succ]
  apply pair_step_bound
  rw [letter_parity, letter_parity]
  have h : n % 2 = 0 ↔ (n + 1) % 2 ≠ 0 := by omega
  cases h0 : decide (n % 2 = 0) <;> cases h1 : decide ((n + 1) % 2 = 0) <;>
    simp_all

private lemma seqF_sub_le (m n : ℕ) (hmn : m ≤ n) :
    0 ≤ seqF n - seqF m ∧ seqF n - seqF m ≤ 125 * ((n : ℤ) - m) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    omega
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have ⟨h1, h2⟩ := ih hmk
      have ⟨s1, s2⟩ := seqF_succ_bounds k
      push_cast
      omega
    · have hm : m = k + 1 := by omega
      subst hm
      omega

private lemma seqF_lipschitz : LipschitzWith 125 seqF := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro m n
  rw [Int.dist_eq, Nat.dist_eq]
  rcases le_total m n with hmn | hnm
  · have ⟨h1, h2⟩ := seqF_sub_le m n hmn
    have h1r : (0 : ℝ) ≤ (seqF n : ℝ) - (seqF m : ℝ) := by exact_mod_cast h1
    have h2r : (seqF n : ℝ) - (seqF m : ℝ) ≤ 125 * ((n : ℝ) - (m : ℝ)) := by
      exact_mod_cast h2
    have hmnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    rw [abs_sub_comm (seqF m : ℝ), abs_of_nonneg h1r, abs_sub_comm (m : ℝ),
      abs_of_nonneg (sub_nonneg.mpr hmnr)]
    simpa using h2r
  · have ⟨h1, h2⟩ := seqF_sub_le n m hnm
    have h1r : (0 : ℝ) ≤ (seqF m : ℝ) - (seqF n : ℝ) := by exact_mod_cast h1
    have h2r : (seqF m : ℝ) - (seqF n : ℝ) ≤ 125 * ((m : ℝ) - (n : ℝ)) := by
      exact_mod_cast h2
    have hnmr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    rw [abs_of_nonneg h1r, abs_of_nonneg (sub_nonneg.mpr hnmr)]
    simpa using h2r

private lemma tag_ap_free (a b c : Letter) (h : tag a - 2 * tag b + tag c = 0) :
    a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [tag]

private lemma tag_bounds (l : Letter) : 0 ≤ tag l ∧ tag l ≤ 10 := by
  cases l <;> decide

private lemma endpoint_separation {i j k : ℕ}
    (hidx : (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0)
    (hval : seqF i - 2 * seqF j + seqF k = 0) :
    height i - 2 * height j + height k = 0 ∧
      letter i = letter j ∧ letter j = letter k := by
  have hi := tag_bounds (letter i)
  have hj := tag_bounds (letter j)
  have hk := tag_bounds (letter k)
  simp only [seqF] at hval
  have htag : tag (letter i) - 2 * tag (letter j) + tag (letter k) = 0 := by omega
  have hht : height i - 2 * height j + height k = 0 := by omega
  exact ⟨hht, tag_ap_free _ _ _ htag⟩

private def maskA (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .zero => 2147450879 | .la, .lb, .neg => 920350134
  | .la, .lb, .pos => 1533916891 | .la, .lc, .neg => 920350134
  | .la, .lc, .pos => 1840700269 | .la, .ld, .neg => 920350134
  | .la, .ld, .pos => 1533916891 | .la, .le, .neg => 920350134
  | .la, .le, .pos => 1840700269 | .la, .lf, .zero => 2147483647
  | .lb, .la, .zero => 306783378 | .lb, .lb, .neg => 1227133513
  | .lb, .lb, .pos => 306783378 | .lb, .lc, .neg => 613566756
  | .lb, .lc, .pos => 306783378 | .lb, .ld, .neg => 1227133513
  | .lb, .ld, .pos => 306783378 | .lb, .le, .neg => 613566756
  | .lb, .le, .pos => 306783378 | .lb, .lf, .zero => 306783378
  | .lc, .la, .zero => 613566756 | .lc, .lb, .neg => 306783378
  | .lc, .lb, .pos => 613566756 | .lc, .lc, .neg => 1227133513
  | .lc, .lc, .pos => 613566756 | .lc, .ld, .neg => 306783378
  | .lc, .ld, .pos => 613566756 | .lc, .le, .neg => 1227133513
  | .lc, .le, .pos => 613566756 | .lc, .lf, .zero => 613566756
  | .ld, .la, .zero => 306783378 | .ld, .lb, .neg => 1227133513
  | .ld, .lb, .pos => 306783378 | .ld, .lc, .neg => 613566756
  | .ld, .lc, .pos => 306783378 | .ld, .ld, .neg => 1227133513
  | .ld, .ld, .pos => 306783378 | .ld, .le, .neg => 613566756
  | .ld, .le, .pos => 306783378 | .ld, .lf, .zero => 306783378
  | .le, .la, .zero => 613566756 | .le, .lb, .neg => 306783378
  | .le, .lb, .pos => 613566756 | .le, .lc, .neg => 1227133513
  | .le, .lc, .pos => 613566756 | .le, .ld, .neg => 306783378
  | .le, .ld, .pos => 613566756 | .le, .le, .neg => 1227133513
  | .le, .le, .pos => 613566756 | .le, .lf, .zero => 613566756
  | .lf, .la, .zero => 2147483647 | .lf, .lb, .neg => 920350134
  | .lf, .lb, .pos => 1533916891 | .lf, .lc, .neg => 920350134
  | .lf, .lc, .pos => 1840700269 | .lf, .ld, .neg => 920350134
  | .lf, .ld, .pos => 1533916891 | .lf, .le, .neg => 920350134
  | .lf, .le, .pos => 1840700269 | .lf, .lf, .zero => 2147483647
  | _, _, _ => 0

private def maskB (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .neg => 920350134 | .la, .la, .pos => 1533916891
  | .la, .lc, .zero => 920350134 | .la, .le, .zero => 920350134
  | .la, .lf, .neg => 920350134 | .la, .lf, .pos => 1533916891
  | .lb, .la, .neg => 1227133513 | .lb, .la, .pos => 306783378
  | .lb, .lb, .zero => 1227100745 | .lb, .ld, .zero => 1227133513
  | .lb, .lf, .neg => 1227133513 | .lb, .lf, .pos => 306783378
  | .lc, .la, .neg => 306783378 | .lc, .la, .pos => 613566756
  | .lc, .lb, .zero => 306783378 | .lc, .ld, .zero => 306783378
  | .lc, .lf, .neg => 306783378 | .lc, .lf, .pos => 613566756
  | .ld, .la, .neg => 1227133513 | .ld, .la, .pos => 306783378
  | .ld, .lb, .zero => 1227133513 | .ld, .ld, .zero => 1227133513
  | .ld, .lf, .neg => 1227133513 | .ld, .lf, .pos => 306783378
  | .le, .la, .neg => 306783378 | .le, .la, .pos => 613566756
  | .le, .lb, .zero => 306783378 | .le, .ld, .zero => 306783378
  | .le, .lf, .neg => 306783378 | .le, .lf, .pos => 613566756
  | .lf, .la, .neg => 920350134 | .lf, .la, .pos => 1533916891
  | .lf, .lc, .zero => 920350134 | .lf, .le, .zero => 920350134
  | .lf, .lf, .neg => 920350134 | .lf, .lf, .pos => 1533916891
  | _, _, _ => 0

private def maskC (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .neg => 920350134 | .la, .la, .pos => 1840700269
  | .la, .lb, .zero => 920350134 | .la, .ld, .zero => 920350134
  | .la, .lf, .neg => 920350134 | .la, .lf, .pos => 1840700269
  | .lb, .la, .neg => 613566756 | .lb, .la, .pos => 306783378
  | .lb, .lc, .zero => 613566756 | .lb, .le, .zero => 613566756
  | .lb, .lf, .neg => 613566756 | .lb, .lf, .pos => 306783378
  | .lc, .la, .neg => 1227133513 | .lc, .la, .pos => 613566756
  | .lc, .lc, .zero => 1227100745 | .lc, .le, .zero => 1227133513
  | .lc, .lf, .neg => 1227133513 | .lc, .lf, .pos => 613566756
  | .ld, .la, .neg => 613566756 | .ld, .la, .pos => 306783378
  | .ld, .lc, .zero => 613566756 | .ld, .le, .zero => 613566756
  | .ld, .lf, .neg => 613566756 | .ld, .lf, .pos => 306783378
  | .le, .la, .neg => 1227133513 | .le, .la, .pos => 613566756
  | .le, .lc, .zero => 1227133513 | .le, .le, .zero => 1227133513
  | .le, .lf, .neg => 1227133513 | .le, .lf, .pos => 613566756
  | .lf, .la, .neg => 920350134 | .lf, .la, .pos => 1840700269
  | .lf, .lb, .zero => 920350134 | .lf, .ld, .zero => 920350134
  | .lf, .lf, .neg => 920350134 | .lf, .lf, .pos => 1840700269
  | _, _, _ => 0

private def maskD (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .neg => 920350134 | .la, .la, .pos => 1533916891
  | .la, .lc, .zero => 920350134 | .la, .le, .zero => 920350134
  | .la, .lf, .neg => 920350134 | .la, .lf, .pos => 1533916891
  | .lb, .la, .neg => 1227133513 | .lb, .la, .pos => 306783378
  | .lb, .lb, .zero => 1227133513 | .lb, .ld, .zero => 1227133513
  | .lb, .lf, .neg => 1227133513 | .lb, .lf, .pos => 306783378
  | .lc, .la, .neg => 306783378 | .lc, .la, .pos => 613566756
  | .lc, .lb, .zero => 306783378 | .lc, .ld, .zero => 306783378
  | .lc, .lf, .neg => 306783378 | .lc, .lf, .pos => 613566756
  | .ld, .la, .neg => 1227133513 | .ld, .la, .pos => 306783378
  | .ld, .lb, .zero => 1227133513 | .ld, .ld, .zero => 1227100745
  | .ld, .lf, .neg => 1227133513 | .ld, .lf, .pos => 306783378
  | .le, .la, .neg => 306783378 | .le, .la, .pos => 613566756
  | .le, .lb, .zero => 306783378 | .le, .ld, .zero => 306783378
  | .le, .lf, .neg => 306783378 | .le, .lf, .pos => 613566756
  | .lf, .la, .neg => 920350134 | .lf, .la, .pos => 1533916891
  | .lf, .lc, .zero => 920350134 | .lf, .le, .zero => 920350134
  | .lf, .lf, .neg => 920350134 | .lf, .lf, .pos => 1533916891
  | _, _, _ => 0

private def maskE (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .neg => 920350134 | .la, .la, .pos => 1840700269
  | .la, .lb, .zero => 920350134 | .la, .ld, .zero => 920350134
  | .la, .lf, .neg => 920350134 | .la, .lf, .pos => 1840700269
  | .lb, .la, .neg => 613566756 | .lb, .la, .pos => 306783378
  | .lb, .lc, .zero => 613566756 | .lb, .le, .zero => 613566756
  | .lb, .lf, .neg => 613566756 | .lb, .lf, .pos => 306783378
  | .lc, .la, .neg => 1227133513 | .lc, .la, .pos => 613566756
  | .lc, .lc, .zero => 1227133513 | .lc, .le, .zero => 1227133513
  | .lc, .lf, .neg => 1227133513 | .lc, .lf, .pos => 613566756
  | .ld, .la, .neg => 613566756 | .ld, .la, .pos => 306783378
  | .ld, .lc, .zero => 613566756 | .ld, .le, .zero => 613566756
  | .ld, .lf, .neg => 613566756 | .ld, .lf, .pos => 306783378
  | .le, .la, .neg => 1227133513 | .le, .la, .pos => 613566756
  | .le, .lc, .zero => 1227133513 | .le, .le, .zero => 1227100745
  | .le, .lf, .neg => 1227133513 | .le, .lf, .pos => 613566756
  | .lf, .la, .neg => 920350134 | .lf, .la, .pos => 1840700269
  | .lf, .lb, .zero => 920350134 | .lf, .ld, .zero => 920350134
  | .lf, .lf, .neg => 920350134 | .lf, .lf, .pos => 1840700269
  | _, _, _ => 0

private def maskF (b c : Letter) (aIdx : AIdx) : ℕ :=
  match b, c, aIdx with
  | .la, .la, .zero => 2147483647 | .la, .lb, .neg => 920350134
  | .la, .lb, .pos => 1533916891 | .la, .lc, .neg => 920350134
  | .la, .lc, .pos => 1840700269 | .la, .ld, .neg => 920350134
  | .la, .ld, .pos => 1533916891 | .la, .le, .neg => 920350134
  | .la, .le, .pos => 1840700269 | .la, .lf, .zero => 2147483647
  | .lb, .la, .zero => 306783378 | .lb, .lb, .neg => 1227133513
  | .lb, .lb, .pos => 306783378 | .lb, .lc, .neg => 613566756
  | .lb, .lc, .pos => 306783378 | .lb, .ld, .neg => 1227133513
  | .lb, .ld, .pos => 306783378 | .lb, .le, .neg => 613566756
  | .lb, .le, .pos => 306783378 | .lb, .lf, .zero => 306783378
  | .lc, .la, .zero => 613566756 | .lc, .lb, .neg => 306783378
  | .lc, .lb, .pos => 613566756 | .lc, .lc, .neg => 1227133513
  | .lc, .lc, .pos => 613566756 | .lc, .ld, .neg => 306783378
  | .lc, .ld, .pos => 613566756 | .lc, .le, .neg => 1227133513
  | .lc, .le, .pos => 613566756 | .lc, .lf, .zero => 613566756
  | .ld, .la, .zero => 306783378 | .ld, .lb, .neg => 1227133513
  | .ld, .lb, .pos => 306783378 | .ld, .lc, .neg => 613566756
  | .ld, .lc, .pos => 306783378 | .ld, .ld, .neg => 1227133513
  | .ld, .ld, .pos => 306783378 | .ld, .le, .neg => 613566756
  | .ld, .le, .pos => 306783378 | .ld, .lf, .zero => 306783378
  | .le, .la, .zero => 613566756 | .le, .lb, .neg => 306783378
  | .le, .lb, .pos => 613566756 | .le, .lc, .neg => 1227133513
  | .le, .lc, .pos => 613566756 | .le, .ld, .neg => 306783378
  | .le, .ld, .pos => 613566756 | .le, .le, .neg => 1227133513
  | .le, .le, .pos => 613566756 | .le, .lf, .zero => 613566756
  | .lf, .la, .zero => 2147483647 | .lf, .lb, .neg => 920350134
  | .lf, .lb, .pos => 1533916891 | .lf, .lc, .neg => 920350134
  | .lf, .lc, .pos => 1840700269 | .lf, .ld, .neg => 920350134
  | .lf, .ld, .pos => 1533916891 | .lf, .le, .neg => 920350134
  | .lf, .le, .pos => 1840700269 | .lf, .lf, .zero => 2147450879
  | _, _, _ => 0

private def stateMask (a b c : Letter) (aIdx : AIdx) : ℕ :=
  match a with
  | .la => maskA b c aIdx | .lb => maskB b c aIdx | .lc => maskC b c aIdx
  | .ld => maskD b c aIdx | .le => maskE b c aIdx | .lf => maskF b c aIdx

private def allLetter (p : Letter → Bool) : Bool :=
  p .la && p .lb && p .lc && p .ld && p .le && p .lf

private def allAIdx (p : AIdx → Bool) : Bool :=
  p .neg && p .zero && p .pos

private def allDigit (p : Fin 4 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private def allRange (lo len : ℕ) (p : ℕ → Bool) : Bool :=
  match len with
  | 0 => true
  | n + 1 => p lo && allRange (lo + 1) n p

private def nextAIdx (aIdx : AIdx) (x y z : Fin 4) : Option AIdx :=
  let lhs := 4 * aIdx.toNat + x.val + z.val + 1
  let rhs := 2 * y.val + 4
  if lhs < rhs then none
  else match lhs - rhs with
    | 0 => some .neg
    | 1 => some .zero
    | 2 => some .pos
    | _ => none

private def deltaB (a b c : Letter) (x y z : Fin 4) : ℕ :=
  30 + 2 * bShift b y - (bShift a x + bShift c z)

private def checkRow (a b c : Letter) (aIdx : AIdx) : Bool :=
  let m := stateMask a b c aIdx
  if m == 0 then true
  else allDigit fun x => allDigit fun y => allDigit fun z =>
    match nextAIdx aIdx x y z with
    | none => true
    | some aIdx' =>
      let m' := stateMask (sub a x) (sub b y) (sub c z) aIdx'
      let delta := deltaB a b c x y z
      let dLo := (delta + 2) / 3
      let dHi := min 30 ((delta + 30) / 3)
      allRange dLo (dHi + 1 - dLo) fun d =>
        !(Nat.testBit m d) || Nat.testBit m' (3 * d - delta)

private def checkLetterTrue (a : Letter) : Bool :=
  allLetter fun b => allLetter fun c => allAIdx fun aIdx => checkRow a b c aIdx

private def checkFalseBranch : Bool :=
  allLetter fun a => allDigit fun x => allDigit fun y => allDigit fun z =>
    if x == y && y == z then true
    else match nextAIdx .zero x y z with
      | none => true
      | some aIdx' =>
        let delta := deltaB a a a x y z
        if delta ≤ 45 && 45 ≤ delta + 30 then
          Nat.testBit (stateMask (sub a x) (sub a y) (sub a z) aIdx') (45 - delta)
        else true

private lemma allLetter_of_true {p : Letter → Bool} (h : allLetter p = true) (x : Letter) :
    p x = true := by
  cases x <;> simp_all [allLetter]

private lemma allAIdx_of_true {p : AIdx → Bool} (h : allAIdx p = true) (x : AIdx) :
    p x = true := by
  cases x <;> simp_all [allAIdx]

private lemma allDigit_of_true {p : Fin 4 → Bool} (h : allDigit p = true) (x : Fin 4) :
    p x = true := by
  fin_cases x <;> simp_all [allDigit]

private lemma allRange_of_true {lo len : ℕ} {p : ℕ → Bool}
    (h : allRange lo len p = true) {d : ℕ} (hlo : lo ≤ d) (hhi : d < lo + len) :
    p d = true := by
  induction len generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hd : d = lo
    · subst hd; exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma bShift_le_15 (l : Letter) (r : Fin 4) : bShift l r ≤ 15 := by
  cases l <;> fin_cases r <;> decide

private lemma nextAIdx_eq_some {aIdx aIdx' : AIdx} {x y z : Fin 4}
    (h : 4 * aIdx.toInt + (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ) = aIdx'.toInt) :
    nextAIdx aIdx x y z = some aIdx' := by
  have hge : ¬(4 * aIdx.toNat + x.val + z.val + 1 < 2 * y.val + 4) := by
    cases aIdx <;> cases aIdx' <;> simp only [AIdx.toInt, AIdx.toNat] at h ⊢ <;> omega
  have hsub : 4 * aIdx.toNat + x.val + z.val + 1 - (2 * y.val + 4) = aIdx'.toNat := by
    cases aIdx <;> cases aIdx' <;> simp only [AIdx.toInt, AIdx.toNat] at h ⊢ <;> omega
  simp only [nextAIdx, hge, ↓reduceIte, hsub]
  cases aIdx' <;> rfl

private lemma aIdx_of_int_bounds {A : ℤ} (h1 : -1 ≤ A) (h2 : A ≤ 1) :
    ∃ aIdx : AIdx, A = aIdx.toInt := by
  have h : A = -1 ∨ A = 0 ∨ A = 1 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨.neg, rfl⟩
  · exact ⟨.zero, rfl⟩
  · exact ⟨.pos, rfl⟩

private lemma checkFalse_ok : checkFalseBranch = true := by
  decide +kernel

private lemma checkTrue_a : checkLetterTrue .la = true := by
  decide +kernel

private lemma checkTrue_b : checkLetterTrue .lb = true := by
  decide +kernel

private lemma checkTrue_c : checkLetterTrue .lc = true := by
  decide +kernel

private lemma checkTrue_d : checkLetterTrue .ld = true := by
  decide +kernel

private lemma checkTrue_e : checkLetterTrue .le = true := by
  decide +kernel

private lemma checkTrue_f : checkLetterTrue .lf = true := by
  decide +kernel

private lemma checkTrue_all (a : Letter) : checkLetterTrue a = true := by
  cases a
  · exact checkTrue_a
  · exact checkTrue_b
  · exact checkTrue_c
  · exact checkTrue_d
  · exact checkTrue_e
  · exact checkTrue_f

private lemma forbidden_bit_false (a : Letter) :
    Nat.testBit (stateMask a a a .zero) 15 = false := by
  cases a <;> decide

private def inR (a b c : Letter) (A D : ℤ) (eta : Bool) : Prop :=
  if eta then
    ∃ aIdx : AIdx, A = aIdx.toInt ∧ -15 ≤ D ∧ D ≤ 15 ∧
      Nat.testBit (stateMask a b c aIdx) (D + 15).toNat = true
  else
    a = b ∧ b = c ∧ A = 0 ∧ D = 0

private lemma inR_step {a b c : Letter} {A D : ℤ} {eta : Bool}
    (hR : inR a b c A D eta) (x y z : Fin 4)
    (hA1 : -1 ≤ 4 * A + (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ))
    (hA2 : 4 * A + (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ) ≤ 1)
    (hD1 : -15 ≤ 3 * D + corrB a x - 2 * corrB b y + corrB c z)
    (hD2 : 3 * D + corrB a x - 2 * corrB b y + corrB c z ≤ 15) :
    inR (sub a x) (sub b y) (sub c z)
      (4 * A + (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ))
      (3 * D + corrB a x - 2 * corrB b y + corrB c z)
      (eta || (x != y) || (y != z)) := by
  set A' := 4 * A + (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ)
  set D' := 3 * D + corrB a x - 2 * corrB b y + corrB c z
  have hbs_a := bShift_le_15 a x
  have hbs_b := bShift_le_15 b y
  have hbs_c := bShift_le_15 c z
  cases eta
  · simp only [inR, Bool.false_eq_true, ↓reduceIte] at hR
    rcases hR with ⟨rfl, rfl, rfl, rfl⟩
    by_cases hxyz : x = y ∧ y = z
    · rcases hxyz with ⟨rfl, rfl⟩
      simp only [inR, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, by ring, by ring⟩
    · have heta' : (false || (x != y) || (y != z)) = true := by
        cases h1 : (x == y) <;> cases h2 : (y == z) <;> simp_all [bne]
      rw [heta']
      simp only [inR, ↓reduceIte]
      obtain ⟨aIdx', haIdx'⟩ := aIdx_of_int_bounds hA1 hA2
      refine ⟨aIdx', haIdx', hD1, hD2, ?_⟩
      have hchk := allDigit_of_true (allDigit_of_true (allDigit_of_true
        (allLetter_of_true checkFalse_ok a) x) y) z
      have hne : (x == y && y == z) = false := by
        cases h1 : (x == y) <;> cases h2 : (y == z) <;> simp_all
      have hnext : nextAIdx .zero x y z = some aIdx' := by
        apply nextAIdx_eq_some
        simpa [AIdx.toInt, A'] using haIdx'
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hnext] at hchk
      have hdelta : (deltaB a a a x y z : ℤ) =
          30 + 2 * (bShift a y : ℤ) - (bShift a x : ℤ) - (bShift a z : ℤ) := by
        simp only [deltaB]; omega
      have hD'eq : D' + 15 = 45 - (deltaB a a a x y z : ℤ) := by
        simp only [D', corrB]; omega
      have hle1 : deltaB a a a x y z ≤ 45 := by omega
      have hle2 : 45 ≤ deltaB a a a x y z + 30 := by omega
      have htoNat : (D' + 15).toNat = 45 - deltaB a a a x y z := by omega
      rw [htoNat]
      simpa [hle1, hle2] using hchk
  · simp only [inR, ↓reduceIte] at hR
    rcases hR with ⟨aIdx, rfl, hDlo, hDhi, hbit⟩
    simp only [Bool.true_or, inR, ↓reduceIte]
    obtain ⟨aIdx', haIdx'⟩ := aIdx_of_int_bounds hA1 hA2
    refine ⟨aIdx', haIdx', hD1, hD2, ?_⟩
    have hrow := allAIdx_of_true (allLetter_of_true (allLetter_of_true
      (checkTrue_all a) b) c) aIdx
    simp only [checkRow] at hrow
    have hm0 : stateMask a b c aIdx ≠ 0 := by
      intro hm
      rw [hm, Nat.zero_testBit] at hbit
      contradiction
    have hbeq : (stateMask a b c aIdx == 0) = false := beq_false_of_ne hm0
    rw [hbeq] at hrow
    simp only [Bool.false_eq_true, ↓reduceIte] at hrow
    have hxyz := allDigit_of_true (allDigit_of_true (allDigit_of_true hrow x) y) z
    have hnext : nextAIdx aIdx x y z = some aIdx' :=
      nextAIdx_eq_some haIdx'
    rw [hnext] at hxyz
    set d := (D + 15).toNat
    set delta := deltaB a b c x y z
    have hd_val : (d : ℤ) = D + 15 := by omega
    have hd_le : d ≤ 30 := by omega
    have hdelta : (delta : ℤ) =
        30 + 2 * (bShift b y : ℤ) - (bShift a x : ℤ) - (bShift c z : ℤ) := by
      simp only [delta, deltaB]; omega
    have hD'eq : D' + 15 = 3 * (d : ℤ) - (delta : ℤ) := by
      simp only [D', corrB]; omega
    have h3d1 : delta ≤ 3 * d := by omega
    have h3d2 : 3 * d ≤ delta + 30 := by omega
    have htoNat : (D' + 15).toNat = 3 * d - delta := by omega
    have hdLo : (delta + 2) / 3 ≤ d := by omega
    have hdHi : d < (delta + 2) / 3 + (min 30 ((delta + 30) / 3) + 1 - (delta + 2) / 3) := by
      omega
    have hstep := allRange_of_true hxyz hdLo hdHi
    rw [hbit] at hstep
    simp only [Bool.not_true, Bool.false_or] at hstep
    rw [htoNat]
    exact hstep

private lemma invariant_descent (i j k : ℕ)
    (hA1 : -1 ≤ (i : ℤ) - 2 * (j : ℤ) + (k : ℤ))
    (hA2 : (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) ≤ 1)
    (hD1 : -15 ≤ height i - 2 * height j + height k)
    (hD2 : height i - 2 * height j + height k ≤ 15) :
    inR (letter i) (letter j) (letter k)
      ((i : ℤ) - 2 * (j : ℤ) + (k : ℤ))
      (height i - 2 * height j + height k)
      (decide (¬(i = j ∧ j = k))) := by
  suffices ∀ N i j k : ℕ, i + j + k = N →
      -1 ≤ (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) →
      (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) ≤ 1 →
      -15 ≤ height i - 2 * height j + height k →
      height i - 2 * height j + height k ≤ 15 →
      inR (letter i) (letter j) (letter k)
        ((i : ℤ) - 2 * (j : ℤ) + (k : ℤ))
        (height i - 2 * height j + height k)
        (decide (¬(i = j ∧ j = k))) from
    this (i + j + k) i j k rfl hA1 hA2 hD1 hD2
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i j k hsum hA1 hA2 hD1 hD2
    by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp [inR, letter_zero, height_zero]
    · let I := i / 4
      let J := j / 4
      let K := k / 4
      let x : Fin 4 := ⟨i % 4, Nat.mod_lt i (by decide)⟩
      let y : Fin 4 := ⟨j % 4, Nat.mod_lt j (by decide)⟩
      let z : Fin 4 := ⟨k % 4, Nat.mod_lt k (by decide)⟩
      have hx : x.val = i % 4 := rfl
      have hy : y.val = j % 4 := rfl
      have hz : z.val = k % 4 := rfl
      have hlt : I + J + K < N := by omega
      have hui : letter i = sub (letter I) x := letter_div_mod i
      have huj : letter j = sub (letter J) y := letter_div_mod j
      have huk : letter k = sub (letter K) z := letter_div_mod k
      have hgi : height i = 3 * height I + corrB (letter I) x := height_div_mod i
      have hgj : height j = 3 * height J + corrB (letter J) y := height_div_mod j
      have hgk : height k = 3 * height K + corrB (letter K) z := height_div_mod k
      have hbx := bShift_le_15 (letter I) x
      have hby := bShift_le_15 (letter J) y
      have hbz := bShift_le_15 (letter K) z
      have hA_eq : (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) =
          4 * ((I : ℤ) - 2 * (J : ℤ) + (K : ℤ)) +
            (x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ) := by omega
      have hD_eq : height i - 2 * height j + height k =
          3 * (height I - 2 * height J + height K) +
            corrB (letter I) x - 2 * corrB (letter J) y + corrB (letter K) z := by
        rw [hgi, hgj, hgk]; ring
      have hAI1 : -1 ≤ (I : ℤ) - 2 * (J : ℤ) + (K : ℤ) := by omega
      have hAI2 : (I : ℤ) - 2 * (J : ℤ) + (K : ℤ) ≤ 1 := by omega
      have hDI1 : -15 ≤ height I - 2 * height J + height K := by
        simp only [corrB] at hD_eq; omega
      have hDI2 : height I - 2 * height J + height K ≤ 15 := by
        simp only [corrB] at hD_eq; omega
      have hprev := ih (I + J + K) hlt I J K rfl hAI1 hAI2 hDI1 hDI2
      have hstep := inR_step hprev x y z
        (by rw [← hA_eq]; exact hA1) (by rw [← hA_eq]; exact hA2)
        (by rw [← hD_eq]; exact hD1) (by rw [← hD_eq]; exact hD2)
      have heta : decide (¬(i = j ∧ j = k)) =
          (decide (¬(I = J ∧ J = K)) || (x != y) || (y != z)) := by
        have hiff : (i = j ∧ j = k) ↔ (I = J ∧ J = K ∧ x = y ∧ y = z) := by
          constructor
          · rintro ⟨hij, hjk⟩
            refine ⟨by omega, by omega, Fin.ext (by omega), Fin.ext (by omega)⟩
          · rintro ⟨h1, h2, h3, h4⟩
            have h3v := congrArg Fin.val h3
            have h4v := congrArg Fin.val h4
            omega
        by_cases h1 : I = J ∧ J = K <;> by_cases h2 : x = y <;> by_cases h3 : y = z <;>
          simp_all [bne]
      rw [hui, huj, huk, hA_eq, hD_eq, heta]
      exact hstep

private lemma seqF_no_3ap {i j k : ℕ}
    (hidx : (i : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0)
    (hval : seqF i - 2 * seqF j + seqF k = 0) :
    i = j ∧ j = k := by
  by_contra hne
  obtain ⟨hht, huj, huk⟩ := endpoint_separation hidx hval
  have hR := invariant_descent i j k
    (by omega) (by omega) (by omega) (by omega)
  rw [hidx, hht, decide_eq_true hne] at hR
  simp only [inR, ↓reduceIte] at hR
  rcases hR with ⟨aIdx, haIdx, _, _, hbit⟩
  have hzero : aIdx = .zero := by
    cases aIdx <;> simp [AIdx.toInt] at haIdx ⊢
  subst hzero
  rw [← huk, ← huj] at hbit
  change Nat.testBit (stateMask (letter i) (letter i) (letter i) .zero) 15 = true at hbit
  have hfalse := forbidden_bit_false (letter i)
  rw [hfalse] at hbit
  contradiction

private lemma seqF_graph_ap3_free :
    Set.IsAPOfLengthFree {((n, seqF n) : ℤ × ℤ) | (n : ℕ)} 3 := by
  intro t hts ht
  rcases ht with ⟨a, d, hcard, hteq⟩
  have hmem : ∀ m : ℕ, m < 3 → a + m • d ∈ t := by
    intro m hm
    rw [hteq]
    exact ⟨m, by exact_mod_cast hm, rfl⟩
  obtain ⟨i, hi⟩ := hts (hmem 0 (by decide))
  obtain ⟨j, hj⟩ := hts (hmem 1 (by decide))
  obtain ⟨k, hk⟩ := hts (hmem 2 (by decide))
  have hi1 : (i : ℤ) = a.1 := by simpa using congrArg Prod.fst hi
  have hi2 : seqF i = a.2 := by simpa using congrArg Prod.snd hi
  have hj1 : (j : ℤ) = a.1 + d.1 := by simpa using congrArg Prod.fst hj
  have hj2 : seqF j = a.2 + d.2 := by simpa using congrArg Prod.snd hj
  have hk1 : (k : ℤ) = a.1 + 2 * d.1 := by simpa [two_smul, two_mul] using congrArg Prod.fst hk
  have hk2 : seqF k = a.2 + 2 * d.2 := by simpa [two_smul, two_mul] using congrArg Prod.snd hk
  have ⟨hij, _⟩ := seqF_no_3ap (i := i) (j := j) (k := k) (by omega) (by omega)
  have hd1 : d.1 = 0 := by omega
  have hd2 : d.2 = 0 := by
    have : seqF i = seqF j := by rw [hij]
    omega
  have hd : d = 0 := Prod.ext hd1 hd2
  have hta : t = {a} := by
    ext x
    constructor
    · intro hx
      rw [hteq] at hx
      rcases hx with ⟨m, _, rfl⟩
      simp [hd]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa using hmem 0 (by decide)
  have ht3 : t.IsAPOfLength 3 := ⟨a, d, hcard, hteq⟩
  have ht1 : t.IsAPOfLength 1 := Set.IsAPOfLength.one.mpr ⟨a, hta⟩
  have h31 : (3 : ℕ∞) = 1 := ht3.congr ht1
  exact h31.le

end Green15

@[expose] public section

open Set
open scoped NNReal

namespace Green15

theorem green_15_proof :
    ∃ K : ℝ≥0, ∃ f : ℕ → ℤ, LipschitzWith K f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3 :=
  ⟨125, seqF, seqF_lipschitz, seqF_graph_ap3_free⟩

end Green15
