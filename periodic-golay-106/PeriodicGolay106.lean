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

public import Mathlib

/-!
# Periodic Golay Pair of Length 106

Proves the existence of a periodic Golay pair of length `106` by exhibiting an explicit pair of
length-106 `±1` sequences `(mA106, mB106)` encoded as natural-number bitmasks and verifying zero
periodic autocorrelation sum across all half-range shifts `1..53` via kernel-checked `decide`
(no `native_decide`, standard Lean axioms only) together with shift-reversal symmetry.
-/

@[expose] public section

namespace Arxiv2408_15611

/-- A binary sequence of length $v$, represented as a function into the subtype $\{\pm 1\}$. -/
abbrev BinarySequence (v : ℕ) := Fin v → {x : ℤ // x = 1 ∨ x = -1}

/-- The periodic autocorrelation
$\operatorname{PAF}(A,s)=\sum_{k=0}^{v-1}a_k a_{k+s}$, with indices taken modulo $v$. -/
def periodicAutocorrelation {v : ℕ} (A : BinarySequence v) (s : Fin v) : ℤ :=
  ∑ k : Fin v, (A k).1 * (A (k + s)).1

/-- Periodic autocorrelation is unchanged when a cyclic shift is reversed. -/
theorem periodic_autocorrelation_neg {v : ℕ} [NeZero v]
    (A : BinarySequence v) (s : Fin v) :
    periodicAutocorrelation A (-s) = periodicAutocorrelation A s := by
  symm
  unfold periodicAutocorrelation
  calc
    ∑ k : Fin v, (A k).1 * (A (k + s)).1 =
        ∑ j : Fin v, (A (j + -s)).1 * (A j).1 := by
      apply Fintype.sum_equiv (Equiv.addRight s)
      intro k
      simp [add_assoc]
    _ = ∑ j : Fin v, (A j).1 * (A (j + -s)).1 := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- Two binary sequences form a periodic Golay pair when their periodic autocorrelations sum to
zero at every nonzero cyclic shift. -/
def IsPeriodicGolayPair {v : ℕ} (A B : BinarySequence v) : Prop :=
  ∀ s : Fin v, s.val ≠ 0 →
    periodicAutocorrelation A s + periodicAutocorrelation B s = 0

/-- For positive length, checking every nonzero shift is equivalent to checking only the shifts
through $\lfloor v/2\rfloor$. -/
theorem is_periodic_golay_pair_iff_half_range {v : ℕ} (hv : 0 < v)
    (A B : BinarySequence v) :
    IsPeriodicGolayPair A B ↔
      ∀ s : Fin v, s.val ≠ 0 → s.val ≤ v / 2 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = 0 := by
  let : NeZero v := ⟨Nat.ne_of_gt hv⟩
  constructor
  · intro h s hs _
    exact h s hs
  · intro h s hs
    by_cases hhalf : s.val ≤ v / 2
    · exact h s hs hhalf
    · have hsne : s ≠ 0 := fun h => hs (by simp [h])
      have hnegne : (-s : Fin v) ≠ 0 := neg_ne_zero.mpr hsne
      have hnegVal : (-s : Fin v).val ≠ 0 := fun h => hnegne (Fin.ext h)
      have hnegHalf : (-s : Fin v).val ≤ v / 2 := by
        rw [Fin.val_neg]
        simp only [hsne, ↓reduceIte]
        omega
      have hzero := h (-s) hnegVal hnegHalf
      rw [periodic_autocorrelation_neg A s,
        periodic_autocorrelation_neg B s] at hzero
      exact hzero

private def treeSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => treeSum f d lo + treeSum f d (lo + 2 ^ d)

private def bdiff (m s k : ℕ) : ℕ := (m / 2 ^ k + m / 2 ^ ((k + s) % 106)) % 2

private def mA106 : ℕ := 13744997680842415080923329506062
private def mB106 : ℕ := 21673943764782547902618123422254

private def check106 : Bool :=
  (List.range 53).all fun i =>
    treeSum (fun k => if k < 106 then bdiff mA106 (i + 1) k + bdiff mB106 (i + 1) k else 0)
      7 0 == 106

/--
A periodic Golay pair of length $106$ exists.
-/
theorem exists_periodic_golay_pair_106 :
    ∃ A B : BinarySequence 106, IsPeriodicGolayPair A B := by
  let seq (m : ℕ) : BinarySequence 106 :=
    fun j => ⟨if (m / 2 ^ j.1) % 2 = 1 then -1 else 1, by split_ifs <;> simp⟩
  have htree : ∀ (g : ℕ → ℕ) d lo, treeSum g d lo = ∑ k ∈ Finset.range (2 ^ d), g (lo + k) := by
    intro g d; induction d with
    | zero => simp [treeSum]
    | succ d ih => intro lo; simp [treeSum, ih, pow_succ', two_mul, Finset.sum_range_add, add_assoc]
  have hchk : check106 = true := by decide
  refine ⟨seq mA106, seq mB106,
    (is_periodic_golay_pair_iff_half_range (by decide) _ _).2 fun s hs1 hs2 => ?_⟩
  have hsum := beq_iff_eq.mp ((List.all_eq_true.mp hchk) (s.1 - 1) (List.mem_range.mpr (by omega)))
  rw [show s.1 - 1 + 1 = s.1 by omega, htree, show (2 ^ 7 : ℕ) = 106 + 22 by rfl,
    Finset.sum_range_add] at hsum
  simp only [zero_add] at hsum
  rw [Finset.sum_congr rfl fun k hk => ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mp hk)),
    Finset.sum_eq_zero fun k _ => ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero] at hsum
  have hpaf (m : ℕ) : periodicAutocorrelation (seq m) s =
      106 - 2 * ∑ k ∈ Finset.range 106, (bdiff m s.1 k : ℤ) := by
    have hterm (k : Fin 106) :
        (seq m k).1 * (seq m (k + s)).1 = 1 - 2 * (bdiff m s.1 k.1 : ℤ) := by
      simp only [seq, bdiff, Fin.val_add]; rw [Nat.add_mod (m / 2 ^ k.1)]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k.1) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ ((k.1 + s.1) % 106)) with h2 | h2 <;>
        simp [h1, h2]
    simp only [periodicAutocorrelation, hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => (bdiff m s.1 k : ℤ))]; norm_num
  rw [hpaf mA106, hpaf mB106]; zify at hsum
  linarith [Finset.sum_add_distrib (f := fun k => (bdiff mA106 s.1 k : ℤ))
    (g := fun k => (bdiff mB106 s.1 k : ℤ)) (s := Finset.range 106)]

end Arxiv2408_15611
