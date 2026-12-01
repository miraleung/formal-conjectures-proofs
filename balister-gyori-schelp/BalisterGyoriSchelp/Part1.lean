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

public import BalisterGyoriSchelp.Defs
public import Mathlib

/-!
# Balister–Győri–Schelp Conjecture — Part1

Squarefree polynomial ring, Pfaffian–determinant identities, signed translations, matching certificate, and trace formula.
-/

@[expose] public section

namespace Arxiv.«2607.08630»

namespace Part1


open scoped BigOperators

section SquarefreeRing

/-- The squarefree polynomial ring `ℚ[t₁, ..., t_M] / (t₁², ..., t_M²)`, represented by
its coefficients on subsets `S : Finset (Fin M)`. -/
@[ext]
structure SquarefreePoly (M : ℕ) where
  coeff : Finset (Fin M) → ℚ

namespace SquarefreePoly

variable {M : ℕ}

instance : Zero (SquarefreePoly M) := ⟨⟨fun _ => 0⟩⟩
instance : One (SquarefreePoly M) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (SquarefreePoly M) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SquarefreePoly M) := ⟨fun f => ⟨fun S => -f.coeff S⟩⟩
instance : Sub (SquarefreePoly M) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩
instance : SMul ℚ (SquarefreePoly M) := ⟨fun q f => ⟨fun S => q * f.coeff S⟩⟩
instance : Mul (SquarefreePoly M) :=
  ⟨fun f g => ⟨fun S => ∑ A ∈ S.powerset, f.coeff A * g.coeff (S \ A)⟩⟩

@[local simp] lemma zero_coeff (S : Finset (Fin M)) : (0 : SquarefreePoly M).coeff S = 0 := rfl
@[local simp] lemma one_coeff (S : Finset (Fin M)) :
    (1 : SquarefreePoly M).coeff S = if S = ∅ then 1 else 0 := rfl
@[local simp] lemma add_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[local simp] lemma neg_coeff (f : SquarefreePoly M) (S : Finset (Fin M)) :
    (-f).coeff S = -f.coeff S := rfl
@[local simp] lemma sub_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[local simp] lemma smul_coeff (q : ℚ) (f : SquarefreePoly M) (S : Finset (Fin M)) :
    (q • f).coeff S = q * f.coeff S := rfl
lemma mul_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f * g).coeff S = ∑ A ∈ S.powerset, f.coeff A * g.coeff (S \ A) := rfl

private lemma mul_comm_aux (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f * g).coeff S = (g * f).coeff S := by
  simp only [mul_coeff]
  refine Finset.sum_bij (fun A _ => S \ A) ?_ ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A₁ hA₁ A₂ hA₂ h
    have h1 := Finset.mem_powerset.mp hA₁
    have h2 := Finset.mem_powerset.mp hA₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h]
  · intro B hB
    refine ⟨S \ B, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)
  · intro A hA
    have h1 := Finset.mem_powerset.mp hA
    rw [Finset.sdiff_sdiff_eq_self h1, mul_comm]

private lemma mul_assoc_aux (f g h : SquarefreePoly M) (S : Finset (Fin M)) :
    ((f * g) * h).coeff S = (f * (g * h)).coeff S := by
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_sigma' (s := S.powerset) (t := fun x => x.powerset)
    (f := fun x i => f.coeff i * g.coeff (x \ i) * h.coeff (S \ x))]
  rw [Finset.sum_sigma' (s := S.powerset) (t := fun x => (S \ x).powerset)
    (f := fun x i => f.coeff x * g.coeff i * h.coeff ((S \ x) \ i))]
  refine Finset.sum_bij (fun p _ => Sigma.mk p.2 (p.1 \ p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    have hA : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hC : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Sigma.snd heq
    have hB : p₁.1 = p₂.1 := by
      rw [← Finset.sdiff_union_of_subset hp₁.2,
        ← Finset.sdiff_union_of_subset hp₂.2, hC, hA]
    exact Sigma.ext hB (heq_of_eq hA)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨Sigma.mk (q.1 ∪ q.2) q.1, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset),
        Finset.subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp (hq.2 hxs)).2 hx
      simp only [Finset.union_sdiff_cancel_left hdisj]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hsub : S \ p.1 = (S \ p.2) \ (p.1 \ p.2) := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · intro ⟨hxS, hxp1⟩
        exact ⟨⟨hxS, fun h => hxp1 (hp.2 h)⟩, fun h => hxp1 h.1⟩
      · intro ⟨⟨hxS, hxp2⟩, hx⟩
        refine ⟨hxS, fun h => hx ⟨h, hxp2⟩⟩
    rw [← hsub]

instance : CommRing (SquarefreePoly M) where
  add_assoc a b c := by ext S; simp [add_assoc]
  zero_add a := by ext S; simp
  add_zero a := by ext S; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext S; simp
  sub_eq_add_neg a b := by ext S; simp [sub_eq_add_neg]
  add_comm a b := by ext S; simp [add_comm]
  left_distrib a b c := by
    ext S; simp [mul_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp [mul_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp [mul_coeff]
  mul_zero a := by ext S; simp [mul_coeff]
  mul_assoc a b c := by ext S; exact mul_assoc_aux a b c S
  one_mul a := by
    ext S
    rw [mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  mul_one a := by
    ext S
    rw [mul_comm_aux, mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  mul_comm a b := by ext S; exact mul_comm_aux a b S

instance : Algebra ℚ (SquarefreePoly M) where
  algebraMap :=
    { toFun := fun q => ⟨fun S => if S = ∅ then q else 0⟩
      map_one' := by ext S; simp
      map_mul' := fun x y => by
        ext S
        rw [mul_coeff, Finset.sum_eq_single ∅]
        · by_cases hS : S = ∅ <;> simp [hS]
        · intro A _ hA; simp [hA]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
      map_zero' := by ext S; simp
      map_add' := fun x y => by ext S; by_cases hS : S = ∅ <;> simp [hS] }
  commutes' x f := mul_comm _ _
  smul_def' q f := by
    ext S
    rw [smul_coeff, mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

@[local simp] lemma algebraMap_coeff (q : ℚ) (S : Finset (Fin M)) :
    (algebraMap ℚ (SquarefreePoly M) q).coeff S = if S = ∅ then q else 0 := rfl

/-- The indeterminate `t i` in `SquarefreePoly M`. -/
def t (i : Fin M) : SquarefreePoly M :=
  ⟨fun S => if S = {i} then 1 else 0⟩

@[local simp] lemma t_coeff (i : Fin M) (S : Finset (Fin M)) :
    (t i).coeff S = if S = {i} then 1 else 0 := rfl

/-- Constant-term evaluation `f ↦ f.coeff ∅`, a ring hom `SquarefreePoly M →+* ℚ`. -/
def evalZero : SquarefreePoly M →+* ℚ where
  toFun f := f.coeff ∅
  map_one' := by simp
  map_mul' f g := by simp [mul_coeff]
  map_zero' := by simp
  map_add' f g := by simp

@[local simp] lemma evalZero_apply (f : SquarefreePoly M) : evalZero f = f.coeff ∅ := rfl
@[local simp] lemma evalZero_t (i : Fin M) : evalZero (t i : SquarefreePoly M) = 0 := by
  simp [evalZero, t]

@[local simp] lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SquarefreePoly M)
    (S : Finset (Fin M)) : (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma pow_coeff_eq_zero_of_card_lt {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) :
    ∀ k (S : Finset (Fin M)), S.card < k → (g ^ k).coeff S = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, S, h => by
    rw [pow_succ', mul_coeff]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : A = ∅
    · simp [hAe, hg]
    · have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      have hcard : (S \ A).card < k := by
        have := Finset.card_sdiff_add_card_eq_card hAsub
        have hpos : 0 < A.card := Finset.card_pos.mpr hAne
        omega
      rw [pow_coeff_eq_zero_of_card_lt hg k (S \ A) hcard, mul_zero]

/-- Elements of the maximal ideal `m = {g | g.coeff ∅ = 0}` are nilpotent of index `M + 1`. -/
theorem pow_succ_eq_zero_of_evalZero_eq_zero {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) :
    g ^ (M + 1) = 0 := by
  ext S
  refine pow_coeff_eq_zero_of_card_lt hg (M + 1) S ?_
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  omega

/-- Truncated logarithm `log(1 + g) = ∑_{m=1}^M (-1)^{m-1}/m * g^m`. -/
noncomputable def log1p (g : SquarefreePoly M) : SquarefreePoly M :=
  ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • g ^ m)

/-- Truncated exponential `exp(g) = ∑_{m=0}^M g^m / m!`. -/
noncomputable def exp (g : SquarefreePoly M) : SquarefreePoly M :=
  ∑ m ∈ Finset.range (M + 1), (((m.factorial : ℚ)⁻¹) • g ^ m)

lemma log1p_coeff_empty (g : SquarefreePoly M) (hg : g.coeff ∅ = 0) :
    (log1p g).coeff ∅ = 0 := by
  simp only [log1p, finset_sum_coeff, smul_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [← evalZero_apply, map_pow, evalZero_apply, hg, zero_pow hm0, mul_zero]

lemma exp_coeff_empty (g : SquarefreePoly M) (hg : g.coeff ∅ = 0) :
    (exp g).coeff ∅ = 1 := by
  simp only [exp, finset_sum_coeff, smul_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [← evalZero_apply, map_pow, evalZero_apply, hg, zero_pow hm, mul_zero]
  · simp

lemma mul_pow_eq_zero_of_evalZero_eq_zero {a b : SquarefreePoly M}
    (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) {i j : ℕ} (hij : M < i + j) :
    a ^ i * b ^ j = 0 := by
  ext S
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
  have hsum : A.card + (S \ A).card = S.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hAsub]
  have hS : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  by_cases hi : A.card < i
  · rw [pow_coeff_eq_zero_of_card_lt ha i A hi, zero_mul]
  · have hj : (S \ A).card < j := by omega
    rw [pow_coeff_eq_zero_of_card_lt hb j (S \ A) hj, mul_zero]

/-- `exp(a + b) = exp(a) * exp(b)` for `a, b ∈ m`. -/
theorem exp_add {a b : SquarefreePoly M} (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) :
    exp (a + b) = exp a * exp b := by
  simp only [exp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit : ∀ m ∈ Finset.range (M + 1),
      ((m.factorial : ℚ)⁻¹ • (a + b) ^ m) =
        ∑ i ∈ Finset.range (m + 1),
          ((i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹) •
            (a ^ i * b ^ (m - i)) := by
    intro m _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (m.choose i : ℚ) * (m.factorial : ℚ)⁻¹ =
        (i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹ := by
      have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : ((m - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      have hnat : i.factorial * (m - i).factorial * m.choose i = m.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial him
        linarith
      have hq : (i.factorial : ℚ) * ((m - i).factorial : ℚ) * (m.choose i : ℚ) =
          (m.factorial : ℚ) := by exact_mod_cast hnat
      field_simp [hm, h1, h2]
      linarith
    rw [mul_comm (a ^ i * b ^ (m - i)), ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (m.factorial : ℚ)⁻¹, hchoose]
  have hL :
      (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1),
          ((i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹) • (a ^ i * b ^ (m - i))) =
        ∑ p ∈ (Finset.range (M + 1)).sigma (fun m => Finset.range (m + 1)),
          ((p.2.factorial : ℚ)⁻¹ * ((p.1 - p.2).factorial : ℚ)⁻¹) •
            (a ^ p.2 * b ^ (p.1 - p.2)) := by
    rw [Finset.sum_sigma']
  rw [Finset.sum_congr rfl hsplit, hL]
  have hzero : ∀ i ∈ Finset.range (M + 1), ∀ j ∈ Finset.range (M + 1), M < i + j →
      ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (a ^ i * b ^ j) = 0 := by
    intro i _ j _ hij
    rw [mul_pow_eq_zero_of_evalZero_eq_zero ha hb hij, smul_zero]
  rw [Finset.sum_sigma' (Finset.range (M + 1)) (fun _ => Finset.range (M + 1))]
  refine Finset.sum_bij_ne_zero (fun p _ _ => Sigma.mk p.2 (p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd heq
    have hfst : p₁.1 = p₂.1 := by omega
    exact Sigma.ext hfst (heq_of_eq h1)
  · intro q hq hq0
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hle : q.1 + q.2 < M + 1 := by
      by_contra hlt
      exact hq0 (hzero q.1 (Finset.mem_range.mpr hq.1) q.2 (Finset.mem_range.mpr hq.2) (by omega))
    refine ⟨Sigma.mk (q.1 + q.2) q.1, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hle, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩
    · simpa [Nat.add_sub_cancel_left] using hq0
    · exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q.1 q.2))
  · intro p _ _; rfl

section PolyNilp

open Polynomial

private lemma poly_pow_coeff_zero {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ k n (S : Finset (Fin M)), S.card < k → ((p ^ k).coeff n).coeff S = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, S, h => by
    rw [pow_succ', coeff_mul, finset_sum_coeff]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : A = ∅
    · simp [hAe, hp ij.1]
    · have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      have hcard : (S \ A).card < k := by
        have := Finset.card_sdiff_add_card_eq_card hAsub
        have hpos : 0 < A.card := Finset.card_pos.mpr hAne
        omega
      rw [poly_pow_coeff_zero hp k ij.2 (S \ A) hcard, mul_zero]

lemma poly_pow_succ_eq_zero {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) : p ^ (M + 1) = 0 := by
  ext n S
  refine poly_pow_coeff_zero hp (M + 1) n S ?_
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  omega

lemma poly_mul_pow_eq_zero {p q : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) (hq : ∀ n, (q.coeff n).coeff ∅ = 0) :
    p ^ M * q = 0 := by
  ext n S
  rw [coeff_mul, finset_sum_coeff]
  refine Finset.sum_eq_zero fun ij _ => ?_
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
  have hS : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  by_cases hAcard : A.card < M
  · rw [poly_pow_coeff_zero hp M ij.1 A hAcard, zero_mul]
  · have hAeq : A = S := Finset.eq_of_subset_of_card_le hAsub (by omega)
    simp [hAeq, hq ij.2]

private lemma derivative_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((derivative p).coeff n).coeff ∅ = 0 := by
  intro n
  rw [coeff_derivative, ← evalZero_apply, map_mul, evalZero_apply, hp (n + 1), zero_mul]

noncomputable def log1pPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • p ^ m)

private noncomputable def expPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ m ∈ Finset.range (M + 1), (((m.factorial : ℚ)⁻¹) • p ^ m)

noncomputable def inv1pPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ k ∈ Finset.range (M + 1), (-p) ^ k

lemma one_add_mul_inv1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) : (1 + p) * inv1pPoly p = 1 := by
  rw [inv1pPoly]
  have h := geom_sum_mul (-p) (M + 1)
  have hpow : (-p) ^ (M + 1) = 0 := by
    rw [neg_pow, poly_pow_succ_eq_zero hp, mul_zero]
  rw [hpow, zero_sub] at h
  linear_combination -h

private lemma derivative_inv1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (inv1pPoly p) = -(inv1pPoly p ^ 2 * derivative p) := by
  have h := congrArg derivative (one_add_mul_inv1pPoly hp)
  rw [derivative_mul, derivative_one, derivative_add, derivative_one, zero_add] at h
  have h2 := congrArg (inv1pPoly p * ·) h
  simp only [mul_zero, mul_add] at h2
  have hmul : inv1pPoly p * ((1 + p) * derivative (inv1pPoly p)) = derivative (inv1pPoly p) := by
    rw [← mul_assoc, mul_comm (inv1pPoly p) (1 + p), one_add_mul_inv1pPoly hp, one_mul]
  rw [hmul] at h2
  linear_combination h2

lemma derivative_log1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (log1pPoly p) = inv1pPoly p * derivative p := by
  rw [log1pPoly, map_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      derivative ((((-1 : ℚ) ^ (m - 1) / m) • p ^ m)) =
        (-p) ^ (m - 1) * derivative p := by
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    rw [derivative_smul, derivative_pow, mul_assoc, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hcoef : ((-1 : ℚ) ^ (m - 1) / m) * (m : ℚ) = (-1 : ℚ) ^ (m - 1) := by
      field_simp [hm0]
    rw [hcoef, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← neg_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : ∑ m ∈ Finset.Icc 1 M, (-p) ^ (m - 1) =
      ∑ k ∈ Finset.range M, (-p) ^ k := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hm; omega
    · intro m₁ hm₁ m₂ hm₂ h
      have := (Finset.mem_Icc.mp hm₁).1
      have := (Finset.mem_Icc.mp hm₂).1
      omega
    · intro k hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hk; omega⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum, inv1pPoly, Finset.sum_range_succ, add_mul]
  have hzero : (-p) ^ M * derivative p = 0 := by
    rw [neg_pow, mul_assoc, poly_mul_pow_eq_zero hp (derivative_nilp hp), mul_zero]
  rw [hzero, add_zero]

private lemma derivative_expPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (expPoly p) = expPoly p * derivative p := by
  conv_lhs => rw [expPoly, map_sum, Finset.sum_range_succ', pow_zero, derivative_smul,
    derivative_one, smul_zero, add_zero]
  have hterm : ∀ m ∈ Finset.range M,
      derivative ((((m + 1).factorial : ℚ)⁻¹) • p ^ (m + 1)) =
        (((m.factorial : ℚ)⁻¹) • p ^ m) * derivative p := by
    intro m _
    rw [derivative_smul, derivative_pow, mul_assoc, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac :
        (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hf]
    rw [hfac, Nat.add_sub_cancel, smul_mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  conv_rhs => rw [expPoly, Finset.sum_range_succ, add_mul]
  have hzero : (((M.factorial : ℚ)⁻¹) • p ^ M) * derivative p = 0 := by
    rw [smul_mul_assoc, poly_mul_pow_eq_zero hp (derivative_nilp hp), smul_zero]
  rw [hzero, add_zero]

private lemma log1pPoly_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((log1pPoly p).coeff n).coeff ∅ = 0 := by
  intro n
  rw [log1pPoly, finsetSum_coeff, finset_sum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_smul, smul_coeff]
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  have h0 : ((p ^ m).coeff n).coeff ∅ = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact poly_pow_coeff_zero hp (k + 1) n ∅ (by simp)
  rw [h0, mul_zero]

private lemma expPoly_sub_one_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((expPoly p - 1).coeff n).coeff ∅ = 0 := by
  intro n
  rw [coeff_sub, sub_coeff, expPoly, finsetSum_coeff, Finset.sum_range_succ',
    pow_zero, coeff_smul, coeff_one]
  have hrest :
      (∑ x ∈ Finset.range M,
        (((x + 1).factorial : ℚ)⁻¹ • p ^ (x + 1)).coeff n).coeff ∅ = 0 := by
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [coeff_smul, smul_coeff, poly_pow_coeff_zero hp (x + 1) n ∅ (by simp), mul_zero]
  rw [add_coeff, hrest, zero_add, smul_coeff]
  by_cases hn : n = 0 <;> simp [hn]

lemma eq_C_of_derivative_eq_zero_rat {q : (SquarefreePoly M)[X]}
    (hq : derivative q = 0) : q = C (q.coeff 0) := by
  ext n S
  rw [coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_coeff]
    have hq' := congrArg (fun f => (f.coeff (n - 1)).coeff S) hq
    simp only [coeff_derivative, coeff_zero, zero_coeff] at hq'
    have hnat : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    have hmul : (q.coeff (n - 1 + 1) * ((n - 1 : ℕ) + 1 : SquarefreePoly M)).coeff S =
        (n : ℚ) * (q.coeff n).coeff S := by
      rw [← Nat.cast_succ, hnat, mul_comm, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_coeff, Nat.succ_eq_add_one, hnat]
    rw [hmul] at hq'
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact (mul_eq_zero.mp hq').resolve_left hn0

lemma eval_zero_log1pPoly {p : (SquarefreePoly M)[X]} (hp0 : p.eval 0 = 0) :
    (log1pPoly p).eval 0 = 0 := by
  rw [log1pPoly, eval_finsetSum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  simp [eval_smul, eval_pow, hp0, zero_pow hm0]

private lemma eval_zero_expPoly {p : (SquarefreePoly M)[X]} (hp0 : p.eval 0 = 0) :
    (expPoly p).eval 0 = 1 := by
  rw [expPoly, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [eval_smul, eval_pow, hp0, zero_pow hm]
  · simp

private lemma eval_one_log1pPoly (g : SquarefreePoly M) :
    (log1pPoly (C g * X)).eval 1 = log1p g := by
  simp [log1pPoly, log1p, eval_finsetSum, eval_smul, eval_pow]

private lemma eval_one_expPoly (g : SquarefreePoly M) :
    (expPoly (C g * X)).eval 1 = exp g := by
  simp [expPoly, exp, eval_finsetSum, eval_smul, eval_pow]

/-- `exp (log1p g) = 1 + g` for `g ∈ m`. -/
theorem exp_log1p {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) : exp (log1p g) = 1 + g := by
  let p : (SquarefreePoly M)[X] := C g * X
  have hp : ∀ n, (p.coeff n).coeff ∅ = 0 := fun n => by
    simp only [p, coeff_C_mul]
    rw [← evalZero_apply, map_mul, evalZero_apply, hg, zero_mul]
  let q := expPoly (log1pPoly p) * inv1pPoly p
  have hderiv : derivative q = 0 := by
    simp only [q, derivative_mul, derivative_expPoly (log1pPoly_nilp hp),
      derivative_log1pPoly hp, derivative_inv1pPoly hp]
    ring
  have hC := eq_C_of_derivative_eq_zero_rat hderiv
  have hp0 : p.eval 0 = 0 := by simp [p]
  have h0 : q.eval 0 = 1 := by
    simp only [q, eval_mul, inv1pPoly, eval_zero_expPoly (eval_zero_log1pPoly hp0), eval_finsetSum,
      eval_pow, eval_neg]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hp0, zero_pow hb]
    · simp
  have hq0 : q.coeff 0 = 1 := by
    have := congrArg (eval 0) hC
    rw [h0, eval_C] at this
    exact this.symm
  have hq1 : q = 1 := by rw [hC, hq0, map_one]
  have hmul : expPoly (log1pPoly p) = 1 + p := by
    calc expPoly (log1pPoly p) = q * (1 + p) := by
          simp only [q, mul_assoc, mul_comm (inv1pPoly p) (1 + p), one_add_mul_inv1pPoly hp,
            mul_one]
      _ = 1 + p := by rw [hq1, one_mul]
  have hev := congrArg (eval 1) hmul
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, p] at hev
  have hev' : (expPoly (log1pPoly (C g * X))).eval 1 = exp (log1p g) := by
    simp only [expPoly, exp, eval_finsetSum, eval_smul, eval_pow, eval_one_log1pPoly]
  rw [hev'] at hev
  exact hev

/-- `log1p (exp g - 1) = g` for `g ∈ m`. -/
theorem log1p_exp {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) : log1p (exp g - 1) = g := by
  let p : (SquarefreePoly M)[X] := C g * X
  have hp : ∀ n, (p.coeff n).coeff ∅ = 0 := fun n => by
    simp only [p, coeff_C_mul]
    rw [← evalZero_apply, map_mul, evalZero_apply, hg, zero_mul]
  let h := expPoly p - 1
  have hh : ∀ n, (h.coeff n).coeff ∅ = 0 := expPoly_sub_one_nilp hp
  have hderiv : derivative (log1pPoly h - p) = 0 := by
    rw [derivative_sub, derivative_log1pPoly hh]
    have hdh : derivative h = expPoly p * derivative p := by
      simp [h, derivative_expPoly hp]
    rw [hdh, ← mul_assoc]
    have h1h : inv1pPoly h * expPoly p = 1 := by
      have : expPoly p = 1 + h := by simp [h]
      rw [this, mul_comm, one_add_mul_inv1pPoly hh]
    rw [h1h, one_mul, sub_self]
  have hC := eq_C_of_derivative_eq_zero_rat hderiv
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hh0 : h.eval 0 = 0 := by simp [h, eval_zero_expPoly hp0]
  have h0 : (log1pPoly h - p).eval 0 = 0 := by
    simp [eval_zero_log1pPoly hh0, hp0]
  have hq0 : (log1pPoly h - p).coeff 0 = 0 := by
    have := congrArg (eval 0) hC
    rw [h0, eval_C] at this
    exact this.symm
  have hsub : log1pPoly h = p := sub_eq_zero.mp (by rw [hC, hq0, map_zero])
  have hev := congrArg (eval 1) hsub
  have hev_h : (log1pPoly h).eval 1 = log1p (exp g - 1) := by
    simp only [log1pPoly, log1p, eval_finsetSum, eval_smul, eval_pow, h, eval_sub, eval_one]
    rw [eval_one_expPoly g]
  rw [hev_h] at hev
  simpa [p] using hev

end PolyNilp

/-- `log1p (g + h + g * h) = log1p g + log1p h` for `g, h ∈ m`. -/
theorem log1p_mul {g h : SquarefreePoly M} (hg : g.coeff ∅ = 0) (hh : h.coeff ∅ = 0) :
    log1p (g + h + g * h) = log1p g + log1p h := by
  have hlg : (log1p g).coeff ∅ = 0 := log1p_coeff_empty g hg
  have hlh : (log1p h).coeff ∅ = 0 := log1p_coeff_empty h hh
  have hexp : exp (log1p g + log1p h) = 1 + (g + h + g * h) := by
    rw [exp_add hlg hlh, exp_log1p hg, exp_log1p hh]
    ring
  have := congrArg (fun x => log1p (x - 1)) hexp
  rw [log1p_exp (by simp [hlg, hlh]), add_sub_cancel_left] at this
  exact this.symm

section Partitions

private lemma pow_coeff_eq_sum_ordered (L : SquarefreePoly M) :
    ∀ m (S : Finset (Fin M)),
      (L ^ m).coeff S =
        ∑ f : Fin m → Finset (Fin M),
          if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = S
          then ∏ i, L.coeff (f i) else 0
  | 0, S => by
    rw [pow_zero, one_coeff]
    simp [eq_comm]
  | m + 1, S => by
    rw [pow_succ, mul_coeff]
    simp_rw [pow_coeff_eq_sum_ordered L m, Finset.sum_mul, ite_mul, zero_mul]
    have hsig :
        (∑ x ∈ S.powerset, ∑ f : Fin m → Finset (Fin M),
            if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = x
            then (∏ i, L.coeff (f i)) * L.coeff (S \ x) else 0) =
          ∑ p ∈ S.powerset.sigma
              (fun _ => (Finset.univ : Finset (Fin m → Finset (Fin M)))),
            if (∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧ Finset.univ.sup p.2 = p.1
            then (∏ i, L.coeff (p.2 i)) * L.coeff (S \ p.1) else 0 := by
      rw [Finset.sum_sigma']
    rw [hsig]
    refine Finset.sum_bij_ne_zero (fun p _ _ => Fin.snoc p.2 (S \ p.1)) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ hp1nz p₂ hp₂ hp2nz heq
      have hp₁' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).1
      have hp₂' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).1
      have h1 : ∀ i : Fin m, p₁.2 i = p₂.2 i := fun i => by
        have := congrFun heq i.castSucc
        simpa [Fin.snoc_castSucc] using this
      have h2 : p₁.2 = p₂.2 := funext h1
      have hsup1 : Finset.univ.sup p₁.2 = p₁.1 := by
        by_contra hne
        simp [hne] at hp1nz
      have hsup2 : Finset.univ.sup p₂.2 = p₂.1 := by
        by_contra hne
        simp [hne] at hp2nz
      have hfst : p₁.1 = p₂.1 := by rw [← hsup1, ← hsup2, h2]
      exact Sigma.ext hfst (heq_of_eq h2)
    · intro g _ hgnz
      have hcond : (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧ Finset.univ.sup g = S := by
        by_contra hnc; simp [hnc] at hgnz
      let f : Fin m → Finset (Fin M) := Fin.init g
      let A : Finset (Fin M) := Finset.univ.sup f
      have hAsub : A ⊆ S := by
        rw [← hcond.2]
        exact Finset.sup_le fun i _ => Finset.le_sup (f := g) (Finset.mem_univ i.castSucc)
      have hdisj_f : ∀ i j, i ≠ j → Disjoint (f i) (f j) :=
        fun i j hij => hcond.1 i.castSucc j.castSucc (Fin.castSucc_injective m |>.ne hij)
      have hlast : S \ A = g (Fin.last m) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_sup, Finset.mem_univ, true_and, f, A]
        constructor
        · intro ⟨hxS, hnx⟩
          rw [← hcond.2, Finset.mem_sup] at hxS
          obtain ⟨k, _, hxk⟩ := hxS
          by_cases hk : k = Fin.last m
          · subst hk; exact hxk
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
            exact absurd ⟨j, hxk⟩ hnx
        · intro hxk
          refine ⟨?_, fun ⟨j, hxj⟩ => ?_⟩
          · rw [← hcond.2]; exact Finset.mem_sup.mpr ⟨Fin.last m, Finset.mem_univ _, hxk⟩
          · exact Finset.disjoint_left.mp
              (hcond.1 j.castSucc (Fin.last m) (Fin.castSucc_lt_last j).ne) hxj hxk
      refine ⟨Sigma.mk A f, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hAsub,
        Finset.mem_univ _⟩, ?_, ?_⟩
      · rw [if_pos ⟨hdisj_f, rfl⟩]
        intro h0
        apply hgnz
        rw [if_pos hcond, Fin.prod_univ_castSucc, ← hlast]
        exact h0
      · ext i x
        by_cases hi : i = Fin.last m
        · subst hi; simp [hlast]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simp [Fin.snoc_castSucc, f, Fin.init]
    · intro p hp hpnz
      have hAsub := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).1
      have hcond1 : (∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧
          Finset.univ.sup p.2 = p.1 := by
        by_contra hnc; simp [hnc] at hpnz
      have hcond2 : (∀ i j, i ≠ j →
            Disjoint (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1) i)
              (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1) j)) ∧
          Finset.univ.sup (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1)) = S := by
        refine ⟨?_, ?_⟩
        · intro i j hij
          by_cases hi : i = Fin.last m
          · subst hi
            by_cases hj : j = Fin.last m
            · subst hj; exact absurd rfl hij
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact Finset.disjoint_left.mpr fun x hxs hxj => (Finset.mem_sdiff.mp hxs).2
                (by rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨j', Finset.mem_univ _, hxj⟩)
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            by_cases hj : j = Fin.last m
            · subst hj
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact Finset.disjoint_left.mpr fun x hxi hxs => (Finset.mem_sdiff.mp hxs).2
                (by rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨i', Finset.mem_univ _, hxi⟩)
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              simp only [Fin.snoc_castSucc]
              exact hcond1.1 i' j' (fun h => hij (congrArg Fin.castSucc h))
        · ext x
          simp only [Finset.mem_sup, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hi' : i = Fin.last m
            · subst hi'; simp only [Fin.snoc_last] at hi; exact (Finset.mem_sdiff.mp hi).1
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
              simp only [Fin.snoc_castSucc] at hi
              have hxA : x ∈ p.1 := by
                rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨j, Finset.mem_univ _, hi⟩
              exact hAsub hxA
          · intro hxS
            by_cases hxA : x ∈ p.1
            · rw [← hcond1.2, Finset.mem_sup] at hxA
              obtain ⟨j, _, hxj⟩ := hxA
              exact ⟨j.castSucc, by simpa [Fin.snoc_castSucc] using hxj⟩
            · exact ⟨Fin.last m, by simpa using Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩
      rw [if_pos hcond1, if_pos hcond2, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc]

/-- **Lemma (`lem:partitions`)**: For `L ∈ m`, `(exp L).coeff univ` equals the sum over
all set partitions `π` of `Finset.univ` of `∏ S ∈ π.parts, L.coeff S`. -/
theorem exp_coeff_univ {L : SquarefreePoly M} (hL : L.coeff ∅ = 0) :
    (exp L).coeff Finset.univ =
      ∑ π : Finpartition (Finset.univ : Finset (Fin M)), ∏ S ∈ π.parts, L.coeff S := by
  classical
  simp only [exp, finset_sum_coeff, smul_coeff, pow_coeff_eq_sum_ordered L]
  have hpart : ∀ π : Finpartition (Finset.univ : Finset (Fin M)), π.parts.card < M + 1 := by
    intro π
    have hsum : ∑ S ∈ π.parts, (id S).card = M := by
      rw [← Finset.card_biUnion (fun A hA B hB hAB => π.disjoint hA hB hAB),
        π.biUnion_parts, Finset.card_univ, Fintype.card_fin]
    have hle : π.parts.card ≤ ∑ S ∈ π.parts, S.card := by
      simpa using Finset.sum_le_sum fun S hS =>
        Nat.succ_le_of_lt (Finset.card_pos.mpr (π.nonempty_of_mem_parts hS))
    change ∑ S ∈ π.parts, S.card = M at hsum
    omega
  have hm_eq : ∀ m : ℕ,
      (m.factorial : ℚ)⁻¹ *
          (∑ f : Fin m → Finset (Fin M),
            if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = Finset.univ
            then ∏ i, L.coeff (f i) else 0) =
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
            π.parts.card = m),
          ∏ S ∈ π.parts, L.coeff S := by
    intro m
    rw [Finset.mul_sum]
    have hrhs :
        (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
              π.parts.card = m), ∏ S ∈ π.parts, L.coeff S) =
          ∑ p ∈ (Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
                π.parts.card = m)).sigma
              (fun π => (Finset.univ : Finset (Fin m ≃ π.parts))),
            ((m.factorial : ℚ)⁻¹ * ∏ S ∈ p.1.parts, L.coeff S) := by
      conv_rhs =>
        rw [← Finset.sum_sigma'
          (f := fun (π : Finpartition (Finset.univ : Finset (Fin M))) (_ : Fin m ≃ π.parts) =>
            (m.factorial : ℚ)⁻¹ * ∏ S ∈ π.parts, L.coeff S)]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hcard : π.parts.card = m := (Finset.mem_filter.mp hπ).2
      have heq_card : Fintype.card (Fin m ≃ π.parts) = m.factorial := by
        have e0 : (Fin m ≃ π.parts) ≃ Equiv.Perm (Fin m) :=
          Equiv.equivCongr (Equiv.refl (Fin m))
            (Fintype.equivOfCardEq (by simp [hcard])).symm
        rw [Fintype.card_congr e0, Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, heq_card, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
    rw [hrhs]
    symm
    refine Finset.sum_bij_ne_zero (fun p _ _ => fun i => (p.2 i).1) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      have hparts : p₁.1.parts = p₂.1.parts := by
        ext S
        constructor
        · intro hS
          obtain ⟨i, hi⟩ := p₁.2.surjective ⟨S, hS⟩
          have hval : (p₁.2 i).1 = S := congrArg Subtype.val hi
          rw [← hval, congrFun heq i]
          exact (p₂.2 i).2
        · intro hS
          obtain ⟨j, hj⟩ := p₂.2.surjective ⟨S, hS⟩
          have hval : (p₂.2 j).1 = S := congrArg Subtype.val hj
          rw [← hval, ← congrFun heq j]
          exact (p₁.2 j).2
      have hπ : p₁.1 = p₂.1 := Finpartition.ext hparts
      cases p₁ with | mk π₁ e₁ =>
      cases p₂ with | mk π₂ e₂ =>
      dsimp at hπ
      subst hπ
      have he : e₁ = e₂ := Equiv.ext fun i => Subtype.ext (congrFun heq i)
      subst he
      rfl
    · intro f _ hfnz
      have hcond : (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
          Finset.univ.sup f = Finset.univ := by
        by_contra hnc; simp [hnc] at hfnz
      have hne : ∀ i, f i ≠ ∅ := fun i hi => by
        apply hfnz
        rw [if_pos hcond, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hL]), mul_zero]
      let π : Finpartition (Finset.univ : Finset (Fin M)) :=
        { parts := Finset.univ.image f
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
            exact hcond.1 i j (fun hij => hAB (congrArg f hij))
          sup_parts := by rw [Finset.sup_image]; exact hcond.2
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and,
              not_exists]
            exact fun i hi => hne i hi }
      have hinj : Function.Injective f := fun i j hij => by
        by_contra hne_ij
        have hd := hcond.1 i j hne_ij
        rw [hij, Finset.disjoint_self_iff_empty] at hd
        exact hne j hd
      have hcard : π.parts.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let e : Fin m ≃ π.parts :=
        Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i j h => hinj (congrArg Subtype.val h),
           fun ⟨S, hS⟩ => by
             obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
             exact ⟨i, rfl⟩⟩
      refine ⟨Sigma.mk π e, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hcard⟩, Finset.mem_univ _⟩, ?_, rfl⟩
      intro h0
      apply hfnz
      rw [if_pos hcond]
      have hprod : (∏ i, L.coeff (f i)) = ∏ S ∈ π.parts, L.coeff S := by
        rw [← Finset.prod_coe_sort π.parts (fun S => L.coeff S),
          ← Fintype.prod_equiv e (fun i => L.coeff (e i).1) (fun S => L.coeff S.1) fun _ => rfl]
        rfl
      rw [hprod]
      exact h0
    · intro p _ _
      obtain ⟨π, e⟩ := p
      have hcond : (∀ i j : Fin m, i ≠ j → Disjoint (e i).1 (e j).1) ∧
          Finset.univ.sup (fun i => (e i).1) = Finset.univ := by
        refine ⟨fun i j hij => ?_, ?_⟩
        · exact π.disjoint (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
        · have himg : Finset.univ.image (fun i => (e i).1) = π.parts := by
            ext S
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
              fun hS => ⟨e.symm ⟨S, hS⟩, by simp⟩⟩
          have hsup : (Finset.univ.image (fun i => (e i).1)).sup id =
              Finset.univ.sup (fun i => (e i).1) := by
            rw [Finset.sup_image]; rfl
          rw [← hsup, himg]
          exact π.sup_parts
      rw [if_pos hcond]
      congr 1
      exact ((Fintype.prod_equiv e (fun i => L.coeff (e i).1) (fun S => L.coeff S.1)
        fun _ => rfl).trans (Finset.prod_coe_sort π.parts (fun S => L.coeff S))).symm
  rw [Finset.sum_congr rfl fun m _ => hm_eq m]
  exact Finset.sum_fiberwise_of_maps_to
    (fun π _ => Finset.mem_range.mpr (hpart π)) (fun π => ∏ S ∈ π.parts, L.coeff S)

/-- Partition expansion (`lem:partitions`): for `F` with `F.coeff ∅ = 1` and `L = log1p (F - 1)`,
`F.coeff univ = ∑ π : Finpartition univ, ∏ S ∈ π.parts, L.coeff S`. -/
theorem partition_expansion {F : SquarefreePoly M} (hF : F.coeff ∅ = 1) :
    F.coeff Finset.univ =
      ∑ π : Finpartition (Finset.univ : Finset (Fin M)),
        ∏ S ∈ π.parts, (log1p (F - 1)).coeff S := by
  have hF1 : (F - 1).coeff ∅ = 0 := by simp [hF]
  rw [← exp_coeff_univ (log1p_coeff_empty (F - 1) hF1), exp_log1p hF1]
  simp

end Partitions

end SquarefreePoly

end SquarefreeRing

section Pfaffian

/-- A fixed-point-free involution on `α`, representing a perfect matching of `α`. -/
@[ext]
structure FpfInvolution (α : Type*) where
  toPerm : Equiv.Perm α
  sq_eq_one : toPerm * toPerm = 1
  no_fixed : ∀ x, toPerm x ≠ x

namespace FpfInvolution

section Basic

variable {α : Type*}

lemma apply_apply (μ : FpfInvolution α) (x : α) : μ.toPerm (μ.toPerm x) = x := by
  have := congrArg (fun p : Equiv.Perm α => p x) μ.sq_eq_one
  simpa using this

lemma inv_eq (μ : FpfInvolution α) : μ.toPerm⁻¹ = μ.toPerm :=
  inv_eq_of_mul_eq_one_left μ.sq_eq_one

lemma eq_iff_symm (μ : FpfInvolution α) (x y : α) : μ.toPerm x = y ↔ μ.toPerm y = x := by
  constructor <;> intro h <;> subst h <;> exact μ.apply_apply _

instance [Fintype α] [DecidableEq α] : DecidableEq (FpfInvolution α) :=
  fun a b => decidable_of_iff (a.toPerm = b.toPerm) FpfInvolution.ext_iff.symm

instance [Fintype α] [DecidableEq α] : Fintype (FpfInvolution α) :=
  Fintype.ofEquiv {σ : Equiv.Perm α // σ * σ = 1 ∧ ∀ x, σ x ≠ x}
    { toFun := fun ⟨σ, h1, h2⟩ => ⟨σ, h1, h2⟩
      invFun := fun ⟨σ, h1, h2⟩ => ⟨σ, h1, h2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

end Basic

section Pairs

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The set of ordered pairs `(x, y)` with `x < y` and `μ x = y`. -/
def pairs (μ : FpfInvolution α) : Finset (α × α) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ μ.toPerm p.1 = p.2)

lemma mem_pairs {μ : FpfInvolution α} {p : α × α} :
    p ∈ μ.pairs ↔ p.1 < p.2 ∧ μ.toPerm p.1 = p.2 := by
  simp [pairs]

/-- Bijection between `μ.pairs × Fin 2` and `α`. -/
def pairEquiv (μ : FpfInvolution α) : μ.pairs × Fin 2 ≃ α where
  toFun := fun ⟨p, j⟩ => if j = 0 then p.1.1 else p.1.2
  invFun := fun x =>
    if h : x < μ.toPerm x then
      (⟨(x, μ.toPerm x), mem_pairs.mpr ⟨h, rfl⟩⟩, 0)
    else
      have hlt : μ.toPerm x < x :=
        lt_of_le_of_ne (not_lt.mp h) (μ.no_fixed x)
      (⟨(μ.toPerm x, x), mem_pairs.mpr ⟨hlt, μ.apply_apply x⟩⟩, 1)
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, hp⟩, j⟩
    obtain ⟨hxy, hμ⟩ := mem_pairs.mp hp
    dsimp at hxy hμ
    fin_cases j
    · simp [hxy, hμ]
    · have hy_eq : μ.toPerm y = x := by rw [← hμ, μ.apply_apply]
      simp [hy_eq, not_lt.mpr hxy.le]
  right_inv := by
    intro x
    by_cases h : x < μ.toPerm x <;> simp [h]

lemma card_eq_two_mul_pairs (μ : FpfInvolution α) : Fintype.card α = 2 * μ.pairs.card := by
  have h := Fintype.card_congr μ.pairEquiv.symm
  simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h

end Pairs

end FpfInvolution

section PfaffianDef

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Standard sorted equivalence `Fin m × Fin 2 ≃ α` when `card α = 2 * m`. -/
def stdEquiv (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ)
    (hm : Fintype.card α = 2 * m) : Fin m × Fin 2 ≃ α :=
  finProdFinEquiv.trans
    ((Fin.castOrderIso (by omega : m * 2 = Fintype.card α)).toEquiv.trans
      (((Finset.univ : Finset α).orderIsoOfFin Finset.card_univ).toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ)))

/-- Canonical pair-listing equivalence `Fin μ.pairs.card × Fin 2 ≃ α`. -/
noncomputable def FpfInvolution.canonicalEquiv (μ : FpfInvolution α) :
    Fin μ.pairs.card × Fin 2 ≃ α :=
  (μ.pairs.equivFin.symm.prodCongr (Equiv.refl (Fin 2))).trans μ.pairEquiv

/-- The permutation of `α` comparing the canonical listing of `μ` to the sorted order. -/
noncomputable def FpfInvolution.listingPerm (μ : FpfInvolution α) : Equiv.Perm α :=
  (stdEquiv α μ.pairs.card μ.card_eq_two_mul_pairs).symm.trans μ.canonicalEquiv

/-- The Pfaffian sign `sgn(μ) ∈ {1, -1}` of a fixed-point-free involution `μ`. -/
noncomputable def FpfInvolution.sign (μ : FpfInvolution α) : ℤˣ :=
  Equiv.Perm.sign μ.listingPerm

/-- The Pfaffian of a matrix `A : Matrix α α R`. -/
noncomputable def pfaffian {R : Type*} [CommRing R] (A : Matrix α α R) : R :=
  ∑ μ : FpfInvolution α, μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2

private lemma sign_prodCongrLeft_const {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (Equiv.prodCongrLeft (fun _ : Fin 2 => τ)) = 1 := by
  rw [Equiv.Perm.sign_prodCongrLeft]
  simp

/-- Any bijection `e : Fin m × Fin 2 ≃ α` whose pairs `{e (k, 0), e (k, 1)}` match `μ`
gives the same signed product as `μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2`. -/
lemma pfaffian_term_eq_of_equiv {R : Type*} [CommRing R] {A : Matrix α α R}
    (hskew : ∀ i j, A i j = -A j i) (μ : FpfInvolution α) (m : ℕ)
    (hm : Fintype.card α = 2 * m) (e : Fin m × Fin 2 ≃ α)
    (he : ∀ k, μ.toPerm (e (k, 0)) = e (k, 1)) :
    Equiv.Perm.sign ((stdEquiv α m hm).symm.trans e) •
        ∏ k : Fin m, A (e (k, 0)) (e (k, 1)) =
      μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2 := by
  obtain rfl : m = μ.pairs.card := by
    have := μ.card_eq_two_mul_pairs
    omega
  let σ_flip : Fin μ.pairs.card → Equiv.Perm (Fin 2) :=
    fun k => if e (k, 0) < e (k, 1) then 1 else Equiv.swap 0 1
  let e' : Fin μ.pairs.card × Fin 2 ≃ α :=
    (Equiv.prodCongrRight σ_flip).trans e
  have he'_lt : ∀ k, e' (k, 0) < e' (k, 1) := by
    intro k
    dsimp [e', σ_flip]
    split_ifs with h
    · simpa using h
    · have hne : e (k, 0) ≠ e (k, 1) := fun heq => by
        have := e.injective heq
        simp at this
      simpa using lt_of_le_of_ne (not_lt.mp h) hne.symm
  have he'_μ : ∀ k, μ.toPerm (e' (k, 0)) = e' (k, 1) := by
    intro k
    dsimp [e', σ_flip]
    split_ifs with h
    · simpa using he k
    · simpa [← he k] using μ.apply_apply (e (k, 0))
  have hprod_flip :
      (∏ k : Fin μ.pairs.card, A (e (k, 0)) (e (k, 1))) =
        (∏ k : Fin μ.pairs.card, Equiv.Perm.sign (σ_flip k)) •
          ∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1)) := by
    have hpt : ∀ k : Fin μ.pairs.card,
        A (e (k, 0)) (e (k, 1)) =
          Equiv.Perm.sign (σ_flip k) • A (e' (k, 0)) (e' (k, 1)) := by
      intro k
      dsimp [e', σ_flip]
      split_ifs with h
      · simp
      · simp [hskew (e (k, 0)) (e (k, 1))]
    simp_rw [hpt, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib,
      ← Int.cast_prod, Units.coe_prod]
  have hsign_flip :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') =
        Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e) *
          ∏ k : Fin μ.pairs.card, Equiv.Perm.sign (σ_flip k) := by
    have hmul :
        (stdEquiv α μ.pairs.card hm).symm.trans e' =
          ((stdEquiv α μ.pairs.card hm).symm.trans e) *
            ((stdEquiv α μ.pairs.card hm).permCongr (Equiv.prodCongrRight σ_flip)) := by
      ext x
      simp [e', Equiv.Perm.mul_apply]
    rw [hmul, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
  have hstep1 :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e) •
          ∏ k : Fin μ.pairs.card, A (e (k, 0)) (e (k, 1)) =
        Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') •
          ∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1)) := by
    rw [hprod_flip, smul_smul, ← hsign_flip]
  rw [hstep1]
  let toPair : Fin μ.pairs.card → μ.pairs :=
    fun k => ⟨(e' (k, 0), e' (k, 1)), FpfInvolution.mem_pairs.mpr ⟨he'_lt k, he'_μ k⟩⟩
  have hbij : Function.Bijective toPair := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      have h0 : e' (k₁, 0) = e' (k₂, 0) := congrArg (fun p : μ.pairs => p.1.1) h
      exact congrArg Prod.fst (e'.injective h0)
    · rintro ⟨⟨x, y⟩, hp⟩
      obtain ⟨⟨k, j⟩, hx⟩ := e'.surjective x
      fin_cases j <;> dsimp at hx
      · refine ⟨k, Subtype.ext (Prod.ext hx ?_)⟩
        dsimp [toPair]
        rw [← he'_μ k, hx]
        exact (FpfInvolution.mem_pairs.mp hp).2
      · exfalso
        have hlt1 : e' (k, 0) < x := hx ▸ he'_lt k
        have hμ1 : μ.toPerm x = e' (k, 0) := by
          rw [← hx, ← he'_μ k, μ.apply_apply]
        have hlt2 : x < y := (FpfInvolution.mem_pairs.mp hp).1
        have hμ2 : μ.toPerm x = y := (FpfInvolution.mem_pairs.mp hp).2
        rw [hμ1] at hμ2
        exact lt_asymm hlt1 (hμ2 ▸ hlt2)
  let e_pairs : Fin μ.pairs.card ≃ μ.pairs := Equiv.ofBijective toPair hbij
  let τ : Equiv.Perm (Fin μ.pairs.card) :=
    e_pairs.trans μ.pairs.equivFin
  have he'_canon :
      e' = (Equiv.prodCongrLeft (fun _ : Fin 2 => τ)).trans μ.canonicalEquiv := by
    ext ⟨k, j⟩
    fin_cases j
    · simp [FpfInvolution.canonicalEquiv, FpfInvolution.pairEquiv, τ, e_pairs, toPair]
    · simp [FpfInvolution.canonicalEquiv, FpfInvolution.pairEquiv, τ, e_pairs, toPair]
  have hprod_canon :
      (∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1))) = ∏ p ∈ μ.pairs, A p.1 p.2 := by
    rw [← Finset.prod_coe_sort μ.pairs (fun p => A p.1 p.2)]
    exact Fintype.prod_equiv e_pairs (fun k => A (e' (k, 0)) (e' (k, 1)))
      (fun p => A p.1.1 p.1.2) fun k => rfl
  have hsign_canon :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') = μ.sign := by
    have hmul :
        (stdEquiv α μ.pairs.card hm).symm.trans e' =
          μ.listingPerm *
            ((stdEquiv α μ.pairs.card hm).permCongr
              (Equiv.prodCongrLeft (fun _ : Fin 2 => τ))) := by
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.trans_apply, he'_canon]
      simp [FpfInvolution.listingPerm]
    rw [hmul, map_mul, Equiv.Perm.sign_permCongr, sign_prodCongrLeft_const, mul_one]
    rfl
  rw [hsign_canon, hprod_canon]

end PfaffianDef

section PfaffianDet

variable {α : Type*} [Fintype α] [LinearOrder α]

private lemma card_support_cycleOf_ge_two {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) (x : α) :
    2 ≤ (σ.cycleOf x).support.card := by
  have hx : x ∈ σ.support := hsupp ▸ Finset.mem_univ x
  have hcyc : (σ.cycleOf x).IsCycle := σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp hx)
  exact hcyc.two_le_card_support

private lemma cycleOf_pow_two_ne_one_of_odd {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) {x : α} (hodd : Odd (σ.cycleOf x).support.card) :
    (σ.cycleOf x) ^ 2 ≠ 1 := by
  have hge := card_support_cycleOf_ge_two hsupp x
  have hx : x ∈ σ.support := hsupp ▸ Finset.mem_univ x
  have hcyc : (σ.cycleOf x).IsCycle := σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp hx)
  intro h2
  have hdvd : orderOf (σ.cycleOf x) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
  rw [hcyc.orderOf] at hdvd
  have hle : (σ.cycleOf x).support.card ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have heq : (σ.cycleOf x).support.card = 2 := le_antisymm hle hge
  rw [heq] at hodd
  exact (by decide : ¬Odd 2) hodd

private lemma mem_cycleOf_support_iff {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} : y ∈ (σ.cycleOf x).support ↔ σ.SameCycle x y := by
  rw [Equiv.Perm.mem_support, ne_eq, Equiv.Perm.cycleOf_apply]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y)
  · simp [h]

private lemma cycleOf_inv_eq_of_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} (hy : y ∈ (σ.cycleOf x).support) :
    (σ.cycleOf x)⁻¹ y = σ⁻¹ y := by
  have hsc : σ.SameCycle x y := (mem_cycleOf_support_iff hsupp).mp hy
  have hsc' : σ.SameCycle x (σ⁻¹ y) :=
    hsc.trans (⟨-1, by simp⟩)
  rw [Equiv.Perm.inv_eq_iff_eq]
  have hcy : σ.cycleOf x (σ⁻¹ y) = σ (σ⁻¹ y) := by
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc']
  rw [hcy]
  simp

private lemma cycleOf_inv_eq_of_not_mem {σ : Equiv.Perm α} {x y : α}
    (hy : y ∉ (σ.cycleOf x).support) :
    (σ.cycleOf x)⁻¹ y = y := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (Equiv.Perm.notMem_support.mp hy).symm

/-- Reverses the least odd cycle of `σ` while preserving all other cycles. -/
private noncomputable def revOddCycle (σ : Equiv.Perm α) (x₀ : α) : Equiv.Perm α :=
  (σ.cycleOf x₀)⁻¹ * ((σ.cycleOf x₀)⁻¹ * σ)

private lemma revOddCycle_apply_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ y : α} (hy : y ∈ (σ.cycleOf x₀).support) :
    revOddCycle σ x₀ y = σ⁻¹ y := by
  have hsc : σ.SameCycle x₀ y := (mem_cycleOf_support_iff hsupp).mp hy
  have hcy : σ.cycleOf x₀ y = σ y := by rw [Equiv.Perm.cycleOf_apply, if_pos hsc]
  simp only [revOddCycle, Equiv.Perm.mul_apply]
  rw [← hcy]
  change (σ.cycleOf x₀)⁻¹ (((σ.cycleOf x₀)⁻¹ * (σ.cycleOf x₀)) y) = σ⁻¹ y
  rw [inv_mul_cancel, Equiv.Perm.coe_one, id]
  exact cycleOf_inv_eq_of_mem hsupp hy

private lemma revOddCycle_apply_not_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ y : α} (hy : y ∉ (σ.cycleOf x₀).support) :
    revOddCycle σ x₀ y = σ y := by
  have hnot : ¬σ.SameCycle x₀ y := by
    rwa [← mem_cycleOf_support_iff hsupp]
  have hnot_sy : ¬σ.SameCycle x₀ (σ y) := by
    intro h
    exact hnot (h.trans ⟨-1, by simp⟩)
  have hsy : σ y ∉ (σ.cycleOf x₀).support := by
    rwa [mem_cycleOf_support_iff hsupp]
  simp only [revOddCycle, Equiv.Perm.mul_apply]
  rw [cycleOf_inv_eq_of_not_mem hsy, cycleOf_inv_eq_of_not_mem hsy]

private lemma revOddCycle_support {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ : α) : (revOddCycle σ x₀).support = Finset.univ := by
  ext y
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  by_cases hy : y ∈ (σ.cycleOf x₀).support
  · rw [revOddCycle_apply_mem hsupp hy]
    intro h
    have hy' : σ y = y := (by simpa using congrArg σ h : y = σ y).symm
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y) hy'
  · rw [revOddCycle_apply_not_mem hsupp hy]
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y)

private lemma revOddCycle_sameCycle_iff {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ z w : α) :
    (revOddCycle σ x₀).SameCycle z w ↔ σ.SameCycle z w := by
  have hmem_zpow : ∀ (k : ℤ) (u : α),
      u ∈ (σ.cycleOf x₀).support →
        ((revOddCycle σ x₀) ^ k) u = (σ ^ (-k)) u ∧
          ((revOddCycle σ x₀) ^ k) u ∈ (σ.cycleOf x₀).support := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u hu; simp [hu]
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, h1]
      have hmem' : (σ ^ (-(n : ℤ))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
      have hstep := revOddCycle_apply_mem hsupp hmem'
      refine ⟨?_, ?_⟩
      · rw [hstep, neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      · rw [hstep, mem_cycleOf_support_iff hsupp]
        exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨-1, by simp⟩
    | pred n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      have hprev : (revOddCycle σ x₀)⁻¹ ((σ ^ (-(-(n : ℤ)))) u) =
          σ ((σ ^ (-(-(n : ℤ)))) u) := by
        have hmem' : (σ ^ (-(-(n : ℤ)))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
        have hmem_next : σ ((σ ^ (-(-(n : ℤ)))) u) ∈ (σ.cycleOf x₀).support := by
          rw [mem_cycleOf_support_iff hsupp]
          exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨1, by simp⟩
        rw [Equiv.Perm.inv_eq_iff_eq, revOddCycle_apply_mem hsupp hmem_next]
        simp
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, h1, hprev]
      refine ⟨?_, ?_⟩
      · have : -(-1 + -(n : ℤ)) = 1 + (n : ℤ) := by ring
        rw [this, zpow_one_add, Equiv.Perm.mul_apply]
        simp
      · rw [mem_cycleOf_support_iff hsupp]
        have hmem' : (σ ^ (-(-(n : ℤ)))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
        exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨1, by simp⟩
  have hnot_zpow : ∀ (k : ℤ) (u : α),
      u ∉ (σ.cycleOf x₀).support →
        ((revOddCycle σ x₀) ^ k) u = (σ ^ k) u ∧
          ((revOddCycle σ x₀) ^ k) u ∉ (σ.cycleOf x₀).support := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u hu; simp [hu]
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, h1]
      have hmem' : (σ ^ (n : ℤ)) u ∉ (σ.cycleOf x₀).support := h1 ▸ h2
      have hstep := revOddCycle_apply_not_mem hsupp hmem'
      refine ⟨?_, ?_⟩
      · rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
      · rw [hstep, mem_cycleOf_support_iff hsupp]
        intro hsc
        apply hmem'
        rw [mem_cycleOf_support_iff hsupp]
        exact hsc.trans ⟨-1, by simp⟩
    | pred n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      have hmem' : (σ ^ (-(n : ℤ))) u ∉ (σ.cycleOf x₀).support := h1 ▸ h2
      have hmem_prev : σ⁻¹ ((σ ^ (-(n : ℤ))) u) ∉ (σ.cycleOf x₀).support := by
        rw [mem_cycleOf_support_iff hsupp]
        intro hsc
        apply hmem'
        rw [mem_cycleOf_support_iff hsupp]
        exact hsc.trans ⟨1, by simp⟩
      have hstep : (revOddCycle σ x₀)⁻¹ ((σ ^ (-(n : ℤ))) u) =
          σ⁻¹ ((σ ^ (-(n : ℤ))) u) := by
        rw [Equiv.Perm.inv_eq_iff_eq, revOddCycle_apply_not_mem hsupp hmem_prev]
        simp
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, h1, hstep]
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]
      · exact hmem_prev
  by_cases hz : z ∈ (σ.cycleOf x₀).support
  · constructor
    · rintro ⟨k, rfl⟩
      exact ⟨-k, (hmem_zpow k z hz).1.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by simpa using (hmem_zpow (-k) z hz).1⟩
  · constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hnot_zpow k z hz).1.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hnot_zpow k z hz).1⟩

private lemma revOddCycle_cycleOf_support {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ z : α) :
    ((revOddCycle σ x₀).cycleOf z).support = (σ.cycleOf z).support := by
  ext w
  rw [mem_cycleOf_support_iff (revOddCycle_support hsupp x₀), mem_cycleOf_support_iff hsupp]
  exact revOddCycle_sameCycle_iff hsupp x₀ z w

private lemma revOddCycle_cycleOf_eq_inv {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ : α) :
    (revOddCycle σ x₀).cycleOf x₀ = (σ.cycleOf x₀)⁻¹ := by
  ext y
  by_cases hy : y ∈ (σ.cycleOf x₀).support
  · have hsc : (revOddCycle σ x₀).SameCycle x₀ y :=
      (revOddCycle_sameCycle_iff hsupp x₀ x₀ y).mpr ((mem_cycleOf_support_iff hsupp).mp hy)
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc, revOddCycle_apply_mem hsupp hy,
      cycleOf_inv_eq_of_mem hsupp hy]
  · have hsc : ¬(revOddCycle σ x₀).SameCycle x₀ y := by
      rw [revOddCycle_sameCycle_iff hsupp x₀ x₀ y, ← mem_cycleOf_support_iff hsupp]
      exact hy
    rw [Equiv.Perm.cycleOf_apply, if_neg hsc, cycleOf_inv_eq_of_not_mem hy]

private lemma revOddCycle_sign {σ : Equiv.Perm α} (x₀ : α) :
    Equiv.Perm.sign (revOddCycle σ x₀) = Equiv.Perm.sign σ := by
  simp only [revOddCycle, map_mul, map_inv]
  have h : (Equiv.Perm.sign (σ.cycleOf x₀))⁻¹ *
      (Equiv.Perm.sign (σ.cycleOf x₀))⁻¹ = 1 := by
    cases Int.units_eq_one_or (Equiv.Perm.sign (σ.cycleOf x₀)) with
    | inl h1 => simp [h1]
    | inr h1 => simp [h1]
  rw [← mul_assoc, h, one_mul]

private lemma revOddCycle_prod {R : Type*} [CommRing R] {A : Matrix α α R}
    (hskew : ∀ i j, A i j = -A j i) {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ : α} (hodd : Odd (σ.cycleOf x₀).support.card) :
    (∏ x : α, A x (revOddCycle σ x₀ x)) = -∏ x : α, A x (σ x) := by
  let S := (σ.cycleOf x₀).support
  rw [← Finset.prod_mul_prod_compl S (fun x => A x (revOddCycle σ x₀ x)),
      ← Finset.prod_mul_prod_compl S (fun x => A x (σ x))]
  have hcompl : ∏ x ∈ Sᶜ, A x (revOddCycle σ x₀ x) = ∏ x ∈ Sᶜ, A x (σ x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [revOddCycle_apply_not_mem hsupp (Finset.mem_compl.mp hx)]
  have hS : ∏ x ∈ S, A x (revOddCycle σ x₀ x) = -∏ x ∈ S, A x (σ x) := by
    have h1 : ∏ x ∈ S, A x (revOddCycle σ x₀ x) = ∏ x ∈ S, (-A (σ⁻¹ x) x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [revOddCycle_apply_mem hsupp hx, hskew]
    rw [h1, Finset.prod_neg]
    have hbij : ∏ x ∈ S, A (σ⁻¹ x) x = ∏ x ∈ S, A x (σ x) := by
      refine Finset.prod_bij (fun x _ => σ⁻¹ x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_cycleOf_support_iff hsupp] at hx ⊢
        exact hx.trans ⟨-1, by simp⟩
      · intro x₁ _ x₂ _ h
        exact σ⁻¹.injective h
      · intro y hy
        refine ⟨σ y, ?_, by simp⟩
        rw [mem_cycleOf_support_iff hsupp] at hy ⊢
        exact hy.trans ⟨1, by simp⟩
      · intro x _
        simp
    rw [hbij, hodd.neg_one_pow, neg_one_mul]
  rw [hcompl, hS, neg_mul]

private noncomputable def oddCycleRoot (σ : Equiv.Perm α)
    (h : ∃ x, Odd (σ.cycleOf x).support.card) : α :=
  (Finset.univ.filter (fun x : α => Odd (σ.cycleOf x).support.card)).min'
    (by obtain ⟨x, hx⟩ := h; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)

private lemma oddCycleRoot_spec {σ : Equiv.Perm α}
    (h : ∃ x, Odd (σ.cycleOf x).support.card) :
    Odd (σ.cycleOf (oddCycleRoot σ h)).support.card := by
  unfold oddCycleRoot
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun x : α => Odd (σ.cycleOf x).support.card)) _)).2

/-- Determinant of a skew-symmetric matrix equals the sum over permutations with all even cycles. -/
private lemma det_eq_sum_evenCycle {R : Type*} [CommRing R] {A : Matrix α α R}
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    A.det = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card),
      Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      (Equiv.Perm.sign σ • ∏ x : α, A.transpose (σ x) x) =
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := fun σ => rfl
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  let S_fpf : Finset (Equiv.Perm α) :=
    Finset.univ.filter (fun σ : Equiv.Perm α => σ.support = Finset.univ)
  have h1 : (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ x : α, A x (σ x)) =
      ∑ σ ∈ S_fpf, Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun σ : Equiv.Perm α => σ.support = Finset.univ)]
    have hzero : ∀ σ ∈
        Finset.univ.filter (fun σ : Equiv.Perm α => ¬σ.support = Finset.univ),
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x) = 0 := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hne : ∃ x : α, σ x = x := by
        by_contra h
        push Not at h
        apply hσ.2
        ext x
        simp [Equiv.Perm.mem_support, h x]
      obtain ⟨x, hx⟩ := hne
      have hprod : ∏ y : α, A y (σ y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, hdiag])
      simp [hprod]
    rw [Finset.sum_eq_zero hzero, add_zero]
  rw [h1]
  let P_even : Equiv.Perm α → Prop := fun σ => ∀ x, Even (σ.cycleOf x).support.card
  rw [← Finset.sum_filter_add_sum_filter_not S_fpf P_even]
  have hS_even : S_fpf.filter P_even =
      Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card) := by
    ext σ; simp [S_fpf, P_even]
  have hodd_sum : ∑ σ ∈ S_fpf.filter (fun σ => ¬P_even σ),
      Equiv.Perm.sign σ • ∏ x : α, A x (σ x) = 0 := by
    let S_odd := S_fpf.filter (fun σ => ¬P_even σ)
    have hex_odd : ∀ σ ∈ S_odd, ∃ x, Odd (σ.cycleOf x).support.card := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have : ∃ x, ¬Even (σ.cycleOf x).support.card := by
        by_contra h; push Not at h; exact hσ.2 h
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Nat.not_even_iff_odd.mp hx⟩
    let g : (σ : Equiv.Perm α) → σ ∈ S_odd → Equiv.Perm α :=
      fun σ hσ => revOddCycle σ (oddCycleRoot σ (hex_odd σ hσ))
    refine Finset.sum_involution g ?_ ?_ ?_ ?_
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hodd : Odd (σ.cycleOf x₀).support.card := oddCycleRoot_spec (hex_odd σ hσ)
      change Equiv.Perm.sign σ • (∏ x, A x (σ x)) +
          Equiv.Perm.sign (revOddCycle σ x₀) • (∏ x, A x (revOddCycle σ x₀ x)) = 0
      rw [revOddCycle_sign, revOddCycle_prod hskew hsupp hodd]
      simp [smul_neg]
    · intro σ hσ _
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hodd : Odd (σ.cycleOf x₀).support.card := oddCycleRoot_spec (hex_odd σ hσ)
      intro heq
      have hne2 : (σ.cycleOf x₀) ^ 2 ≠ 1 := cycleOf_pow_two_ne_one_of_odd hsupp hodd
      apply hne2
      ext y
      by_cases hy : y ∈ (σ.cycleOf x₀).support
      · have hcy : σ.cycleOf x₀ y = σ y := by
          rw [Equiv.Perm.cycleOf_apply, if_pos ((mem_cycleOf_support_iff hsupp).mp hy)]
        have hsy_mem : σ y ∈ (σ.cycleOf x₀).support := by
          rw [mem_cycleOf_support_iff hsupp]
          exact ((mem_cycleOf_support_iff hsupp).mp hy).trans ⟨1, by simp⟩
        have hcy2 : σ.cycleOf x₀ (σ y) = σ (σ y) := by
          rw [Equiv.Perm.cycleOf_apply, if_pos ((mem_cycleOf_support_iff hsupp).mp hsy_mem)]
        have hrev : revOddCycle σ x₀ y = σ y := congrArg (fun π => π y) heq
        rw [revOddCycle_apply_mem hsupp hy] at hrev
        have hsq : σ (σ y) = y := by
          calc σ (σ y) = σ (σ⁻¹ y) := by rw [← hrev]
            _ = y := by simp
        simp [pow_two, hcy, hcy2, hsq]
      · have hcy : σ.cycleOf x₀ y = y := Equiv.Perm.notMem_support.mp hy
        simp [pow_two, hcy]
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hsupp' : (revOddCycle σ x₀).support = Finset.univ := revOddCycle_support hsupp x₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp'⟩, ?_⟩
      intro hev
      obtain ⟨x, hx⟩ := hex_odd σ hσ
      have hne : ¬Even ((revOddCycle σ x₀).cycleOf x).support.card := by
        rw [revOddCycle_cycleOf_support hsupp x₀ x]
        exact Nat.not_even_iff_odd.mpr hx
      exact hne (hev x)
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hroot_eq : oddCycleRoot (g σ hσ) (hex_odd (g σ hσ) (by
          -- We prove g(σ) ∈ S_odd inline to compute its root.
          have hsupp' := revOddCycle_support hsupp x₀
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp'⟩, ?_⟩
          intro hev
          obtain ⟨x, hx⟩ := hex_odd σ hσ
          rw [← revOddCycle_cycleOf_support hsupp x₀ x] at hx
          exact (Nat.not_even_iff_odd.mpr hx) (hev x))) = x₀ := by
        simp only [oddCycleRoot]
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [revOddCycle_cycleOf_support hsupp x₀ z]
      change revOddCycle (revOddCycle σ x₀) (oddCycleRoot (g σ hσ) _) = σ
      rw [hroot_eq, revOddCycle, revOddCycle_cycleOf_eq_inv hsupp x₀, inv_inv]
      simp [revOddCycle]
  rw [hS_even, hodd_sum, add_zero]

/-- Permutations with no fixed points and all cycles of even length. -/
private abbrev EvenCyclePerm (α : Type*) [Fintype α] [LinearOrder α] :=
  {σ : Equiv.Perm α // σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card}

private noncomputable def cycleMin {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x : α) : α :=
  (σ.cycleOf x).support.min'
    ⟨x, (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl σ x)⟩

private lemma cycleMin_sameCycle {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    σ.SameCycle (cycleMin hsupp x) x :=
  ((mem_cycleOf_support_iff hsupp).mp (Finset.min'_mem (σ.cycleOf x).support _)).symm

private lemma cycleMin_eq_of_sameCycle {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} (h : σ.SameCycle x y) : cycleMin hsupp x = cycleMin hsupp y := by
  simp only [cycleMin, h.cycleOf_eq]

private lemma exists_nat_pow_eq_of_sameCycle {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) (x : α) :
    ∃ i : ℕ, (σ ^ i) (cycleMin hsupp x) = x := by
  obtain ⟨n, _, _, hn⟩ := (cycleMin_sameCycle hsupp x).exists_pow_eq
  exact ⟨n, hn⟩

private noncomputable def cycleIdx {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x : α) : ℕ :=
  by
    classical
    exact Nat.find (exists_nat_pow_eq_of_sameCycle hsupp x)

private lemma cycleIdx_spec {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    (σ ^ cycleIdx hsupp x) (cycleMin hsupp x) = x := by
  classical
  exact Nat.find_spec (exists_nat_pow_eq_of_sameCycle hsupp x)

private lemma cycleOf_pow_apply_of_sameCycle {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) {u : α} (_hu : u ∈ (σ.cycleOf u).support) :
    ∀ n : ℕ, ((σ.cycleOf u) ^ n) u = (σ ^ n) u
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cycleOf_pow_apply_of_sameCycle hsupp _hu n]
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hsc : σ.SameCycle u ((σ ^ n) u) := ⟨n, rfl⟩
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc]

private lemma cycleIdx_lt {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    cycleIdx hsupp x < (σ.cycleOf x).support.card := by
  classical
  let m := cycleMin hsupp x
  let c := σ.cycleOf x
  have hm_mem : m ∈ c.support := Finset.min'_mem (σ.cycleOf x).support _
  have hcm : c = σ.cycleOf m := ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
  have hcyc : c.IsCycle :=
    σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
  have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨x,
    (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
  let r := cycleIdx hsupp x % c.support.card
  have hr_lt : r < c.support.card := Nat.mod_lt _ hpos
  have hpow : (σ ^ r) m = x := by
    have hcm' : m ∈ (σ.cycleOf m).support := hcm ▸ hm_mem
    have h1 : (σ ^ r) m = (c ^ r) m := by
      have := (cycleOf_pow_apply_of_sameCycle hsupp hcm' r).symm
      rwa [← hcm] at this
    have h2 : (σ ^ cycleIdx hsupp x) m = (c ^ cycleIdx hsupp x) m := by
      have := (cycleOf_pow_apply_of_sameCycle hsupp hcm' (cycleIdx hsupp x)).symm
      rwa [← hcm] at this
    have hord : orderOf c = c.support.card := hcyc.orderOf
    have hmod : c ^ r = c ^ cycleIdx hsupp x := by
      change c ^ (cycleIdx hsupp x % c.support.card) = c ^ cycleIdx hsupp x
      rw [← hord]
      exact pow_mod_orderOf c (cycleIdx hsupp x)
    rw [h1, hmod, ← h2, cycleIdx_spec]
  exact lt_of_le_of_lt (Nat.find_min' _ hpow) hr_lt

private lemma cycleIdx_eq_of_lt {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x : α} {j : ℕ} (hj : j < (σ.cycleOf x).support.card)
    (hpow : (σ ^ j) (cycleMin hsupp x) = x) :
    j = cycleIdx hsupp x := by
  classical
  have hle : cycleIdx hsupp x ≤ j := Nat.find_min' _ hpow
  by_contra hne
  have hlt : cycleIdx hsupp x < j := lt_of_le_of_ne hle (Ne.symm hne)
  let m := cycleMin hsupp x
  let c := σ.cycleOf x
  have hm_mem : m ∈ c.support := Finset.min'_mem (σ.cycleOf x).support _
  have hcm : c = σ.cycleOf m := ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
  have hcm' : m ∈ (σ.cycleOf m).support := hcm ▸ hm_mem
  have hcyc : c.IsCycle :=
    σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
  have h1 : (c ^ j) m = (c ^ cycleIdx hsupp x) m := by
    have hj_eq := cycleOf_pow_apply_of_sameCycle hsupp hcm' j
    have hi_eq := cycleOf_pow_apply_of_sameCycle hsupp hcm' (cycleIdx hsupp x)
    rw [← hcm] at hj_eq hi_eq
    rw [hj_eq, hi_eq, hpow, cycleIdx_spec]
  have hdiff : (c ^ (j - cycleIdx hsupp x)) m = m := by
    have hsub : j = (j - cycleIdx hsupp x) + cycleIdx hsupp x := (Nat.sub_add_cancel hle).symm
    have h2 : (c ^ (j - cycleIdx hsupp x)) ((c ^ cycleIdx hsupp x) m) =
        (c ^ cycleIdx hsupp x) m := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hsub, h1]
    have h3 : (c ^ (-(cycleIdx hsupp x : ℤ)))
        ((c ^ (j - cycleIdx hsupp x)) ((c ^ cycleIdx hsupp x) m)) =
        (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ cycleIdx hsupp x) m) := congrArg _ h2
    have hcomm : (c ^ (-(cycleIdx hsupp x : ℤ))) * (c ^ (j - cycleIdx hsupp x : ℕ)) *
        (c ^ (cycleIdx hsupp x : ℕ)) = c ^ (j - cycleIdx hsupp x : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 1; omega
    calc (c ^ (j - cycleIdx hsupp x)) m
        = (c ^ (-(cycleIdx hsupp x : ℤ)) * c ^ (j - cycleIdx hsupp x) *
            c ^ cycleIdx hsupp x) m := by rw [hcomm]
      _ = (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ (j - cycleIdx hsupp x))
            ((c ^ cycleIdx hsupp x) m)) := by simp [Equiv.Perm.mul_apply]
      _ = (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ cycleIdx hsupp x) m) := h3
      _ = m := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
        simp
  have hpow1 : c ^ (j - cycleIdx hsupp x) = 1 :=
    (hcyc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hm_mem)).mpr hdiff
  have hdvd : c.support.card ∣ (j - cycleIdx hsupp x) := by
    rw [← hcyc.orderOf]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hle_diff : c.support.card ≤ j - cycleIdx hsupp x :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  have hccard : c.support.card = (σ.cycleOf x).support.card := rfl
  omega

private lemma even_cycleIdx_apply {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (heven : ∀ z, Even (σ.cycleOf z).support.card) (x : α) :
    Even (cycleIdx hsupp (σ x)) ↔ ¬Even (cycleIdx hsupp x) := by
  have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
  have hmin : cycleMin hsupp (σ x) = cycleMin hsupp x :=
    (cycleMin_eq_of_sameCycle hsupp hsc).symm
  have hcard : (σ.cycleOf (σ x)).support.card = (σ.cycleOf x).support.card := by
    rw [hsc.cycleOf_eq]
  let k := (σ.cycleOf x).support.card
  have hk_even : Even k := heven x
  have hlt := cycleIdx_lt hsupp x
  by_cases hlast : cycleIdx hsupp x + 1 < k
  · have hpow : (σ ^ (cycleIdx hsupp x + 1)) (cycleMin hsupp (σ x)) = σ x := by
      rw [hmin, pow_succ', Equiv.Perm.mul_apply, cycleIdx_spec]
    have heq : cycleIdx hsupp x + 1 = cycleIdx hsupp (σ x) :=
      cycleIdx_eq_of_lt hsupp (hcard ▸ hlast) hpow
    rw [← heq, Nat.even_add_one]
  · have hlast' : cycleIdx hsupp x + 1 = k := by omega
    have hpos : 0 < k := by omega
    have hpow_k : (σ ^ k) (cycleMin hsupp x) = σ x := by
      rw [← hlast', pow_succ', Equiv.Perm.mul_apply, cycleIdx_spec]
    have hcm : σ.cycleOf x = σ.cycleOf (cycleMin hsupp x) :=
      ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
    have hcm' : cycleMin hsupp x ∈ (σ.cycleOf (cycleMin hsupp x)).support := by
      rw [← hcm]
      exact Finset.min'_mem (σ.cycleOf x).support _
    have hcyc : (σ.cycleOf x).IsCycle :=
      σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
    have hpow0 : (σ ^ 0) (cycleMin hsupp (σ x)) = σ x := by
      rw [hmin]
      conv_rhs => rw [← hpow_k]
      rw [← cycleOf_pow_apply_of_sameCycle hsupp hcm' k]
      have hk_ord : (σ.cycleOf (cycleMin hsupp x)) ^ k = 1 := by
        rw [← hcm]
        change σ.cycleOf x ^ (σ.cycleOf x).support.card = 1
        rw [← hcyc.orderOf, pow_orderOf_eq_one]
      rw [hk_ord]
      rfl
    have heq : 0 = cycleIdx hsupp (σ x) :=
      cycleIdx_eq_of_lt hsupp (hcard ▸ hpos) hpow0
    rw [← heq]
    have hodd_x : ¬Even (cycleIdx hsupp x) := by
      intro hx
      have : Even (cycleIdx hsupp x + 1) := hlast' ▸ hk_even
      rw [Nat.even_add_one] at this
      exact this hx
    simp [hodd_x]

private lemma even_cycleIdx_inv_apply {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (heven : ∀ z, Even (σ.cycleOf z).support.card) (x : α) :
    Even (cycleIdx hsupp (σ⁻¹ x)) ↔ ¬Even (cycleIdx hsupp x) := by
  have h := even_cycleIdx_apply hsupp heven (σ⁻¹ x)
  have hinv : σ (σ⁻¹ x) = x := by simp
  rw [hinv] at h
  tauto

private noncomputable def toFpfPair (σ : EvenCyclePerm α) :
    FpfInvolution α × FpfInvolution α :=
  let hsupp := σ.2.1
  let heven := σ.2.2
  let f1 : α → α := fun x => if Even (cycleIdx hsupp x) then σ.1 x else σ.1⁻¹ x
  let hf1 : ∀ x, f1 (f1 x) = x := fun x => by
    by_cases hx : Even (cycleIdx hsupp x)
    · have hnx : ¬Even (cycleIdx hsupp (σ.1 x)) :=
        mt (even_cycleIdx_apply hsupp heven x).mp (not_not.mpr hx)
      simp only [f1, hx, ↓reduceIte, hnx]
      simp
    · have hnx : Even (cycleIdx hsupp (σ.1⁻¹ x)) :=
        (even_cycleIdx_inv_apply hsupp heven x).mpr hx
      simp only [f1, hx, ↓reduceIte, hnx]
      simp
  let f2 : α → α := fun x => if Even (cycleIdx hsupp x) then σ.1⁻¹ x else σ.1 x
  let hf2 : ∀ x, f2 (f2 x) = x := fun x => by
    by_cases hx : Even (cycleIdx hsupp x)
    · have hnx : ¬Even (cycleIdx hsupp (σ.1⁻¹ x)) :=
        mt (even_cycleIdx_inv_apply hsupp heven x).mp (not_not.mpr hx)
      simp only [f2, hx, ↓reduceIte, hnx]
      simp
    · have hnx : Even (cycleIdx hsupp (σ.1 x)) :=
        (even_cycleIdx_apply hsupp heven x).mpr hx
      simp only [f2, hx, ↓reduceIte, hnx]
      simp
  have hx_supp : ∀ x : α, x ∈ σ.1.support := fun x => by rw [hsupp]; exact Finset.mem_univ x
  let μ₁ : FpfInvolution α :=
    { toPerm := ⟨f1, f1, hf1, hf1⟩
      sq_eq_one := by ext x; exact hf1 x
      no_fixed := fun x => by
        by_cases hx : Even (cycleIdx hsupp x) <;> simp only [f1, hx, ↓reduceIte, Equiv.coe_fn_mk]
        · exact Equiv.Perm.mem_support.mp (hx_supp x)
        · intro h
          have hx' : σ.1 x = x := (by simpa using congrArg σ.1 h : x = σ.1 x).symm
          exact Equiv.Perm.mem_support.mp (hx_supp x) hx' }
  let μ₂ : FpfInvolution α :=
    { toPerm := ⟨f2, f2, hf2, hf2⟩
      sq_eq_one := by ext x; exact hf2 x
      no_fixed := fun x => by
        by_cases hx : Even (cycleIdx hsupp x) <;> simp only [f2, hx, ↓reduceIte, Equiv.coe_fn_mk]
        · intro h
          have hx' : σ.1 x = x := (by simpa using congrArg σ.1 h : x = σ.1 x).symm
          exact Equiv.Perm.mem_support.mp (hx_supp x) hx'
        · exact Equiv.Perm.mem_support.mp (hx_supp x) }
  (μ₁, μ₂)

omit [Fintype α] [LinearOrder α] in
private lemma fpf_conj_zpow (μ₁ μ₂ : FpfInvolution α) (k : ℤ) (x : α) :
    μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ k) x) =
      ((μ₂.toPerm * μ₁.toPerm) ^ (-k)) (μ₁.toPerm x) := by
  let d := μ₂.toPerm * μ₁.toPerm
  have hd_inv : d⁻¹ = μ₁.toPerm * μ₂.toPerm := by
    simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
  have hstep1 : ∀ u, μ₁.toPerm (d u) = d⁻¹ (μ₁.toPerm u) := by
    intro u; simp [d, hd_inv, Equiv.Perm.mul_apply]
  have hstep_inv : ∀ u, μ₁.toPerm (d⁻¹ u) = d (μ₁.toPerm u) := by
    intro u; simp [d, hd_inv, Equiv.Perm.mul_apply, μ₁.apply_apply]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hstep1, ih]
    rw [neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hstep_inv, ih]
    have hpow2 : -(-1 + -(n : ℤ)) = 1 + (n : ℤ) := by ring
    rw [hpow2, zpow_one_add, Equiv.Perm.mul_apply]
    simp [neg_neg]

omit [Fintype α] [LinearOrder α] in
private lemma fpf_zpow_no_fixed (μ₁ μ₂ : FpfInvolution α) :
    ∀ (n : ℕ) (m : ℤ), m.natAbs ≤ n →
      ∀ u : α, μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ m) u) ≠ u := by
  intro n
  induction n with
  | zero =>
    intro m hm u
    have hm0 : m = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hm)
    subst hm0
    simpa using μ₁.no_fixed u
  | succ n ih =>
    intro m hm u
    let d := μ₂.toPerm * μ₁.toPerm
    have hstep1 : ∀ v, d (μ₁.toPerm v) = μ₂.toPerm v := by
      intro v; simp [d, Equiv.Perm.mul_apply, μ₁.apply_apply]
    have hstep_inv : ∀ v, d⁻¹ (μ₁.toPerm v) = μ₁.toPerm (d v) := by
      intro v; exact (fpf_conj_zpow μ₁ μ₂ 1 v).symm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = -1 ∨ 2 ≤ m ∨ m ≤ -2) with
        rfl | rfl | rfl | hm2 | hm2
    · simpa using μ₁.no_fixed u
    · simp only [zpow_one, Equiv.Perm.mul_apply]
      intro h
      have h2 : μ₂.toPerm (μ₁.toPerm u) = μ₁.toPerm u := by
        calc μ₂.toPerm (μ₁.toPerm u)
          _ = μ₁.toPerm (μ₁.toPerm (μ₂.toPerm (μ₁.toPerm u))) := by
              rw [μ₁.apply_apply]
          _ = μ₁.toPerm u := congrArg μ₁.toPerm h
      exact μ₂.no_fixed (μ₁.toPerm u) h2
    · simp only [zpow_neg_one]
      have hd_inv : d⁻¹ = μ₁.toPerm * μ₂.toPerm := by
        simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
      rw [hd_inv, Equiv.Perm.mul_apply, μ₁.apply_apply]
      exact μ₂.no_fixed u
    · intro h
      have hd_conj : ∀ v, d (μ₁.toPerm v) = μ₁.toPerm (d⁻¹ v) := by
        intro v
        have hfv := fpf_conj_zpow μ₁ μ₂ (-1) v
        simpa [d, zpow_neg_one] using hfv.symm
      have h' : μ₁.toPerm ((d ^ (m - 2)) (d u)) = d u := by
        have h1 : (d ^ (m - 2)) (d u) = (d ^ (m - 1)) u := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add_one]; congr 2; omega
        rw [h1]
        have h2 : (d ^ (m - 1)) u = d⁻¹ ((d ^ m) u) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]; congr 2; omega
        calc μ₁.toPerm ((d ^ (m - 1)) u)
          _ = μ₁.toPerm (d⁻¹ ((d ^ m) u)) := congrArg μ₁.toPerm h2
          _ = d (μ₁.toPerm ((d ^ m) u)) := (hd_conj _).symm
          _ = d u := congrArg (⇑d) h
      have habs : (m - 2).natAbs ≤ n := by omega
      exact ih (m - 2) habs (d u) h'
    · intro h
      have h' : μ₁.toPerm ((d ^ (m + 2)) (d⁻¹ u)) = d⁻¹ u := by
        have h1 : (d ^ (m + 2)) (d⁻¹ u) = (d ^ (m + 1)) u := by
          rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]; congr 2; omega
        rw [h1]
        have h2 : (d ^ (m + 1)) u = d ((d ^ m) u) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
        calc μ₁.toPerm ((d ^ (m + 1)) u)
          _ = μ₁.toPerm (d ((d ^ m) u)) := congrArg μ₁.toPerm h2
          _ = d⁻¹ (μ₁.toPerm ((d ^ m) u)) := (hstep_inv _).symm
          _ = d⁻¹ u := congrArg (⇑d⁻¹) h
      have habs : (m + 2).natAbs ≤ n := by omega
      exact ih (m + 2) habs (d⁻¹ u) h'

private def inOrbit (μ₁ μ₂ : FpfInvolution α) (x y : α) : Prop :=
  ∃ j : ℤ, y = ((μ₂.toPerm * μ₁.toPerm) ^ j) x ∨
    y = μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) x)

omit [Fintype α] [LinearOrder α] in
private lemma inOrbit_equivalence (μ₁ μ₂ : FpfInvolution α) :
    Equivalence (inOrbit μ₁ μ₂) where
  refl x := ⟨0, Or.inl (by simp)⟩
  symm := by
    intro x y ⟨j, hj⟩
    rcases hj with rfl | rfl
    · refine ⟨-j, Or.inl ?_⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]
    · refine ⟨j, Or.inr ?_⟩
      rw [fpf_conj_zpow, μ₁.apply_apply, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]
  trans := by
    intro x y z ⟨j, hj⟩ ⟨k, hk⟩
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · exact ⟨k + j, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply])⟩
    · exact ⟨k + j, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply])⟩
    · refine ⟨j - k, Or.inr ?_⟩
      rw [fpf_conj_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, fpf_conj_zpow]
      congr 2; ring
    · refine ⟨j - k, Or.inl ?_⟩
      rw [fpf_conj_zpow, μ₁.apply_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, sub_eq_neg_add, add_comm]

open Classical in
private noncomputable def orbitBase (μ₁ μ₂ : FpfInvolution α) (x : α) : α :=
  (Finset.univ.filter (inOrbit μ₁ μ₂ x)).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (inOrbit_equivalence μ₁ μ₂).refl x⟩⟩

open Classical in
private lemma orbitBase_eq_of_inOrbit (μ₁ μ₂ : FpfInvolution α) {x y : α}
    (h : inOrbit μ₁ μ₂ x y) : orbitBase μ₁ μ₂ x = orbitBase μ₁ μ₂ y := by
  simp only [orbitBase]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(inOrbit_equivalence μ₁ μ₂).trans ((inOrbit_equivalence μ₁ μ₂).symm h),
    (inOrbit_equivalence μ₁ μ₂).trans h⟩

private def isEvenPos (μ₁ μ₂ : FpfInvolution α) (x : α) : Prop :=
  ∃ j : ℤ, x = ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)

private lemma isEvenPos_iff_not_oddPos (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ x ↔
      ¬∃ j : ℤ,
        x = μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) := by
  constructor
  · rintro ⟨j₁, h1⟩ ⟨j₂, h2⟩
    have h12 : ((μ₂.toPerm * μ₁.toPerm) ^ j₁) (orbitBase μ₁ μ₂ x) =
        μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j₂) (orbitBase μ₁ μ₂ x)) :=
      h1.symm.trans h2
    have h3 : μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ (j₁ + j₂))
        (orbitBase μ₁ μ₂ x)) =
        orbitBase μ₁ μ₂ x := by
      rw [zpow_add, Equiv.Perm.mul_apply, fpf_conj_zpow, ← h12,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    exact fpf_zpow_no_fixed μ₁ μ₂ (j₁ + j₂).natAbs (j₁ + j₂) le_rfl
      (orbitBase μ₁ μ₂ x) h3
  · intro hnot
    have hx_in : inOrbit μ₁ μ₂ (orbitBase μ₁ μ₂ x) x := by
      classical
      have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ x)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, (inOrbit_equivalence μ₁ μ₂).refl x⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.univ.filter (inOrbit μ₁ μ₂ x)) hne)).2
      exact (inOrbit_equivalence μ₁ μ₂).symm hm
    rcases hx_in with ⟨j, hj | hj⟩
    · exact ⟨j, hj⟩
    · exact absurd ⟨j, hj⟩ hnot

private lemma isEvenPos_mu1 (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ (μ₁.toPerm x) ↔ ¬isEvenPos μ₁ μ₂ x := by
  have horb : inOrbit μ₁ μ₂ x (μ₁.toPerm x) := ⟨0, Or.inr (by simp)⟩
  have hbase : orbitBase μ₁ μ₂ (μ₁.toPerm x) = orbitBase μ₁ μ₂ x :=
    (orbitBase_eq_of_inOrbit μ₁ μ₂ horb).symm
  rw [isEvenPos_iff_not_oddPos]
  constructor
  · rintro hnot ⟨j, hx⟩
    apply hnot
    refine ⟨j, ?_⟩
    rw [hbase]
    nth_rw 1 [hx]
  · intro hnot ⟨j, hmx⟩
    apply hnot
    refine ⟨j, ?_⟩
    rw [← hbase]
    calc x = μ₁.toPerm (μ₁.toPerm x) := (μ₁.apply_apply x).symm
      _ = μ₁.toPerm (μ₁.toPerm
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)))) :=
        congrArg μ₁.toPerm hmx
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) :=
        μ₁.apply_apply _

private lemma isEvenPos_mu2 (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ (μ₂.toPerm x) ↔ ¬isEvenPos μ₁ μ₂ x := by
  have heq : μ₂.toPerm x = (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) := by
    simp [Equiv.Perm.mul_apply, μ₁.apply_apply]
  have horb : inOrbit μ₁ μ₂ (μ₁.toPerm x) (μ₂.toPerm x) :=
    ⟨1, Or.inl (by simpa using heq)⟩
  have hbase : orbitBase μ₁ μ₂ (μ₂.toPerm x) = orbitBase μ₁ μ₂ (μ₁.toPerm x) :=
    (orbitBase_eq_of_inOrbit μ₁ μ₂ horb).symm
  rw [← isEvenPos_mu1 μ₁ μ₂ x]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j - 1, ?_⟩
    have h2 : (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) =
        ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) := by
      rw [← heq]
      nth_rw 1 [hj]
      rw [hbase]
    have h3 := congrArg (⇑(μ₂.toPerm * μ₁.toPerm)⁻¹) h2
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h3
    rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub] at h3
    exact h3
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    calc μ₂.toPerm x
      _ = (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) := heq
      _ = (μ₂.toPerm * μ₁.toPerm)
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x))) :=
        congrArg (μ₂.toPerm * μ₁.toPerm) hj
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ (j + 1)) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) := by
        rw [add_comm j 1, zpow_one_add]
        rfl
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ (j + 1)) (orbitBase μ₁ μ₂ (μ₂.toPerm x)) := by
        rw [hbase]

private noncomputable def fromFpfPairPerm (μ₁ μ₂ : FpfInvolution α) : Equiv.Perm α :=
  letI := Classical.propDecidable
  { toFun := fun x => if isEvenPos μ₁ μ₂ x then μ₁.toPerm x else μ₂.toPerm x
    invFun := fun x => if isEvenPos μ₁ μ₂ x then μ₂.toPerm x else μ₁.toPerm x
    left_inv := fun x => by
      by_cases hx : isEvenPos μ₁ μ₂ x <;> simp only [hx, ↓reduceIte]
      · have h1 : ¬isEvenPos μ₁ μ₂ (μ₁.toPerm x) :=
          mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx)
        simp [h1, μ₁.apply_apply]
      · have h1 : isEvenPos μ₁ μ₂ (μ₂.toPerm x) := (isEvenPos_mu2 μ₁ μ₂ x).mpr hx
        simp [h1, μ₂.apply_apply]
    right_inv := fun x => by
      by_cases hx : isEvenPos μ₁ μ₂ x <;> simp only [hx, ↓reduceIte]
      · have h1 : ¬isEvenPos μ₁ μ₂ (μ₂.toPerm x) :=
          mt (isEvenPos_mu2 μ₁ μ₂ x).mp (not_not.mpr hx)
        simp [h1, μ₂.apply_apply]
      · have h1 : isEvenPos μ₁ μ₂ (μ₁.toPerm x) := (isEvenPos_mu1 μ₁ μ₂ x).mpr hx
        simp [h1, μ₁.apply_apply] }

private lemma fromFpfPairPerm_support (μ₁ μ₂ : FpfInvolution α) :
    (fromFpfPairPerm μ₁ μ₂).support = Finset.univ := by
  classical
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, fromFpfPairPerm,
    Equiv.coe_fn_mk]
  split_ifs
  · exact μ₁.no_fixed x
  · exact μ₂.no_fixed x

private lemma fromFpfPairPerm_sq_even (μ₁ μ₂ : FpfInvolution α) {x : α}
    (hx : isEvenPos μ₁ μ₂ x) :
    ((fromFpfPairPerm μ₁ μ₂) ^ 2) x = (μ₂.toPerm * μ₁.toPerm) x := by
  classical
  have h1 : fromFpfPairPerm μ₁ μ₂ x = μ₁.toPerm x := by
    simp [fromFpfPairPerm, hx]
  have h2 : ¬isEvenPos μ₁ μ₂ (μ₁.toPerm x) :=
    mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx)
  have h3 : fromFpfPairPerm μ₁ μ₂ (μ₁.toPerm x) = μ₂.toPerm (μ₁.toPerm x) := by
    simp [fromFpfPairPerm, h2]
  rw [pow_two, Equiv.Perm.mul_apply, h1, h3, Equiv.Perm.mul_apply]

private lemma fromFpfPairPerm_sameCycle_iff (μ₁ μ₂ : FpfInvolution α) (x y : α) :
    (fromFpfPairPerm μ₁ μ₂).SameCycle x y ↔ inOrbit μ₁ μ₂ x y := by
  let σ := fromFpfPairPerm μ₁ μ₂
  let d := μ₂.toPerm * μ₁.toPerm
  have hstep_in : ∀ u, inOrbit μ₁ μ₂ u (σ u) := by
    intro u
    classical
    change inOrbit μ₁ μ₂ u
      (if isEvenPos μ₁ μ₂ u then μ₁.toPerm u else μ₂.toPerm u)
    split_ifs
    · exact ⟨0, Or.inr (by simp)⟩
    · have h : μ₂.toPerm u = μ₁.toPerm (d⁻¹ u) := by
        simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq, Equiv.Perm.mul_apply, μ₁.apply_apply]
      refine ⟨-1, Or.inr ?_⟩
      change μ₂.toPerm u = μ₁.toPerm ((d ^ (-1 : ℤ)) u)
      rw [zpow_neg_one]
      exact h
  have hzpow_in : ∀ (k : ℤ) u, inOrbit μ₁ μ₂ u ((σ ^ k) u) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; exact (inOrbit_equivalence μ₁ μ₂).refl u
    | succ n ih =>
      intro u
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
      exact (inOrbit_equivalence μ₁ μ₂).trans (ih u) (hstep_in _)
    | pred n ih =>
      intro u
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv :
          inOrbit μ₁ μ₂ (σ⁻¹ ((σ ^ (-(n : ℤ))) u)) ((σ ^ (-(n : ℤ))) u) := by
        simpa using hstep_in (σ⁻¹ ((σ ^ (-(n : ℤ))) u))
      exact (inOrbit_equivalence μ₁ μ₂).trans (ih u)
        ((inOrbit_equivalence μ₁ μ₂).symm hinv)
  constructor
  · rintro ⟨k, rfl⟩
    exact hzpow_in k x
  · intro hxy
    have hbase : orbitBase μ₁ μ₂ x = orbitBase μ₁ μ₂ y :=
      orbitBase_eq_of_inOrbit μ₁ μ₂ hxy
    have hfrom_base : ∀ z, σ.SameCycle (orbitBase μ₁ μ₂ z) z := by
      intro z
      have hz_in : inOrbit μ₁ μ₂ (orbitBase μ₁ μ₂ z) z := by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ z)).Nonempty :=
          ⟨z, Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, (inOrbit_equivalence μ₁ μ₂).refl z⟩⟩
        have hm := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ z)) hne)).2
        exact (inOrbit_equivalence μ₁ μ₂).symm hm
      have horb_idem : ∀ w,
          orbitBase μ₁ μ₂ (orbitBase μ₁ μ₂ w) = orbitBase μ₁ μ₂ w := fun w => by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ w)).Nonempty :=
          ⟨w, Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, (inOrbit_equivalence μ₁ μ₂).refl w⟩⟩
        have hw := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ w)) hne)).2
        exact (orbitBase_eq_of_inOrbit μ₁ μ₂ hw).symm
      have hd_zpow_even :
          ∀ (j : ℤ) w, isEvenPos μ₁ μ₂ w → isEvenPos μ₁ μ₂ ((d ^ j) w) := by
        rintro j w ⟨k, hk⟩
        refine ⟨j + k, ?_⟩
        rw [← orbitBase_eq_of_inOrbit μ₁ μ₂ (x := w) ⟨j, Or.inl rfl⟩]
        conv_lhs => rw [hk]
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
      have hdz : ∀ (k : ℤ) u, isEvenPos μ₁ μ₂ u → (d ^ k) u = (σ ^ (2 * k)) u := by
        intro k
        induction k using Int.induction_on with
        | zero => intro u _; simp
        | succ n ih =>
          intro u hu
          have hdn : isEvenPos μ₁ μ₂ ((d ^ (n : ℤ)) u) := hd_zpow_even n u hu
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih u hu,
            ← fromFpfPairPerm_sq_even μ₁ μ₂ (ih u hu ▸ hdn)]
          rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply]
          simp [σ, zpow_ofNat]
        | pred n ih =>
          intro u hu
          have hstep : d⁻¹ ((σ ^ (2 * -(n : ℤ))) u) = (σ ^ (2 * (-(n : ℤ) - 1))) u := by
            have hdn : isEvenPos μ₁ μ₂ ((d ^ (-(n : ℤ))) u) :=
              hd_zpow_even (-(n : ℤ)) u hu
            have hdn1 : isEvenPos μ₁ μ₂ (d⁻¹ ((d ^ (-(n : ℤ))) u)) := by
              simpa [zpow_neg_one] using hd_zpow_even (-1) ((d ^ (-(n : ℤ))) u) hdn
            have hsq := fromFpfPairPerm_sq_even μ₁ μ₂ hdn1
            have hsq' : (σ ^ 2) (d⁻¹ ((d ^ (-(n : ℤ))) u)) = (d ^ (-(n : ℤ))) u := by
              rw [hsq]; simp [d]
            have hinv2 := congrArg (σ ^ (-2 : ℤ)) hsq'
            have h0 : (-2 : ℤ) + (2 : ℕ) = 0 := by norm_num
            rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, h0, zpow_zero] at hinv2
            change d⁻¹ ((d ^ (-(n : ℤ))) u) = (σ ^ (-2 : ℤ)) ((d ^ (-(n : ℤ))) u) at hinv2
            rw [← ih u hu, hinv2, ih u hu, ← Equiv.Perm.mul_apply, ← zpow_add]
            congr 2; ring
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih u hu, hstep]
          congr 2; ring
      have hb_even : isEvenPos μ₁ μ₂ (orbitBase μ₁ μ₂ z) := ⟨0, by simp [horb_idem]⟩
      rcases hz_in with ⟨j, hz_eq | hz_eq⟩
      · exact ⟨2 * j, by rw [← hdz j _ hb_even, ← hz_eq]⟩
      · have h1 : σ (((d ^ j) (orbitBase μ₁ μ₂ z))) =
            μ₁.toPerm (((d ^ j) (orbitBase μ₁ μ₂ z))) := by
          classical
          have hdj_even : isEvenPos μ₁ μ₂ ((d ^ j) (orbitBase μ₁ μ₂ z)) :=
            hd_zpow_even j (orbitBase μ₁ μ₂ z) hb_even
          simp [σ, fromFpfPairPerm, hdj_even]
        exact ⟨2 * j + 1, by
          rw [add_comm (2 * j) 1, zpow_one_add, Equiv.Perm.mul_apply,
            ← hdz j (orbitBase μ₁ μ₂ z) hb_even, h1, ← hz_eq]⟩
    exact (hfrom_base x).symm.trans (hbase ▸ hfrom_base y)

private lemma fromFpfPairPerm_even_cycles (μ₁ μ₂ : FpfInvolution α) (x : α) :
    Even (((fromFpfPairPerm μ₁ μ₂).cycleOf x).support.card) := by
  classical
  let σ := fromFpfPairPerm μ₁ μ₂
  have hsupp : σ.support = Finset.univ := fromFpfPairPerm_support μ₁ μ₂
  let S := (σ.cycleOf x).support
  let S_even := S.filter (fun y => isEvenPos μ₁ μ₂ y)
  let S_odd := S.filter (fun y => ¬isEvenPos μ₁ μ₂ y)
  have hcard : S.card = S_even.card + S_odd.card := by
    simp only [S_even, S_odd, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ y, ((if isEvenPos μ₁ μ₂ y then 1 else 0) +
        if ¬isEvenPos μ₁ μ₂ y then 1 else 0) = 1 := fun y => by split_ifs <;> rfl
    simp_rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hbij : S_even.card = S_odd.card := by
    refine Finset.card_bij (fun y _ => μ₁.toPerm y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨?_, mt (isEvenPos_mu1 μ₁ μ₂ y).mp (not_not.mpr hy.2)⟩
      rw [mem_cycleOf_support_iff hsupp] at hy ⊢
      exact hy.1.trans ((fromFpfPairPerm_sameCycle_iff μ₁ μ₂ y (μ₁.toPerm y)).mpr
        ⟨0, Or.inr (by simp)⟩)
    · intro y₁ _ y₂ _ h
      exact μ₁.toPerm.injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨μ₁.toPerm z, Finset.mem_filter.mpr ⟨?_, ?_⟩, μ₁.apply_apply z⟩
      · rw [mem_cycleOf_support_iff hsupp] at hz ⊢
        exact hz.1.trans ((fromFpfPairPerm_sameCycle_iff μ₁ μ₂ z (μ₁.toPerm z)).mpr
          ⟨0, Or.inr (by simp)⟩)
      · exact (isEvenPos_mu1 μ₁ μ₂ z).mpr hz.2
  rw [hcard, hbij, ← two_mul]
  exact even_two_mul _

private noncomputable def fromFpfPair (p : FpfInvolution α × FpfInvolution α) :
    EvenCyclePerm α :=
  ⟨fromFpfPairPerm p.1 p.2, fromFpfPairPerm_support p.1 p.2,
    fromFpfPairPerm_even_cycles p.1 p.2⟩

private lemma even_cycleIdx_fromFpfPair (μ₁ μ₂ : FpfInvolution α) (x : α) :
    Even (cycleIdx (fromFpfPairPerm_support μ₁ μ₂) x) ↔ isEvenPos μ₁ μ₂ x := by
  let σ := fromFpfPairPerm μ₁ μ₂
  have hsupp := fromFpfPairPerm_support μ₁ μ₂
  have heven := fromFpfPairPerm_even_cycles μ₁ μ₂
  have hmin : ∀ z, cycleMin hsupp z = orbitBase μ₁ μ₂ z := by
    intro z
    classical
    simp only [cycleMin, orbitBase]
    congr 1
    ext y
    rw [mem_cycleOf_support_iff hsupp, Finset.mem_filter, fromFpfPairPerm_sameCycle_iff]
    simp
  have hind : ∀ n : ℕ, ∀ y : α, cycleIdx hsupp y = n →
      (Even n ↔ isEvenPos μ₁ μ₂ y) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy_min : y = cycleMin hsupp y := by
        simpa [hy] using (cycleIdx_spec hsupp y).symm
      have horb_idem :
          orbitBase μ₁ μ₂ (orbitBase μ₁ μ₂ y) = orbitBase μ₁ μ₂ y := by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ y)).Nonempty :=
          ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_univ y, (inOrbit_equivalence μ₁ μ₂).refl y⟩⟩
        have hy_mem := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ y)) hne)).2
        exact (orbitBase_eq_of_inOrbit μ₁ μ₂ hy_mem).symm
      rw [hy_min, hmin y]
      exact ⟨fun _ => ⟨0, by simp [horb_idem]⟩, fun _ => Even.zero⟩
    | succ n ih =>
      intro y hy
      let y_prev := σ⁻¹ y
      have hsc : σ.SameCycle y_prev y := ⟨1, by simp [y_prev]⟩
      have hcard : (σ.cycleOf y_prev).support.card = (σ.cycleOf y).support.card :=
        by rw [hsc.cycleOf_eq]
      have hmin_prev : cycleMin hsupp y_prev = cycleMin hsupp y :=
        cycleMin_eq_of_sameCycle hsupp hsc
      have hlt_y := cycleIdx_lt hsupp y
      change cycleIdx hsupp y < (σ.cycleOf y).support.card at hlt_y
      have hn_lt : n < (σ.cycleOf y_prev).support.card := by omega
      have hpow : (σ ^ n) (cycleMin hsupp y_prev) = y_prev := by
        have h1 : σ ((σ ^ n) (cycleMin hsupp y)) = y := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hy, cycleIdx_spec]
        rw [hmin_prev]
        exact Equiv.Perm.eq_inv_iff_eq.mpr h1
      have hprev_idx : cycleIdx hsupp y_prev = n :=
        (cycleIdx_eq_of_lt hsupp hn_lt hpow).symm
      have ih_prev := ih y_prev hprev_idx
      have hy_eq : y = σ y_prev := by simp [y_prev]
      have hflip_idx : Even (cycleIdx hsupp y) ↔ ¬Even (cycleIdx hsupp y_prev) := by
        rw [hy_eq]
        exact even_cycleIdx_apply hsupp heven y_prev
      have hflip_pos : isEvenPos μ₁ μ₂ y ↔ ¬isEvenPos μ₁ μ₂ y_prev := by
        classical
        rw [hy_eq]
        change isEvenPos μ₁ μ₂
          (if isEvenPos μ₁ μ₂ y_prev then μ₁.toPerm y_prev else μ₂.toPerm y_prev) ↔ _
        split_ifs with hp
        · simp [isEvenPos_mu1, hp]
        · simp [isEvenPos_mu2, hp]
      rw [← hy, hflip_idx, hflip_pos, hprev_idx, ih_prev]
  exact hind (cycleIdx hsupp x) x rfl

open Classical in
private noncomputable def evenCycleEquivFpfPair :
    EvenCyclePerm α ≃ FpfInvolution α × FpfInvolution α where
  toFun := toFpfPair
  invFun := fromFpfPair
  left_inv σ := by
    let p := toFpfPair σ
    let μ₁ := p.1
    let μ₂ := p.2
    let hsupp := σ.2.1
    let heven := σ.2.2
    have hstep_sc :
        ∀ u, σ.1.SameCycle u (μ₁.toPerm u) ∧ σ.1.SameCycle u (μ₂.toPerm u) := by
      intro u
      constructor
      · change σ.1.SameCycle u (if Even (cycleIdx hsupp u) then σ.1 u else σ.1⁻¹ u)
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      · change σ.1.SameCycle u (if Even (cycleIdx hsupp u) then σ.1⁻¹ u else σ.1 u)
        split_ifs
        · exact ⟨-1, by simp⟩
        · exact ⟨1, by simp⟩
    have horb_eq : ∀ x y, inOrbit μ₁ μ₂ x y ↔ σ.1.SameCycle x y := by
      intro x y
      constructor
      · rintro ⟨j, rfl | rfl⟩
        · induction j using Int.induction_on with
          | zero => simp; rfl
          | succ n ih =>
            rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
            exact ih.trans ((hstep_sc _).1.trans (hstep_sc _).2)
          | pred n ih =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ = μ₁.toPerm * μ₂.toPerm := by
              simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
            rw [hd_inv, Equiv.Perm.mul_apply]
            exact ih.trans ((hstep_sc _).2.trans (hstep_sc _).1)
        · have h1 : σ.1.SameCycle x (((μ₂.toPerm * μ₁.toPerm) ^ j) x) := by
            induction j using Int.induction_on with
            | zero => simp; rfl
            | succ n ih =>
              rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
              exact ih.trans ((hstep_sc _).1.trans (hstep_sc _).2)
            | pred n ih =>
              rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
              have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ = μ₁.toPerm * μ₂.toPerm := by
                simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
              rw [hd_inv, Equiv.Perm.mul_apply]
              exact ih.trans ((hstep_sc _).2.trans (hstep_sc _).1)
          exact h1.trans (hstep_sc _).1
      · rintro ⟨k, rfl⟩
        have hstep_in : ∀ u, inOrbit μ₁ μ₂ u (σ.1 u) := by
          intro u
          by_cases hu : Even (cycleIdx hsupp u)
          · have hmu : μ₁.toPerm u = σ.1 u := by simp [μ₁, p, toFpfPair, hu]
            exact hmu ▸ ⟨0, Or.inr (by simp)⟩
          · have hmu : μ₂.toPerm u = σ.1 u := by simp [μ₂, p, toFpfPair, hu]
            have hd_inv : μ₂.toPerm u = μ₁.toPerm ((μ₂.toPerm * μ₁.toPerm)⁻¹ u) := by
              simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq,
                Equiv.Perm.mul_apply, μ₁.apply_apply]
            rw [← hmu, hd_inv]
            exact ⟨-1, Or.inr (by simp)⟩
        induction k using Int.induction_on with
        | zero => exact (inOrbit_equivalence μ₁ μ₂).refl x
        | succ n ih =>
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
          exact (inOrbit_equivalence μ₁ μ₂).trans ih (hstep_in _)
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          have hinv : inOrbit μ₁ μ₂
              (σ.1⁻¹ ((σ.1 ^ (-(n : ℤ))) x)) ((σ.1 ^ (-(n : ℤ))) x) := by
            simpa using hstep_in (σ.1⁻¹ ((σ.1 ^ (-(n : ℤ))) x))
          exact (inOrbit_equivalence μ₁ μ₂).trans ih
            ((inOrbit_equivalence μ₁ μ₂).symm hinv)
    have hbase_eq : ∀ x, orbitBase μ₁ μ₂ x = cycleMin hsupp x := by
      intro x
      classical
      simp only [orbitBase, cycleMin]
      congr 1
      ext y
      rw [Finset.mem_filter, mem_cycleOf_support_iff hsupp, horb_eq]
      simp
    have hpos_iff : ∀ x, isEvenPos μ₁ μ₂ x ↔ Even (cycleIdx hsupp x) := by
      intro x
      have hd_even : ∀ (j : ℤ) u, Even (cycleIdx hsupp u) →
          Even (cycleIdx hsupp (((μ₂.toPerm * μ₁.toPerm) ^ j) u)) := by
        have hd1 : ∀ u, Even (cycleIdx hsupp u) →
            Even (cycleIdx hsupp ((μ₂.toPerm * μ₁.toPerm) u)) := by
          intro u hu
          have h1 : μ₁.toPerm u = σ.1 u := by simp [μ₁, p, toFpfPair, hu]
          have hnot : ¬Even (cycleIdx hsupp (σ.1 u)) :=
            mt (even_cycleIdx_apply hsupp heven u).mp (not_not.mpr hu)
          have h2 : μ₂.toPerm (σ.1 u) = σ.1 (σ.1 u) := by simp [μ₂, p, toFpfPair, hnot]
          rw [Equiv.Perm.mul_apply, h1, h2, even_cycleIdx_apply hsupp heven,
            even_cycleIdx_apply hsupp heven]
          simpa using hu
        have hd_neg1 : ∀ u, Even (cycleIdx hsupp u) →
            Even (cycleIdx hsupp ((μ₂.toPerm * μ₁.toPerm)⁻¹ u)) := by
          intro u hu
          have h1 : (μ₂.toPerm * μ₁.toPerm) ((μ₂.toPerm * μ₁.toPerm)⁻¹ u) = u := by
            simp
          -- If ¬ Even (cycleIdx (d⁻¹ u)), then μ₁ (d⁻¹ u) = σ⁻¹ (d⁻¹ u)
          have hmu2 : μ₂.toPerm u = σ.1⁻¹ u := by simp [μ₂, p, toFpfPair, hu]
          have hnot : ¬Even (cycleIdx hsupp (σ.1⁻¹ u)) := by
            rw [even_cycleIdx_inv_apply hsupp heven u]; exact not_not.mpr hu
          have hmu1 : μ₁.toPerm (σ.1⁻¹ u) = σ.1⁻¹ (σ.1⁻¹ u) := by
            change (if Even (cycleIdx hsupp (σ.1⁻¹ u))
              then σ.1 (σ.1⁻¹ u) else σ.1⁻¹ (σ.1⁻¹ u)) =
              σ.1⁻¹ (σ.1⁻¹ u)
            rw [if_neg hnot]
          have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ u = μ₁.toPerm (μ₂.toPerm u) := by
            simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq, Equiv.Perm.mul_apply]
          rw [hd_inv, hmu2, hmu1, even_cycleIdx_inv_apply hsupp heven,
            even_cycleIdx_inv_apply hsupp heven]
          simpa using hu
        intro j
        induction j using Int.induction_on with
        | zero => intro u hu; simpa using hu
        | succ n ih =>
          intro u hu
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
          exact hd1 _ (ih u hu)
        | pred n ih =>
          intro u hu
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          exact hd_neg1 _ (ih u hu)
      have hb_even : Even (cycleIdx hsupp (cycleMin hsupp x)) := by
        have hpos : 0 < (σ.1.cycleOf (cycleMin hsupp x)).support.card := by
          exact Finset.card_pos.mpr ⟨cycleMin hsupp x,
            (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
        have hcm : (σ.1 ^ 0) (cycleMin hsupp (cycleMin hsupp x)) = cycleMin hsupp x := by
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          exact cycleMin_eq_of_sameCycle hsupp (cycleMin_sameCycle hsupp x)
        have h0 : cycleIdx hsupp (cycleMin hsupp x) = 0 :=
          (cycleIdx_eq_of_lt hsupp hpos hcm).symm
        rw [h0]
        exact Even.zero
      constructor
      · rintro ⟨j, hj⟩
        rw [hj, hbase_eq]
        exact hd_even j (cycleMin hsupp x) hb_even
      · intro hx
        by_contra hnot
        rw [isEvenPos_iff_not_oddPos, not_not] at hnot
        obtain ⟨j, hj⟩ := hnot
        have hdj_even : Even (cycleIdx hsupp
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x))) := by
          rw [hbase_eq]
          exact hd_even j (cycleMin hsupp x) hb_even
        have hmu1 : μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) =
            σ.1 (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) := by
          change (if Even (cycleIdx hsupp _) then σ.1 _ else σ.1⁻¹ _) = σ.1 _
          rw [if_pos hdj_even]
        rw [hj, hmu1, even_cycleIdx_apply hsupp heven] at hx
        exact hx hdj_even
    ext x
    classical
    change (if isEvenPos μ₁ μ₂ x then μ₁.toPerm x else μ₂.toPerm x) = σ.1 x
    rw [hpos_iff x]
    by_cases hx : Even (cycleIdx hsupp x)
    · simp [hx, μ₁, p, toFpfPair]
    · simp [hx, μ₂, p, toFpfPair]
  right_inv p := by
    rcases p with ⟨μ₁, μ₂⟩
    ext x
    · dsimp [toFpfPair, fromFpfPair]
      rw [if_congr (even_cycleIdx_fromFpfPair μ₁ μ₂ x) rfl rfl]
      by_cases hx : isEvenPos μ₁ μ₂ x
      · simp [hx, fromFpfPairPerm]
      · simp [hx, fromFpfPairPerm]
    · dsimp [toFpfPair, fromFpfPair]
      rw [if_congr (even_cycleIdx_fromFpfPair μ₁ μ₂ x) rfl rfl]
      by_cases hx : isEvenPos μ₁ μ₂ x
      · simp [hx, fromFpfPairPerm]
      · simp [hx, fromFpfPairPerm]

/-- For a skew-symmetric matrix `A`, `(pfaffian A) ^ 2 = A.det`. -/
theorem pfaffian_sq_eq_det {R : Type*} [CommRing R] {A : Matrix α α R}
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    (pfaffian A) ^ 2 = A.det := by
  classical
  rw [pfaffian, sq, Finset.sum_mul_sum, det_eq_sum_evenCycle hdiag hskew]
  have hsum_even :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α =>
          σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card),
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x)) =
      ∑ σ : EvenCyclePerm α, Equiv.Perm.sign σ.1 • ∏ x : α, A x (σ.1 x) := by
    refine Finset.sum_bij
      (fun σ hσ => (⟨σ, (Finset.mem_filter.mp hσ).2⟩ : EvenCyclePerm α))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun σ _ => ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_even, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv evenCycleEquivFpfPair.symm
      (fun p : FpfInvolution α × FpfInvolution α =>
        (p.1.sign • ∏ q ∈ p.1.pairs, A q.1 q.2) *
          (p.2.sign • ∏ q ∈ p.2.pairs, A q.1 q.2))
      (fun σ : EvenCyclePerm α => Equiv.Perm.sign σ.1 • ∏ x : α, A x (σ.1 x)) ?_
  rintro ⟨μ₁, μ₂⟩
  change (μ₁.sign • ∏ q ∈ μ₁.pairs, A q.1 q.2) *
      (μ₂.sign • ∏ q ∈ μ₂.pairs, A q.1 q.2) =
    Equiv.Perm.sign (fromFpfPairPerm μ₁ μ₂) •
      ∏ x : α, A x (fromFpfPairPerm μ₁ μ₂ x)
  let σ := fromFpfPairPerm μ₁ μ₂
  let evenHalf : Finset α := Finset.univ.filter (fun x => isEvenPos μ₁ μ₂ x)
  let oddHalf : Finset α := Finset.univ.filter (fun x => ¬isEvenPos μ₁ μ₂ x)
  have hhalf_card : evenHalf.card = oddHalf.card := by
    refine Finset.card_bij (fun x _ => μ₁.toPerm x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx.2)⟩
    · intro x₁ _ x₂ _ h; exact μ₁.toPerm.injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨μ₁.toPerm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isEvenPos_mu1 μ₁ μ₂ y).mpr hy.2⟩, μ₁.apply_apply y⟩
  have hcard_univ : Fintype.card α = 2 * evenHalf.card := by
    have hsum : evenHalf.card + oddHalf.card = Fintype.card α := by
      simp only [evenHalf, oddHalf, Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x, ((if isEvenPos μ₁ μ₂ x then 1 else 0) +
          if ¬isEvenPos μ₁ μ₂ x then 1 else 0) = 1 := fun x => by split_ifs <;> rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  let m := evenHalf.card
  let hev : evenHalf ≃ Fin m := evenHalf.equivFin
  let e₁ : Fin m × Fin 2 ≃ α :=
    { toFun := fun ⟨k, j⟩ => if j = 0 then (hev.symm k).1 else μ₁.toPerm (hev.symm k).1
      invFun := fun x =>
        if hx : x ∈ evenHalf then (hev ⟨x, hx⟩, 0)
        else
          have hmx : μ₁.toPerm x ∈ evenHalf := by
            rw [Finset.mem_filter] at hx ⊢
            have hnot : ¬isEvenPos μ₁ μ₂ x := fun h => hx ⟨Finset.mem_univ x, h⟩
            exact ⟨Finset.mem_univ _, (isEvenPos_mu1 μ₁ μ₂ x).mpr hnot⟩
          (hev ⟨μ₁.toPerm x, hmx⟩, 1)
      left_inv := by
        rintro ⟨k, j⟩
        fin_cases j
        · have hk : (hev.symm k).1 ∈ evenHalf := (hev.symm k).2
          simp [hk]
        · have hk : μ₁.toPerm (hev.symm k).1 ∉ evenHalf := by
            rw [Finset.mem_filter, not_and]
            intro _
            exact mt (isEvenPos_mu1 μ₁ μ₂ (hev.symm k).1).mp
              (not_not.mpr (Finset.mem_filter.mp (hev.symm k).2).2)
          simp [hk, μ₁.apply_apply]
      right_inv := by
        intro x
        by_cases hx : x ∈ evenHalf <;> simp [hx, μ₁.apply_apply] }
  let e₂ : Fin m × Fin 2 ≃ α := e₁.trans σ
  have he1_pair : ∀ k, μ₁.toPerm (e₁ (k, 0)) = e₁ (k, 1) := fun k => rfl
  have he2_pair : ∀ k, μ₂.toPerm (e₂ (k, 0)) = e₂ (k, 1) := by
    intro k
    have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
    have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
    have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
      simp [σ, fromFpfPairPerm, hpos0]
    have hpos1 : ¬isEvenPos μ₁ μ₂ (e₁ (k, 1)) := by
      change ¬isEvenPos μ₁ μ₂ (μ₁.toPerm (e₁ (k, 0)))
      exact mt (isEvenPos_mu1 μ₁ μ₂ (e₁ (k, 0))).mp (not_not.mpr hpos0)
    have hσ1 : σ (e₁ (k, 1)) = μ₂.toPerm (e₁ (k, 1)) := by
      simp [σ, fromFpfPairPerm, hpos1]
    simp only [e₂, Equiv.trans_apply]
    change μ₂.toPerm (σ (e₁ (k, 0))) = σ (e₁ (k, 1))
    rw [hσ0, hσ1]
    rfl
  have hm1 : m = μ₁.pairs.card := by
    have := μ₁.card_eq_two_mul_pairs
    omega
  have hm2 : m = μ₂.pairs.card := by
    have := μ₂.card_eq_two_mul_pairs
    omega
  have hterm1 := pfaffian_term_eq_of_equiv hskew μ₁ m hcard_univ e₁ he1_pair
  have hterm2 := pfaffian_term_eq_of_equiv hskew μ₂ m hcard_univ e₂ he2_pair
  rw [← hterm1, ← hterm2, smul_mul_smul_comm]
  have hsign_prod :
      Equiv.Perm.sign ((stdEquiv α m hcard_univ).symm.trans e₁) *
        Equiv.Perm.sign ((stdEquiv α m hcard_univ).symm.trans e₂) =
          Equiv.Perm.sign σ := by
    let π₁ : Equiv.Perm α := (stdEquiv α m hcard_univ).symm.trans e₁
    let π₂ : Equiv.Perm α := (stdEquiv α m hcard_univ).symm.trans e₂
    have hmul : π₂ = σ * π₁ := rfl
    have hsq1 : Equiv.Perm.sign π₁ * Equiv.Perm.sign π₁ = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign π₁) with
      | inl h => simp [h]
      | inr h => simp [h]
    change Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ = Equiv.Perm.sign σ
    rw [hmul, map_mul, mul_left_comm, hsq1, mul_one]
  have hprod_eq :
      (∏ k : Fin m, A (e₁ (k, 0)) (e₁ (k, 1))) *
        (∏ k : Fin m, A (e₂ (k, 0)) (e₂ (k, 1))) =
          ∏ x : α, A x (σ x) := by
    have h1 : ∀ k : Fin m,
        A (e₁ (k, 0)) (e₁ (k, 1)) = A (e₁ (k, 0)) (σ (e₁ (k, 0))) := by
      intro k
      have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
      have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
      have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
        simp [σ, fromFpfPairPerm, hpos0]
      rw [hσ0]
      rfl
    have h2 : ∀ k : Fin m,
        A (e₂ (k, 0)) (e₂ (k, 1)) = A (e₁ (k, 1)) (σ (e₁ (k, 1))) := by
      intro k
      have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
      have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
      have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
        simp [σ, fromFpfPairPerm, hpos0]
      simp only [e₂, Equiv.trans_apply]
      rw [hσ0]
      rfl
    simp_rw [h1, h2]
    have hpair : (∏ k : Fin m, A (e₁ (k, 0)) (σ (e₁ (k, 0)))) *
        (∏ k : Fin m, A (e₁ (k, 1)) (σ (e₁ (k, 1)))) =
        ∏ p : Fin m × Fin 2, A (e₁ p) (σ (e₁ p)) := by
      rw [Fintype.prod_prod_type]
      simp_rw [Fin.prod_univ_two]
      rw [Finset.prod_mul_distrib]
    rw [hpair]
    exact Fintype.prod_equiv e₁ (fun p => A (e₁ p) (σ (e₁ p)))
      (fun x => A x (σ x)) (fun _ => rfl)
  rw [hsign_prod, hprod_eq]

lemma RingHom.map_pfaffian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix α α R) :
    f (pfaffian A) = pfaffian (A.map f) := by
  simp only [pfaffian, Units.smul_def, zsmul_eq_mul, map_sum, map_mul, map_intCast, map_prod,
    Matrix.map_apply]

/-- For a skew-symmetric matrix `J0 : Matrix α α ℚ` with `J0 * J0 = -1`,
`pfaffian J0 = 1 ∨ pfaffian J0 = -1`. -/
theorem pfaffian_J0 {J0 : Matrix α α ℚ} (hdiag : ∀ i, J0 i i = 0)
    (hskew : ∀ i j, J0 i j = -J0 j i) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card α)) :
    pfaffian J0 = 1 ∨ pfaffian J0 = -1 := by
  have hdet_sq : (J0.det) ^ 2 = 1 := by
    calc (J0.det) ^ 2 = J0.det * J0.det := sq _
      _ = (J0 * J0).det := (Matrix.det_mul J0 J0).symm
      _ = (-1 : Matrix α α ℚ).det := by rw [hsq]
      _ = (-1 : ℚ) ^ Fintype.card α * (1 : Matrix α α ℚ).det := Matrix.det_neg 1
      _ = 1 := by rw [Matrix.det_one, mul_one, heven.neg_one_pow]
  have hpf4 : (pfaffian J0) ^ 4 = 1 := by
    calc (pfaffian J0) ^ 4 = ((pfaffian J0) ^ 2) ^ 2 := by ring
      _ = (J0.det) ^ 2 := by rw [pfaffian_sq_eq_det hdiag hskew]
      _ = 1 := hdet_sq
  have hpf2 : (pfaffian J0) ^ 2 = 1 := by
    have h0 : ((pfaffian J0) ^ 2 - 1) * ((pfaffian J0) ^ 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exfalso
      have hpos : (0 : ℚ) ≤ (pfaffian J0) ^ 2 := sq_nonneg _
      linarith
  have h0 : (pfaffian J0 - 1) * (pfaffian J0 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end PfaffianDet

end Pfaffian

section SignedTranslations

/-- The vector space `𝔽₂^s = (Fin s → ZMod 2)`. -/
abbrev 𝔽₂ (s : ℕ) := Fin s → ZMod 2

private lemma zmod2_add_self {s : ℕ} (x : 𝔽₂ s) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma zmod2_eq_add_iff {s : ℕ} (x y v : 𝔽₂ s) : x = y + v ↔ y = x + v := by
  constructor <;> rintro rfl
  · rw [add_assoc, zmod2_add_self, add_zero]
  · rw [add_assoc, zmod2_add_self, add_zero]

private lemma neg_one_pow_zmod_add (u v : ZMod 2) :
    (-1 : ℚ) ^ (u + v).val = (-1 : ℚ) ^ u.val * (-1 : ℚ) ^ v.val := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2).val = 0 := by decide
  rcases hz u with rfl | rfl <;> rcases hz v with rfl | rfl <;>
    simp only [add_zero, zero_add, h0, h1, h2] <;> norm_num

private lemma neg_one_pow_zmod_add_one (u : ZMod 2) :
    (-1 : ℚ) ^ (u + 1).val = -((-1 : ℚ) ^ u.val) := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2).val = 0 := by decide
  rcases hz u with rfl | rfl <;>
    simp only [zero_add, h0, h1, h2] <;> norm_num

/-- Signed translation matrix `W(a, β)` on `𝔽₂ s` over `ℚ`:
`(W a β) x y = (-1)^(β x).val` if `y = x + a`, and `0` otherwise. -/
def W {s : ℕ} (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  Matrix.of fun x y => if y = x + a then (-1 : ℚ) ^ (β x).val else 0

@[local simp] lemma W_apply {s : ℕ} (a : 𝔽₂ s)
    (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x y : 𝔽₂ s) :
    W a β x y = if y = x + a then (-1 : ℚ) ^ (β x).val else 0 := rfl

lemma W_diag_zero {s : ℕ} {a : 𝔽₂ s} (ha : a ≠ 0)
    (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x : 𝔽₂ s) :
    W a β x x = 0 := by
  have hne : x ≠ x + a :=
    fun h => ha (by simpa using (add_left_cancel (a := x) (by simpa using h)).symm)
  simp [W, hne]

lemma W_skew {s : ℕ} {a : 𝔽₂ s}
    {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hβ : β a = 1) (x y : 𝔽₂ s) :
    W a β x y = -W a β y x := by
  by_cases h : y = x + a
  · have h' : x = y + a := (zmod2_eq_add_iff x y a).mpr h
    simp only [W, Matrix.of_apply]
    rw [if_pos h, if_pos h', h, map_add, hβ, neg_one_pow_zmod_add_one, neg_neg]
  · have h' : ¬(x = y + a) := fun hc => h ((zmod2_eq_add_iff x y a).mp hc)
    simp only [W, Matrix.of_apply]
    rw [if_neg h, if_neg h', neg_zero]

lemma W_mul {s : ℕ} (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W a β * W c γ = ((-1 : ℚ) ^ (γ a).val) • W (a + c) (β + γ) := by
  ext x y
  simp only [Matrix.mul_apply, W_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x + a)]
  · by_cases hy : y = x + a + c
    · have hy' : y = x + (a + c) := by simpa [add_assoc] using hy
      rw [if_pos rfl, if_pos hy, if_pos hy']
      simp only [LinearMap.add_apply, map_add, neg_one_pow_zmod_add]
      ring
    · have hy' : y ≠ x + (a + c) := fun h => hy (by simpa [add_assoc] using h)
      rw [if_pos rfl, if_neg hy, if_neg hy']
      simp
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma W_zero_zero {s : ℕ} : W (0 : 𝔽₂ s) (0 : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) = 1 := by
  ext x y
  by_cases h : y = x <;> simp [W, Matrix.one_apply, h, eq_comm]

lemma W_comm {s : ℕ} (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W a β * W c γ = ((-1 : ℚ) ^ (β c + γ a).val) • (W c γ * W a β) := by
  rw [W_mul, W_mul, smul_smul, add_comm c a, add_comm γ β, neg_one_pow_zmod_add (β c) (γ a)]
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hbc : (-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (β c).val = 1 := by
    have hlt : (β c).val < 2 := ZMod.val_lt (β c)
    interval_cases (β c).val <;> norm_num
  calc (-1 : ℚ) ^ (γ a).val * W (a + c) (β + γ) x y
    _ = (-1 : ℚ) ^ (γ a).val * (((-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (β c).val) *
        W (a + c) (β + γ) x y) := by rw [hbc, one_mul]
    _ = (-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (γ a).val * (-1 : ℚ) ^ (β c).val *
        W (a + c) (β + γ) x y := by ring

lemma W_trace_zero_of_ne {s : ℕ} {a : 𝔽₂ s} {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2}
    (hne : a ≠ 0 ∨ β ≠ 0) : Matrix.trace (W a β) = 0 := by
  rcases hne with ha | hβ
  · simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x
  · by_cases ha : a ≠ 0
    · simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x
    · push Not at ha
      subst ha
      have hex : ∃ u : 𝔽₂ s, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ (LinearMap.ext fun u => h u)
      rcases hex with ⟨u, hu⟩
      have hu1 : β u = 1 := by
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hu
      have hsum : Matrix.trace (W (0 : 𝔽₂ s) β) = -Matrix.trace (W (0 : 𝔽₂ s) β) := by
        simp only [Matrix.trace, Matrix.diag_apply, W_apply, add_zero, ↓reduceIte]
        conv_lhs =>
          rw [← Equiv.sum_comp (Equiv.addRight u) (fun x => (-1 : ℚ) ^ (β x).val)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.coe_addRight, map_add, hu1, neg_one_pow_zmod_add_one]
      linarith

lemma J0_sq_eq_neg_one {s : ℕ} {e : 𝔽₂ s}
    {es : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hes : es e = 1) :
    W e es * W e es = -1 := by
  have hes2 : es + es = 0 := LinearMap.ext fun x => CharTwo.add_self_eq_zero (es x)
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [W_mul, zmod2_add_self, hes2, W_zero_zero, hes, h1]
  norm_num

end SignedTranslations

section Certificate

private lemma prod_add_t_coeff_univ {M : ℕ} {α : Type*} (S : Finset α) (hS : S.card = M)
    (c : α → ℚ) (a : α → Fin M → ℚ) :
    (∏ p ∈ S, (algebraMap ℚ (SquarefreePoly M) (c p) +
      ∑ i : Fin M, SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i))).coeff
      Finset.univ =
    (∏ p ∈ S, ∑ i : Fin M,
      SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i)).coeff Finset.univ := by
  classical
  let f : α → SquarefreePoly M := fun p => algebraMap ℚ (SquarefreePoly M) (c p)
  let g : α → SquarefreePoly M := fun p =>
    ∑ i : Fin M, SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i)
  change (∏ p ∈ S, (f p + g p)).coeff Finset.univ = (∏ p ∈ S, g p).coeff Finset.univ
  rw [Finset.prod_add, SquarefreePoly.finset_sum_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T hT hne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hSTsub : S \ T ⊂ S := Finset.sdiff_ssubset hTsub hTne
    have hSTlt : (S \ T).card < M := hS ▸ Finset.card_lt_card hSTsub
    have hcoeff : ∀ (k : ℕ) (U : Finset α), U.card < M → U.card = k →
        ∀ (h : α → SquarefreePoly M),
        (∀ p ∈ U, ∀ A : Finset (Fin M), (h p).coeff A ≠ 0 → A.card = 1) →
        ∀ A : Finset (Fin M), (∏ p ∈ U, h p).coeff A ≠ 0 → A.card ≤ U.card := by
      intro k
      induction k with
      | zero =>
        intro U _ hk _ _ A hA
        have hU : U = ∅ := Finset.card_eq_zero.mp hk
        subst hU
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff] at hA
        split_ifs at hA with hA0
        · simp [hA0]
        · exact absurd rfl hA
      | succ k ih =>
        intro U hU hk h hh A hA
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        rcases hUne with ⟨p, hp⟩
        rw [← Finset.insert_erase hp, Finset.prod_insert (Finset.notMem_erase p U)] at hA
        rw [SquarefreePoly.mul_coeff] at hA
        obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
        have hpB : (h p).coeff B ≠ 0 := left_ne_zero_of_mul hBne
        have hrest : (∏ q ∈ U.erase p, h q).coeff (A \ B) ≠ 0 := right_ne_zero_of_mul hBne
        have hBcard : B.card = 1 := hh p hp B hpB
        have hUcard : (U.erase p).card = k := by
          rw [Finset.card_erase_of_mem hp, hk]; omega
        have hUlt : (U.erase p).card < M := by omega
        have hrest_le : (A \ B).card ≤ (U.erase p).card :=
          ih (U.erase p) hUlt hUcard h (fun q hq => hh q (Finset.mem_of_mem_erase hq)) (A \ B) hrest
        have hBA : B ⊆ A := Finset.mem_powerset.mp hB
        have hAcard : A.card = B.card + (A \ B).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hBA]
        rw [Finset.card_erase_of_mem hp] at hrest_le
        omega
    have hg_supp : ∀ p ∈ S \ T, ∀ A : Finset (Fin M), (g p).coeff A ≠ 0 → A.card = 1 := by
      intro p _ A hA
      simp only [g, SquarefreePoly.finset_sum_coeff] at hA
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
      rw [mul_comm, ← Algebra.smul_def, SquarefreePoly.smul_coeff,
        SquarefreePoly.t_coeff] at hi
      split_ifs at hi with hAi
      · simp [hAi]
      · simp at hi
    have hscalar : (∏ p ∈ T, f p) =
        algebraMap ℚ (SquarefreePoly M) (∏ p ∈ T, c p) := by
      simp [f, map_prod]
    rw [hscalar, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      SquarefreePoly.smul_coeff]
    by_cases h0 : (∏ p ∈ S \ T, g p).coeff Finset.univ = 0
    · simp [h0]
    · exfalso
      have hle := hcoeff (S \ T).card (S \ T) hSTlt rfl g hg_supp Finset.univ h0
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

/-- The matrix `J0 + ∑ i, t_i • J(v_i, η_i)` over `SquarefreePoly M`. -/
noncomputable def certMatrix {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    Matrix (𝔽₂ s) (𝔽₂ s) (SquarefreePoly M) :=
  J0.map (algebraMap ℚ (SquarefreePoly M)) +
    ∑ i : Fin M, SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M))

/-- Normalized Pfaffian `F = Pf(J0) • Pf(J0 + ∑ t_i J_i)` in `SquarefreePoly M`. -/
noncomputable def certPoly {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) : SquarefreePoly M :=
  pfaffian J0 • pfaffian (certMatrix J0 v η)

/-- Lemma `lem:certificate` (part a): `F ∅ = 1`. -/
theorem certificate_empty {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    (certPoly J0 v η).coeff ∅ = 1 := by
  have heval : SquarefreePoly.evalZero (certPoly J0 v η) =
      pfaffian J0 * pfaffian J0 := by
    have hmap : (certMatrix J0 v η).map SquarefreePoly.evalZero = J0 := by
      ext x y
      simp only [certMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
        SquarefreePoly.evalZero_t, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    have hev_alg : SquarefreePoly.evalZero (algebraMap ℚ (SquarefreePoly M) (pfaffian J0)) =
        pfaffian J0 := rfl
    rw [certPoly, Algebra.smul_def, map_mul,
      RingHom.map_pfaffian SquarefreePoly.evalZero (certMatrix J0 v η), hev_alg, hmap]
  rw [← SquarefreePoly.evalZero_apply, heval]
  have hpf : pfaffian J0 = 1 ∨ pfaffian J0 = -1 :=
    pfaffian_J0 hdiag hskew (by convert hsq) (by convert heven)
  rcases hpf with h | h <;> rw [h] <;> norm_num

/-- Lemma `lem:certificate` (part b1): if `F Finset.univ ≠ 0`, then
`[t₁⋯t_M] Pf(∑ t_i J_i) ≠ 0`. -/
theorem certificate_univ_ne_zero {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (certPoly J0 v η).coeff Finset.univ ≠ 0) :
    (pfaffian (∑ i : Fin M,
      SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff
      Finset.univ ≠ 0 := by
  simp only [certPoly, SquarefreePoly.smul_coeff, ne_eq, mul_eq_zero, not_or] at hne
  have hpf_eq :
      (pfaffian (certMatrix J0 v η)).coeff Finset.univ =
      (pfaffian (∑ i : Fin M, SquarefreePoly.t i •
        (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff Finset.univ := by
    simp only [pfaffian, SquarefreePoly.finset_sum_coeff, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℚ]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [SquarefreePoly.smul_coeff]
    congr 1
    have hμcard : μ.pairs.card = M := by
      have := μ.card_eq_two_mul_pairs
      omega
    have hprod := prod_add_t_coeff_univ μ.pairs hμcard
      (fun p => J0 p.1 p.2) (fun p i => W (v i) (η i) p.1 p.2)
    simpa only [certMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul] using hprod
  rw [← hpf_eq]
  exact hne.2

/-- Lemma `lem:certificate` (part b2): if `[t₁⋯t_M] Pf(∑ t_i J_i) ≠ 0`, then
there exists a bijection `e : Fin M × Fin 2 ≃ 𝔽₂ s` realizing `v`, i.e.
`∀ i, e (i, 0) + e (i, 1) = v i`. -/
theorem realization_of_Z_ne_zero {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (pfaffian (∑ i : Fin M,
      SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff
      Finset.univ ≠ 0) :
    ∃ e : Fin M × Fin 2 ≃ 𝔽₂ s, ∀ i, e (i, 0) + e (i, 1) = v i := by
  classical
  simp only [pfaffian, SquarefreePoly.finset_sum_coeff] at hne
  obtain ⟨μ, _, hμne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, SquarefreePoly.smul_coeff] at hμne
  have hprod_ne : (∏ p ∈ μ.pairs, ∑ i : Fin M,
      (SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (W (v i) (η i) p.1 p.2))).coeff
      Finset.univ ≠ 0 := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      using right_ne_zero_of_mul hμne
  rw [Finset.prod_sum, SquarefreePoly.finset_sum_coeff] at hprod_ne
  obtain ⟨φ, _, hφne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
  let ψ : μ.pairs → Fin M := fun p => φ p.1 p.2
  have hφ_split : (∏ p ∈ μ.pairs.attach,
      SquarefreePoly.t (φ p.1 p.2) *
      algebraMap ℚ (SquarefreePoly M) (W (v (φ p.1 p.2)) (η (φ p.1 p.2)) p.1.1 p.1.2)) =
      (∏ p : μ.pairs, W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2) •
      (∏ p : μ.pairs, SquarefreePoly.t (ψ p)) := by
    rw [Finset.prod_mul_distrib, mul_comm, Algebra.smul_def, map_prod]
    rfl
  rw [hφ_split, SquarefreePoly.smul_coeff, ne_eq, mul_eq_zero, not_or] at hφne
  have ht_ne : (∏ p : μ.pairs, SquarefreePoly.t (ψ p)).coeff Finset.univ ≠ 0 := hφne.2
  have hW_ne : ∀ p : μ.pairs, W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2 ≠ 0 := by
    intro p hp
    apply hφne.1
    exact Finset.prod_eq_zero (Finset.mem_univ p) hp
  have himg_eq : Finset.univ.image ψ = Finset.univ := by
    by_contra hnot
    have hcoeff0 : ∀ (U : Finset μ.pairs) (χ : μ.pairs → Fin M),
        ∀ A : Finset (Fin M), (∏ p ∈ U, SquarefreePoly.t (χ p)).coeff A ≠ 0 →
        A ⊆ U.image χ := by
      intro U
      induction U using Finset.induction with
      | empty =>
        intro χ A hA
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff] at hA
        split_ifs at hA with hA0
        · simp [hA0]
        · exact absurd rfl hA
      | @insert a U ha ih =>
        intro χ A hA
        rw [Finset.prod_insert ha, SquarefreePoly.mul_coeff] at hA
        obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
        have haB : (SquarefreePoly.t (χ a)).coeff B ≠ 0 := left_ne_zero_of_mul hBne
        have hrest : (∏ p ∈ U, SquarefreePoly.t (χ p)).coeff (A \ B) ≠ 0 :=
          right_ne_zero_of_mul hBne
        simp only [SquarefreePoly.t_coeff] at haB
        split_ifs at haB with hBa
        · subst hBa
          have hsub := ih χ (A \ {χ a}) hrest
          intro x hx
          by_cases hxa : x = χ a
          · rw [hxa, Finset.image_insert]; exact Finset.mem_insert_self _ _
          · rw [Finset.image_insert]
            exact Finset.mem_insert_of_mem
              (hsub (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxa⟩))
        · exact absurd rfl haB
    have hsub := hcoeff0 Finset.univ ψ Finset.univ ht_ne
    exact hnot (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
  have hμcard : Fintype.card μ.pairs = M := by
    have := μ.card_eq_two_mul_pairs
    simp only [Fintype.card_coe]
    omega
  have hψ_surj : Function.Surjective ψ := by
    intro i
    have hi : i ∈ Finset.univ.image ψ := himg_eq ▸ Finset.mem_univ i
    rcases Finset.mem_image.mp hi with ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, by simp [hμcard]⟩
  let eψ := Equiv.ofBijective ψ hψ_bij
  refine ⟨(Equiv.prodCongr eψ.symm (Equiv.refl (Fin 2))).trans μ.pairEquiv, ?_⟩
  intro i
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply]
  let p := eψ.symm i
  have hpW := hW_ne p
  have hpi : ψ p = i := eψ.apply_symm_apply i
  change W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2 ≠ 0 at hpW
  rw [hpi, W_apply] at hpW
  split_ifs at hpW with hpair
  · have hpair_eq : μ.pairEquiv (p, 0) = p.1.1 := rfl
    have hpair_eq1 : μ.pairEquiv (p, 1) = p.1.2 := rfl
    change μ.pairEquiv (p, 0) + μ.pairEquiv (p, 1) = v i
    rw [hpair_eq, hpair_eq1, hpair, ← add_assoc, zmod2_add_self, zero_add]
  · exact absurd rfl hpW

/-- Lemma `lem:certificate`: if `F Finset.univ ≠ 0`, then `v` has a realization. -/
theorem certificate_realization {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (certPoly J0 v η).coeff Finset.univ ≠ 0) :
    ∃ e : Fin M × Fin 2 ≃ 𝔽₂ s, ∀ i, e (i, 0) + e (i, 1) = v i :=
  realization_of_Z_ne_zero hcard v η (certificate_univ_ne_zero hcard J0 v η hne)

end Certificate

section TraceFormula

open Polynomial

/-- The matrix `B_i = - J0 * J_i` in `lem:trace`. -/
def B_mat {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) (i : Fin M) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  -J0 * W (v i) (η i)

/-- The nilpotent matrix `X = ∑ i, t_i • B_i` over `SquarefreePoly M`. -/
noncomputable def X_mat {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    Matrix (𝔽₂ s) (𝔽₂ s) (SquarefreePoly M) :=
  ∑ i : Fin M, SquarefreePoly.t i • (B_mat J0 v η i).map (algebraMap ℚ (SquarefreePoly M))

lemma certMatrix_eq_J0_mul_one_add {s M : ℕ} {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ}
    (hsq : J0 * J0 = -1) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    certMatrix J0 v η =
      J0.map (algebraMap ℚ (SquarefreePoly M)) * (1 + X_mat J0 v η) := by
  rw [mul_add, mul_one, certMatrix]
  congr 1
  simp only [X_mat, Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Matrix.map_mul]
  congr 1
  symm
  calc J0 * B_mat J0 v η i
    _ = J0 * (-J0 * W (v i) (η i)) := rfl
    _ = -(J0 * J0) * W (v i) (η i) := by simp [Matrix.mul_assoc]
    _ = W (v i) (η i) := by rw [hsq, neg_neg, one_mul]

/-- Identity `F^2 = det(I + X)` in `SquarefreePoly M`. -/
theorem F_sq_eq_det_one_add {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1) :
    (certPoly J0 v η) ^ 2 = (1 + X_mat J0 v η).det := by
  have hpf2 : (pfaffian J0) ^ 2 = 1 := by
    have hpf : pfaffian J0 = 1 ∨ pfaffian J0 = -1 :=
      pfaffian_J0 hdiag hskew (by convert hsq) (by convert heven)
    rcases hpf with h | h <;> rw [h] <;> norm_num
  have hdetJ0 : J0.det = 1 := by
    convert (pfaffian_sq_eq_det hdiag hskew).symm.trans hpf2
  have hdiag_c : ∀ x, certMatrix J0 v η x x = 0 := by
    intro x
    simp only [certMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, hdiag, map_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      rw [W_diag_zero (hv i) (η i) x, map_zero, smul_zero]
  have hskew_c : ∀ x y, certMatrix J0 v η x y = -certMatrix J0 v η y x := by
    intro x y
    simp only [certMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, hskew x y, map_neg, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W_skew (hη i) x y, map_neg, smul_neg]
  have hdet_map : (J0.map (algebraMap ℚ (SquarefreePoly M))).det = 1 := by
    have h := (RingHom.map_det (algebraMap ℚ (SquarefreePoly M)) J0).symm
    rw [hdetJ0, map_one] at h
    exact h
  calc (certPoly J0 v η) ^ 2
    _ = (pfaffian J0 ^ 2) • (pfaffian (certMatrix J0 v η)) ^ 2 := by
      simp only [certPoly, Algebra.smul_def, mul_pow, map_pow]
    _ = (certMatrix J0 v η).det := by
      rw [hpf2, one_smul]
      convert pfaffian_sq_eq_det hdiag_c hskew_c
    _ = (J0.map (algebraMap ℚ (SquarefreePoly M)) * (1 + X_mat J0 v η)).det := by
      rw [certMatrix_eq_J0_mul_one_add hsq]
    _ = (J0.map (algebraMap ℚ (SquarefreePoly M))).det * (1 + X_mat J0 v η).det :=
      Matrix.det_mul _ _
    _ = (1 + X_mat J0 v η).det := by rw [hdet_map, one_mul]

private lemma derivative_finset_prod {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → R[X]) :
    derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hna : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hna]
    ring

/-- Jacobi's formula for the derivative of a polynomial matrix determinant. -/
theorem poly_derivative_det {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : Matrix α α R[X]) :
    derivative B.det = Matrix.trace (Matrix.adjugate B * B.map derivative) := by
  classical
  rw [← Matrix.det_transpose B, Matrix.det_apply, map_sum]
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      derivative (((Equiv.Perm.sign σ : ℤ) : R[X]) * ∏ i : α, B i (σ i)) =
        ∑ i : α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
          (derivative (B i (σ i)) * ∏ j ∈ Finset.univ.erase i, B j (σ j)) := by
    intro σ
    rw [derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_finset_prod,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  have hrow : ∀ i : α, (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
      (derivative (B i (σ i)) * ∏ j ∈ Finset.univ.erase i, B j (σ j))) =
      ∑ k : α, Matrix.adjugate B k i * derivative (B i k) := by
    intro i
    let v : α → R[X] := fun k => derivative (B i k)
    have h1 : (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
        (v (σ i) * ∏ j ∈ Finset.univ.erase i, B j (σ j))) = (B.updateRow i v).det := by
      rw [← Matrix.det_transpose (B.updateRow i v), Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j => B.updateRow i v j (σ j))
        (Finset.mem_univ i)]
      simp only [Matrix.updateRow_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]
    have h2 : (B.updateRow i v).det = (B.transpose.updateCol i v).det := by
      rw [← Matrix.det_transpose (B.updateRow i v)]
      congr 1
      ext a b
      by_cases hb : b = i
      · subst hb; simp [Matrix.updateRow_self, Matrix.updateCol_self]
      · simp [Matrix.updateRow_ne hb, Matrix.updateCol_ne hb]
    have h3 : (B.transpose.updateCol i v).det = ∑ k : α, Matrix.adjugate B k i * v k := by
      change (B.transpose.cramer v) i = _
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec,
        dotProduct, ← Matrix.adjugate_transpose]
      simp [Matrix.transpose_apply]
    rw [h1, h2, h3]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]

private lemma mat_pow_coeff_eq_zero_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    ∀ (k : ℕ) (S : Finset (Fin M)), S.card < k → ∀ x y, ((A ^ k) x y).coeff S = 0 := by
  intro k
  induction k with
  | zero => intro S hS; omega
  | succ k ih =>
    intro S hS x y
    rw [pow_succ, Matrix.mul_apply, SquarefreePoly.finset_sum_coeff]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [SquarefreePoly.mul_coeff]
    refine Finset.sum_eq_zero fun T hT => ?_
    by_cases hs0 : S \ T = ∅
    · simp [hs0, hA z y]
    · have hspos : 0 < (S \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTlt : T.card < k := by
        have := Finset.card_sdiff_add_card_eq_card hTS
        omega
      simp [ih T hTlt x z]

private lemma mat_pow_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    A ^ (M + 1) = 0 := by
  ext x y S
  exact mat_pow_coeff_eq_zero_of_card_lt hA (M + 1) S
    (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)) x y

private lemma mat_nilp_pow_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    ((X : (SquarefreePoly M)[X]) • A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])) ^
      (M + 1) = 0 := by
  have hpow : ∀ k : ℕ,
      ((X : (SquarefreePoly M)[X]) •
          A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])) ^ k =
      (X : (SquarefreePoly M)[X]) ^ k •
        (A ^ k).map (C : SquarefreePoly M →+* (SquarefreePoly M)[X]) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_smul, pow_zero, Matrix.map_one] <;> simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Matrix.map_mul, pow_succ]
  rw [hpow, mat_pow_succ_eq_zero hA]
  simp

/-- For any matrix `A` over `SquarefreePoly M` with entries in the maximal ideal `m`,
`log1p (det (1 + A) - 1) = ∑ m ∈ Icc 1 M, ((-1)^(m-1) / m) • trace (A^m)`. -/
theorem log1p_det_one_add_eq_trace_log {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    SquarefreePoly.log1p ((1 + A).det - 1) =
      ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace (A ^ m)) := by
  let Y : Matrix α α (SquarefreePoly M)[X] :=
    (X : (SquarefreePoly M)[X]) • A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])
  let Bmat : Matrix α α (SquarefreePoly M)[X] := 1 + Y
  let Binv : Matrix α α (SquarefreePoly M)[X] := ∑ k ∈ Finset.range (M + 1), (-Y) ^ k
  have hYpow : (-Y) ^ (M + 1) = 0 := by
    rw [neg_pow, mat_nilp_pow_succ_eq_zero hA]
    simp
  have hBinv_mul : Binv * Bmat = 1 := by
    have h1 : Bmat = -(-Y - 1) := by simp [Bmat, sub_eq_add_neg]
    calc Binv * Bmat
      _ = -(Binv * (-Y - 1)) := by rw [h1, mul_neg]
      _ = -((-Y) ^ (M + 1) - 1) := by rw [geom_sum_mul (-Y) (M + 1)]
      _ = 1 := by rw [hYpow, zero_sub, neg_neg]
  let p : (SquarefreePoly M)[X] := Bmat.det - 1
  have hp_eval0 : p.eval 0 = 0 := by
    have hmap : Bmat.map (evalRingHom 0) = 1 := by
      ext x y
      by_cases hxy : x = y <;> simp [hxy, Bmat, Y, Matrix.one_apply]
    have hdet : Bmat.det.eval 0 = 1 := by
      change (evalRingHom 0) Bmat.det = 1
      rw [RingHom.map_det, show (evalRingHom 0).mapMatrix Bmat = Bmat.map (evalRingHom 0) from rfl,
        hmap, Matrix.det_one]
    simp [p, hdet]
  have hp_nilp : ∀ n, (p.coeff n).coeff ∅ = 0 := by
    intro n
    let ev : (SquarefreePoly M)[X] →+* ℚ[X] := mapRingHom SquarefreePoly.evalZero
    have hmap : Bmat.map ev = 1 := by
      ext x y
      by_cases hxy : x = y <;>
        simp [ev, Bmat, Y, hxy, Matrix.one_apply, coe_mapRingHom,
          SquarefreePoly.evalZero_apply, hA]
    have hdet : ev p = 0 := by
      simp only [p, map_sub, map_one]
      rw [RingHom.map_det, show ev.mapMatrix Bmat = Bmat.map ev from rfl,
        hmap, Matrix.det_one, sub_self]
    have hc := congrArg (fun q : ℚ[X] => q.coeff n) hdet
    simpa [ev, coeff_map, SquarefreePoly.evalZero_apply] using hc
  have hadj : Matrix.adjugate Bmat = Bmat.det • Binv := by
    calc Matrix.adjugate Bmat
      _ = (Binv * Bmat) * Matrix.adjugate Bmat := by rw [hBinv_mul, one_mul]
      _ = Binv * (Bmat * Matrix.adjugate Bmat) := Matrix.mul_assoc _ _ _
      _ = Binv * (Bmat.det • (1 : Matrix α α (SquarefreePoly M)[X])) := by
        rw [Matrix.mul_adjugate]
      _ = Bmat.det • Binv := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hBmat_deriv : Bmat.map derivative = A.map C := by
    ext x y
    by_cases hxy : x = y <;>
      simp [Bmat, Y, hxy, derivative_C, derivative_X]
  let trLog : (SquarefreePoly M)[X] :=
    ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • (C (Matrix.trace (A ^ m)) * X ^ m))
  have htrLog_deriv : derivative trLog = Matrix.trace (Binv * A.map C) := by
    dsimp only [trLog]
    rw [map_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        derivative ((((-1 : ℚ) ^ (m - 1) / m) • (C (Matrix.trace (A ^ m)) * X ^ m))) =
          (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
      intro m hm
      have hm0 : (m : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      rw [derivative_smul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
        Algebra.smul_def]
      have hm_eq : C (m : SquarefreePoly M) =
          algebraMap ℚ (SquarefreePoly M)[X] (m : ℚ) := by
        simp only [map_natCast]
      calc (algebraMap ℚ (SquarefreePoly M)[X]) ((-1 : ℚ) ^ (m - 1) / m) *
            (C (Matrix.trace (A ^ m)) * (C (m : SquarefreePoly M) * X ^ (m - 1)))
        _ = ((algebraMap ℚ (SquarefreePoly M)[X]) ((-1 : ℚ) ^ (m - 1) / m) *
              (algebraMap ℚ (SquarefreePoly M)[X]) (m : ℚ)) *
              (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
          rw [hm_eq]; ring
        _ = (algebraMap ℚ (SquarefreePoly M)[X]) (((-1 : ℚ) ^ (m - 1) / m) * m) *
              (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by rw [← map_mul]
        _ = (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
          rw [div_mul_cancel₀ _ hm0, ← Algebra.smul_def]
    rw [Finset.sum_congr rfl hterm]
    have hbij : (∑ m ∈ Finset.Icc 1 M,
        (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1))) =
        ∑ k ∈ Finset.range M, (-1 : ℚ) ^ k • (C (Matrix.trace (A ^ (k + 1))) * X ^ k) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hm; omega
      · intro m₁ hm₁ m₂ hm₂ h
        have := (Finset.mem_Icc.mp hm₁).1
        have := (Finset.mem_Icc.mp hm₂).1
        omega
      · intro k hk
        refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hk; omega⟩, rfl⟩
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [Nat.sub_add_cancel hm1]
    rw [hbij]
    dsimp only [Binv]
    rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_range_succ]
    have hpow_negY : ∀ k : ℕ,
        (-Y) ^ k = (-(X : (SquarefreePoly M)[X])) ^ k • (A ^ k).map C := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, Matrix.smul_mul]
        dsimp only [Y]
        rw [← neg_smul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul,
          ← pow_succ (-(X : (SquarefreePoly M)[X])) n, ← pow_succ A n]
    have hMzero : Matrix.trace ((-Y) ^ M * A.map C) = 0 := by
      rw [hpow_negY M, Matrix.smul_mul, ← Matrix.map_mul, ← pow_succ,
        mat_pow_succ_eq_zero hA]
      simp
    rw [hMzero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_negY k, Matrix.smul_mul, ← Matrix.map_mul, ← pow_succ, Matrix.trace_smul]
    have htr : Matrix.trace ((A ^ (k + 1)).map C) = C (Matrix.trace (A ^ (k + 1))) := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr, smul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  have hp_deriv : derivative p = (1 + p) * derivative trLog := by
    calc derivative p
      _ = derivative Bmat.det := by simp [p]
      _ = Matrix.trace (Matrix.adjugate Bmat * Bmat.map derivative) := poly_derivative_det Bmat
      _ = Matrix.trace ((Bmat.det • Binv) * A.map C) := by rw [hadj, hBmat_deriv]
      _ = Bmat.det * Matrix.trace (Binv * A.map C) := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (1 + p) * derivative trLog := by simp [p, htrLog_deriv]
  have hderiv_eq : derivative (SquarefreePoly.log1pPoly p) = derivative trLog := by
    rw [SquarefreePoly.derivative_log1pPoly hp_nilp, hp_deriv, ← mul_assoc,
      mul_comm (SquarefreePoly.inv1pPoly p) (1 + p),
      SquarefreePoly.one_add_mul_inv1pPoly hp_nilp, one_mul]
  have hdiff_deriv : derivative (SquarefreePoly.log1pPoly p - trLog) = 0 := by
    rw [derivative_sub, hderiv_eq, sub_self]
  have hconst := SquarefreePoly.eq_C_of_derivative_eq_zero_rat hdiff_deriv
  have htrLog_eval0 : trLog.eval 0 = 0 := by
    dsimp only [trLog]
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [eval_smul, eval_mul, eval_pow, zero_pow hm0]
  have heval0 : (SquarefreePoly.log1pPoly p - trLog).eval 0 = 0 := by
    rw [eval_sub, SquarefreePoly.eval_zero_log1pPoly hp_eval0, htrLog_eval0, sub_zero]
  have hpoly_eq : SquarefreePoly.log1pPoly p = trLog := by
    have hcoeff0 : (SquarefreePoly.log1pPoly p - trLog).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, heval0]
    rw [hcoeff0, map_zero] at hconst
    exact sub_eq_zero.mp hconst
  have heval1 := congrArg (Polynomial.eval 1) hpoly_eq
  have hLHS : (SquarefreePoly.log1pPoly p).eval 1 = SquarefreePoly.log1p ((1 + A).det - 1) := by
    have hp1 : p.eval 1 = (1 + A).det - 1 := by
      have hmap1 : Bmat.map (evalRingHom 1) = 1 + A := by
        ext x y
        by_cases hxy : x = y <;> simp [hxy, Bmat, Y]
      simp only [p, eval_sub, eval_one]
      change (evalRingHom 1) Bmat.det - 1 = (1 + A).det - 1
      rw [RingHom.map_det, show (evalRingHom 1).mapMatrix Bmat = Bmat.map (evalRingHom 1) from rfl,
        hmap1]
    simp [SquarefreePoly.log1pPoly, SquarefreePoly.log1p, eval_finsetSum, eval_smul, eval_pow, hp1]
  have hRHS : trLog.eval 1 =
      ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace (A ^ m)) := by
    simp [trLog, eval_finsetSum, eval_smul, eval_mul, eval_pow]
  rw [hLHS, hRHS] at heval1
  exact heval1

/-- `2 • log F = trace (log (1 + X))` in `SquarefreePoly M`. -/
theorem two_smul_log1p_F_eq_trace_log {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1) :
    (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1) =
      ∑ m ∈ Finset.Icc 1 M,
        (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace ((X_mat J0 v η) ^ m)) := by
  have hF0 : (certPoly J0 v η).coeff ∅ = 1 :=
    certificate_empty hdiag hskew hsq heven v η
  have hg : (certPoly J0 v η - 1).coeff ∅ = 0 := by
    simp [SquarefreePoly.sub_coeff, SquarefreePoly.one_coeff, hF0]
  have hmul : (certPoly J0 v η - 1) + (certPoly J0 v η - 1) +
      (certPoly J0 v η - 1) * (certPoly J0 v η - 1) = (certPoly J0 v η) ^ 2 - 1 := by ring
  have h2 : (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1) =
      SquarefreePoly.log1p ((certPoly J0 v η) ^ 2 - 1) := by
    calc (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1)
      _ = SquarefreePoly.log1p (certPoly J0 v η - 1) +
          SquarefreePoly.log1p (certPoly J0 v η - 1) := by
        rw [← one_add_one_eq_two, add_smul, one_smul]
      _ = SquarefreePoly.log1p ((certPoly J0 v η - 1) + (certPoly J0 v η - 1) +
          (certPoly J0 v η - 1) * (certPoly J0 v η - 1)) :=
        (SquarefreePoly.log1p_mul hg hg).symm
      _ = SquarefreePoly.log1p ((certPoly J0 v η) ^ 2 - 1) := by rw [hmul]
  have hX0 : ∀ x y, (X_mat J0 v η x y).coeff ∅ = 0 := by
    intro x y
    simp only [X_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      SquarefreePoly.finset_sum_coeff, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def, SquarefreePoly.smul_coeff, SquarefreePoly.t_coeff]
    simp
  rw [h2, F_sq_eq_det_one_add hdiag hskew hsq heven hv hη]
  exact log1p_det_one_add_eq_trace_log hX0

private lemma t_mul_self_eq_zero {M : ℕ} (i : Fin M) :
    (SquarefreePoly.t i : SquarefreePoly M) * SquarefreePoly.t i = 0 := by
  ext S
  rw [SquarefreePoly.mul_coeff, SquarefreePoly.zero_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  simp only [SquarefreePoly.t_coeff]
  split_ifs with h1 h2
  · exfalso
    have hi : i ∈ S \ A := by rw [h2]; exact Finset.mem_singleton_self i
    rw [h1] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton_self i)
  · ring
  · ring
  · ring

private lemma prod_t_coeff_eq {M : ℕ} {m : ℕ} (f : Fin m → Fin M) (S : Finset (Fin M)) :
    (∏ j : Fin m, (SquarefreePoly.t (f j) : SquarefreePoly M)).coeff S =
      if Function.Injective f ∧ Finset.univ.image f = S then 1 else 0 := by
  by_cases hinj : Function.Injective f
  · have hprod : ∀ (U : Finset (Fin m)) (A : Finset (Fin M)),
        (∏ j ∈ U, (SquarefreePoly.t (f j) : SquarefreePoly M)).coeff A =
          if A = U.image f then 1 else 0 := by
      intro U
      induction U using Finset.induction with
      | empty =>
        intro A
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff, Finset.image_empty]
        by_cases hA : A = ∅ <;> simp [hA]
      | @insert a U ha ih =>
        intro A
        rw [Finset.prod_insert ha, SquarefreePoly.mul_coeff]
        by_cases hfa : f a ∈ A
        · rw [Finset.sum_eq_single {f a}]
          · simp only [SquarefreePoly.t_coeff, ↓reduceIte, one_mul, ih (A \ {f a})]
            by_cases hA : A = (insert a U).image f
            · have hsub : A \ {f a} = U.image f := by
                rw [hA, Finset.image_insert]
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_image]
                constructor
                · rintro ⟨rfl | ⟨j, hj, rfl⟩, hx⟩
                  · exact absurd rfl hx
                  · exact ⟨j, hj, rfl⟩
                · rintro ⟨j, hj, rfl⟩
                  exact ⟨Or.inr ⟨j, hj, rfl⟩, fun h => ha (hinj h ▸ hj)⟩
              rw [if_pos hsub, if_pos hA]
            · have hsub : A \ {f a} ≠ U.image f := by
                intro heq
                apply hA
                have hAeq : insert (f a) (A \ {f a}) = A := by
                  ext x
                  by_cases hx : x = f a <;> simp [hx, hfa]
                rw [Finset.image_insert, ← heq, hAeq]
              rw [if_neg hsub, if_neg hA]
          · intro B _ hB
            simp only [SquarefreePoly.t_coeff]
            split_ifs with hBa
            · exact absurd hBa hB
            · ring
          · intro h
            exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hfa)) h
        · have hne : A ≠ (insert a U).image f := by
            intro heq
            apply hfa
            rw [heq, Finset.image_insert]
            exact Finset.mem_insert_self _ _
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun B hB => ?_
          simp only [SquarefreePoly.t_coeff]
          split_ifs with hBa
          · exfalso; apply hfa
            exact (Finset.mem_powerset.mp hB) (hBa ▸ Finset.mem_singleton_self _)
          · ring
    rw [hprod Finset.univ S]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hinj, h1.symm⟩ h2
    · exact absurd h2.2.symm h1
    · rfl
  · simp only [hinj, false_and, ↓reduceIte]
    have hnot := hinj
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨j₁, j₂, hfeq, hne⟩
    have h0 : (∏ j : Fin m, (SquarefreePoly.t (f j) : SquarefreePoly M)) = 0 := by
      have hj1 : j₁ ∈ Finset.univ := Finset.mem_univ j₁
      have hj2 : j₂ ∈ Finset.univ.erase j₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hj1,
        ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2,
        ← mul_assoc, hfeq, t_mul_self_eq_zero, zero_mul]
    simp [h0, SquarefreePoly.zero_coeff]

private lemma X_mat_pow_eq {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (m : ℕ) (x y : 𝔽₂ s) :
    ((X_mat J0 v η ^ m) x y) =
      ∑ f : Fin m → Fin M,
        (∏ j : Fin m, SquarefreePoly.t (f j)) *
          algebraMap ℚ (SquarefreePoly M)
            ((List.ofFn fun j : Fin m => B_mat J0 v η (f j)).prod x y) := by
  induction m generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.ofFn_zero, List.prod_nil,
      Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    let snocFn : (Fin m → Fin M) → Fin M → (Fin (m + 1) → Fin M) :=
      fun g i => @Fin.snoc m (fun _ => Fin M) g i
    let e : (Fin (m + 1) → Fin M) ≃ (Fin m → Fin M) × Fin M :=
      { toFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
        invFun := fun p => snocFn p.1 p.2
        left_inv := fun f => by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp [snocFn]
        right_inv := fun ⟨g, i⟩ => by
          ext <;> simp [snocFn] }
    have hsum :
        (∑ f : Fin (m + 1) → Fin M,
          (∏ j : Fin (m + 1), SquarefreePoly.t (f j)) *
            algebraMap ℚ (SquarefreePoly M)
              ((List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (f j)).prod x y)) =
        ∑ p : (Fin m → Fin M) × Fin M,
          (∏ j : Fin (m + 1), SquarefreePoly.t (snocFn p.1 p.2 j)) *
            algebraMap ℚ (SquarefreePoly M)
              ((List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (snocFn p.1 p.2 j)).prod x y) := by
      refine Fintype.sum_equiv e _ _ fun f => ?_
      have hf : snocFn (fun j => f j.castSucc) (f (Fin.last m)) = f := e.left_inv f
      simp only [e, Equiv.coe_fn_mk]
      rw [hf]
    rw [hsum, Fintype.sum_prod_type]
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, X_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Algebra.smul_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_t : (∏ j : Fin (m + 1), SquarefreePoly.t (snocFn g i j)) =
        (∏ j : Fin m, SquarefreePoly.t (g j)) * SquarefreePoly.t i := by
      rw [Fin.prod_univ_castSucc]
      simp [snocFn]
    have hprod_B : (List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (snocFn g i j)).prod =
        (List.ofFn fun j : Fin m => B_mat J0 v η (g j)).prod * B_mat J0 v η i := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp [snocFn]
    rw [hprod_t, hprod_B, Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul]
    simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
    ring

/-- Lemma `lem:trace`: for `S ⊆ [M]` with `S.card ≥ 1`,
`L S = ((-1)^(k-1) / (2k)) * ∑ w : Fin k ≃ S, trace (∏ j, B (w j))`. -/
theorem trace_formula {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1)
    (S : Finset (Fin M)) (hS : 1 ≤ S.card) :
    (SquarefreePoly.log1p (certPoly J0 v η - 1)).coeff S =
      ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w : Fin S.card ≃ S,
          Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod := by
  classical
  have h2 := congrArg (fun f : SquarefreePoly M => f.coeff S)
    (two_smul_log1p_F_eq_trace_log hdiag hskew hsq heven hv hη)
  simp only [SquarefreePoly.smul_coeff, SquarefreePoly.finset_sum_coeff] at h2
  have htr : ∀ m : ℕ, (Matrix.trace ((X_mat J0 v η) ^ m)).coeff S =
      ∑ f : Fin m → Fin M,
        (if Function.Injective f ∧ Finset.univ.image f = S then 1 else 0) *
          Matrix.trace (List.ofFn fun j : Fin m => B_mat J0 v η (f j)).prod := by
    intro m
    simp only [Matrix.trace, Matrix.diag_apply, SquarefreePoly.finset_sum_coeff, X_mat_pow_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [mul_comm (∏ j : Fin m, SquarefreePoly.t (f j)), ← Algebra.smul_def,
      SquarefreePoly.smul_coeff, prod_t_coeff_eq f S, Finset.mul_sum,
      mul_comm _ (if Function.Injective f ∧ Finset.univ.image f = S then (1 : ℚ) else 0)]
  have htr_ne : ∀ m : ℕ, m ≠ S.card → (Matrix.trace ((X_mat J0 v η) ^ m)).coeff S = 0 := by
    intro m hm
    rw [htr m]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hnot : ¬(Function.Injective f ∧ Finset.univ.image f = S) := by
      rintro ⟨hinj, himg⟩
      have hcard := Finset.card_image_of_injective Finset.univ hinj
      rw [himg, Finset.card_univ, Fintype.card_fin] at hcard
      exact hm hcard.symm
    simp [hnot]
  have htr_eq : (Matrix.trace ((X_mat J0 v η) ^ S.card)).coeff S =
      ∑ w : Fin S.card ≃ S,
        Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod := by
    rw [htr S.card]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    let P := fun f : Fin S.card → Fin M => Function.Injective f ∧ Finset.univ.image f = S
    refine Finset.sum_bij (fun f hf =>
        Equiv.ofBijective (fun j => ⟨f j, by
          have := (Finset.mem_filter.mp hf).2.2
          rw [← this]
          exact Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
            exact (Finset.mem_filter.mp hf).2.1 (congrArg Subtype.val h), by simp⟩))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext j
      exact congrArg Subtype.val (Equiv.congr_fun h j)
    · intro w _
      refine ⟨fun j => (w j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j₁ j₂ h => w.injective (Subtype.ext h), ?_⟩⟩, ?_⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact (w j).2
        · intro hx; exact ⟨w.symm ⟨x, hx⟩, by simp⟩
      · ext j; rfl
    · intro f hf
      simp
  have hmem : S.card ∈ Finset.Icc 1 M :=
    Finset.mem_Icc.mpr ⟨hS, by simpa using Finset.card_le_univ S⟩
  rw [Finset.sum_eq_single S.card
    (fun m _ hm => by simp [htr_ne m hm])
    (fun h => absurd hmem h), htr_eq] at h2
  have h2' : (2 : ℚ) * (SquarefreePoly.log1p (certPoly J0 v η - 1)).coeff S =
      (2 : ℚ) * (((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w : Fin S.card ≃ S,
          Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod) := by
    rw [h2]
    have hS0 : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hS0]
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2'

end TraceFormula


end Part1

end Arxiv.«2607.08630»
