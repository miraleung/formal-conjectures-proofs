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

public import Erdos36.Defs

/-!
# Finite-Product Bernoulli and 2-Coloring Hoeffding Bounds for Erdős Problem 36

This module proves an elementary finite-product Bernoulli concentration and
2-coloring shift-overlap existence theorem over `Fin M → Bool` without
`MeasureTheory`, used for the upper bound construction in Erdős Problem 36.
-/

@[expose] public section

namespace Erdos36.Ws60

/-- Product Bernoulli probability mass of `ω : Fin M → Bool` under marginals `p : Fin M → ℝ`. -/
noncomputable def prodProb {M : ℕ} (p : Fin M → ℝ) (ω : Fin M → Bool) : ℝ :=
  ∏ x : Fin M, if ω x then p x else 1 - p x

/-- Each product Bernoulli weight is nonnegative when `p x ∈ [0, 1]` for all `x`. -/
theorem prodProb_nonneg {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (ω : Fin M → Bool) : 0 ≤ prodProb p ω := by
  unfold prodProb
  apply Finset.prod_nonneg
  intro x _
  cases ω x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linarith [(hp x).2]
  · exact (hp x).1

/-- The product Bernoulli weights sum to `1` over `Fin M → Bool`. -/
theorem sum_prodProb_eq_one {M : ℕ} (p : Fin M → ℝ) :
    ∑ ω : Fin M → Bool, prodProb p ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun (x : Fin M) (b : Bool) => if b then p x else 1 - p x)]
  apply Finset.prod_eq_one
  intro x _
  simp

/-- Elementary quadratic upper bound `Real.exp u ≤ 1 + u + u ^ 2` for `|u| ≤ 1`. -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat, sq_abs] at hb
  have h1 : Real.exp u - (1 + u) ≤ |Real.exp u - (1 + u)| := le_abs_self _
  have h2 : u ^ 2 * ((2 + 1 : ℕ) / (2 * 2 : ℝ)) ≤ u ^ 2 := by
    push_cast
    nlinarith [sq_nonneg u]
  linarith

/-- One-variable Bernoulli MGF bound: for `q ∈ [0, 1]` and `|t| ≤ 1`,
`q * exp(t * (1 - q)) + (1 - q) * exp(t * (0 - q)) ≤ exp(t ^ 2)`. -/
theorem bernoulli_mgf_le {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (0 - q)) ≤ Real.exp (t ^ 2) := by
  have h1 : |t * (1 - q)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - q by linarith)]
    nlinarith [abs_nonneg t]
  have h2 : |t * (0 - q)| ≤ 1 := by
    rw [abs_mul, zero_sub, abs_neg, abs_of_nonneg hq0]
    nlinarith [abs_nonneg t]
  have he1 := exp_le_one_add_add_sq h1
  have he2 := exp_le_one_add_add_sq h2
  have hcomb :
      q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (0 - q)) ≤
        q * (1 + t * (1 - q) + (t * (1 - q)) ^ 2) +
          (1 - q) * (1 + t * (0 - q) + (t * (0 - q)) ^ 2) := by
    nlinarith
  have halg :
      q * (1 + t * (1 - q) + (t * (1 - q)) ^ 2) +
          (1 - q) * (1 + t * (0 - q) + (t * (0 - q)) ^ 2) =
        1 + t ^ 2 * (q * (1 - q)) := by
    ring
  have hqprod : q * (1 - q) ≤ 1 := by nlinarith
  have hexp : 1 + t ^ 2 ≤ Real.exp (t ^ 2) := by
    linarith [Real.add_one_le_exp (t ^ 2)]
  nlinarith [sq_nonneg t]

/-- Two-variable pair indicator MGF bound for independent Bernoulli coordinates `(p₁, p₂)`. -/
theorem pair_mgf_le {p₁ p₂ t : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (ht : |t| ≤ 1) :
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      (if b₁ then p₁ else 1 - p₁) * (if b₂ then p₂ else 1 - p₂) *
        Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) - p₁ * (1 - p₂)))
      ≤ Real.exp (t ^ 2) := by
  have hq0 : 0 ≤ p₁ * (1 - p₂) := by nlinarith
  have hq1 : p₁ * (1 - p₂) ≤ 1 := by nlinarith
  have hsum :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then p₁ else 1 - p₁) * (if b₂ then p₂ else 1 - p₂) *
          Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) - p₁ * (1 - p₂))) =
      (p₁ * (1 - p₂)) * Real.exp (t * (1 - p₁ * (1 - p₂))) +
        (1 - p₁ * (1 - p₂)) * Real.exp (t * (0 - p₁ * (1 - p₂))) := by
    simp
    ring
  rw [hsum]
  exact bernoulli_mgf_le hq0 hq1 ht

/-- Exponential Markov bound on a finite sample space with nonnegative weights. -/
private lemma exp_markov_le {α : Type*} [Fintype α]
    (w X : α → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset α) {δ t B : ℝ} (ht : 0 ≤ t)
    (hS : ∀ ω ∈ S, δ ≤ X ω)
    (hmgf : ∑ ω : α, w ω * Real.exp (t * X ω) ≤ Real.exp B) :
    ∑ ω ∈ S, w ω ≤ Real.exp (-t * δ + B) := by
  have hstep1 : Real.exp (t * δ) * ∑ ω ∈ S, w ω ≤ ∑ ω ∈ S, w ω * Real.exp (t * X ω) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hω
    have hexp : Real.exp (t * δ) ≤ Real.exp (t * X ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS ω hω) ht)
    nlinarith [hw ω]
  have hstep2 : ∑ ω ∈ S, w ω * Real.exp (t * X ω) ≤ ∑ ω : α, w ω * Real.exp (t * X ω) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro ω
    exact mul_nonneg (hw ω) (Real.exp_pos _).le
  have hstep3 : Real.exp (t * δ) * ∑ ω ∈ S, w ω ≤ Real.exp B := le_trans (le_trans hstep1 hstep2) hmgf
  have hpos : 0 < Real.exp (t * δ) := Real.exp_pos _
  calc
    ∑ ω ∈ S, w ω = Real.exp (-(t * δ)) * (Real.exp (t * δ) * ∑ ω ∈ S, w ω) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(t * δ)) * Real.exp B :=
      mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le
    _ = Real.exp (-t * δ + B) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Singleton MGF bound for `∑ x, (1_{ω x} - p x)`. -/
theorem singleton_mgf_le {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∑ ω : Fin M → Bool,
      prodProb p ω * Real.exp (t * ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x))
      ≤ Real.exp (t ^ 2 * (M : ℝ)) := by
  have hfactor :
      ∑ ω : Fin M → Bool,
        prodProb p ω * Real.exp (t * ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)) =
      ∏ x : Fin M, ∑ b : Bool,
        (if b then p x else 1 - p x) *
          Real.exp (t * ((if b then (1 : ℝ) else 0) - p x)) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro ω _
    unfold prodProb
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [hfactor]
  have hprod :
      ∏ x : Fin M, ∑ b : Bool,
        (if b then p x else 1 - p x) *
          Real.exp (t * ((if b then (1 : ℝ) else 0) - p x))
      ≤ ∏ _x : Fin M, Real.exp (t ^ 2) := by
    have hnonneg : ∀ x : Fin M, 0 ≤ ∑ b : Bool,
        (if b then p x else 1 - p x) *
          Real.exp (t * ((if b then (1 : ℝ) else 0) - p x)) := by
      intro x
      apply Finset.sum_nonneg
      intro b _
      apply mul_nonneg _ (Real.exp_pos _).le
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linarith [(hp x).2]
      · exact (hp x).1
    have hterm : ∀ x : Fin M, ∑ b : Bool,
        (if b then p x else 1 - p x) *
          Real.exp (t * ((if b then (1 : ℝ) else 0) - p x)) ≤ Real.exp (t ^ 2) := fun x => by
      simpa [Fintype.sum_bool] using bernoulli_mgf_le (hp x).1 (hp x).2 ht
    have hgen : ∀ s : Finset (Fin M),
        ∏ x ∈ s, ∑ b : Bool,
          (if b then p x else 1 - p x) *
            Real.exp (t * ((if b then (1 : ℝ) else 0) - p x))
        ≤ ∏ _x ∈ s, Real.exp (t ^ 2) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hterm a) ih
          (Finset.prod_nonneg fun x _ => hnonneg x) (Real.exp_pos _).le
    exact hgen Finset.univ
  calc
    ∏ x : Fin M, ∑ b : Bool,
        (if b then p x else 1 - p x) *
          Real.exp (t * ((if b then (1 : ℝ) else 0) - p x))
      ≤ ∏ _x : Fin M, Real.exp (t ^ 2) := hprod
    _ = Real.exp (t ^ 2 * (M : ℝ)) := by
      rw [← Real.exp_sum]
      simp [mul_comm]

/-- Singleton upper-tail Chernoff bound. -/
theorem singleton_upper_tail {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {δ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset (Fin M → Bool))
    (hS : ∀ ω ∈ S, δ ≤ ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)) :
    ∑ ω ∈ S, prodProb p ω ≤ Real.exp (-t * δ + t ^ 2 * (M : ℝ)) := by
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  exact exp_markov_le (prodProb p)
    (fun ω => ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x))
    (prodProb_nonneg p hp) S ht0 hS (singleton_mgf_le p hp ht)

/-- Singleton lower-tail Chernoff bound. -/
theorem singleton_lower_tail {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {δ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset (Fin M → Bool))
    (hS : ∀ ω ∈ S, δ ≤ -(∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x))) :
    ∑ ω ∈ S, prodProb p ω ≤ Real.exp (-t * δ + t ^ 2 * (M : ℝ)) := by
  have ht : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have hmgf := singleton_mgf_le p hp ht
  have hmgf' :
      ∑ ω : Fin M → Bool,
        prodProb p ω * Real.exp (t * -(∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)))
      ≤ Real.exp (t ^ 2 * (M : ℝ)) := by
    simpa only [mul_neg, neg_mul, neg_sq] using hmgf
  exact exp_markov_le (prodProb p)
    (fun ω => -(∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)))
    (prodProb_nonneg p hp) S ht0 hS hmgf'

/-- Splits `(Fin M → Bool)` into two distinct coordinates `(u, v)` and the remaining coordinates. -/
private def splitTwoEquiv {M : ℕ} (u v : Fin M) (huv : u ≠ v) :
    (Fin M → Bool) ≃ (Bool × Bool) × ({x : Fin M // x ≠ u ∧ x ≠ v} → Bool) where
  toFun ω := ((ω u, ω v), fun x => ω x.1)
  invFun := fun ((b₁, b₂), ω') x =>
    if h1 : x = u then b₁ else if h2 : x = v then b₂ else ω' ⟨x, h1, h2⟩
  left_inv ω := by
    funext x
    by_cases h1 : x = u
    · subst h1; simp
    · by_cases h2 : x = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv := by
    rintro ⟨⟨b₁, b₂⟩, ω'⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [huv.symm]
    · funext ⟨x, h1, h2⟩
      simp [h1, h2]

/-- Factors a product over `Fin M` by pulling out two distinct indices `u ≠ v`. -/
private lemma prod_split_two {M : ℕ} {u v : Fin M} (huv : u ≠ v) (f : Fin M → ℝ) :
    ∏ x : Fin M, f x = f u * f v * ∏ x : {x : Fin M // x ≠ u ∧ x ≠ v}, f x.1 := by
  have h1 : ∏ x : Fin M, f x = f u * ∏ x ∈ Finset.univ.erase u, f x :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u)).symm
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have h2 : ∏ x ∈ Finset.univ.erase u, f x = f v * ∏ x ∈ (Finset.univ.erase u).erase v, f x :=
    (Finset.mul_prod_erase (Finset.univ.erase u) f hv_mem).symm
  have hsub : ∏ x ∈ (Finset.univ.erase u).erase v, f x =
      ∏ x : {x : Fin M // x ≠ u ∧ x ≠ v}, f x.1 := by
    rw [← Finset.prod_subtype ((Finset.univ.erase u).erase v)
      (p := fun x : Fin M => x ≠ u ∧ x ≠ v)]
    intro x
    simp [and_comm]
  rw [h1, h2, hsub, mul_assoc]

/-- Helper factorization over `splitTwoEquiv` when `G` is independent of coordinates `u` and `v`. -/
private lemma sum_prodProb_split_two {M : ℕ} (p : Fin M → ℝ)
    {u v : Fin M} (huv : u ≠ v)
    (g : Bool → Bool → ℝ) (G : (Fin M → Bool) → ℝ)
    (hG : ∀ ω₁ ω₂ : Fin M → Bool, (∀ x, x ≠ u → x ≠ v → ω₁ x = ω₂ x) → G ω₁ = G ω₂) :
    ∑ ω : Fin M → Bool, prodProb p ω * (g (ω u) (ω v) * G ω) =
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then p u else 1 - p u) * (if b₂ then p v else 1 - p v) * g b₁ b₂) *
      (∑ ω' : {x : Fin M // x ≠ u ∧ x ≠ v} → Bool,
        (∏ x : {x : Fin M // x ≠ u ∧ x ≠ v}, if ω' x then p x.1 else 1 - p x.1) *
          G ((splitTwoEquiv u v huv).symm ((false, false), ω'))) := by
  rw [Fintype.sum_equiv (splitTwoEquiv u v huv)
    (fun ω => prodProb p ω * (g (ω u) (ω v) * G ω))
    (fun pω =>
      ((if pω.1.1 then p u else 1 - p u) * (if pω.1.2 then p v else 1 - p v) * g pω.1.1 pω.1.2) *
      ((∏ x : {x : Fin M // x ≠ u ∧ x ≠ v}, if pω.2 x then p x.1 else 1 - p x.1) *
        G ((splitTwoEquiv u v huv).symm ((false, false), pω.2))))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Fintype.sum_prod_type (f := fun b : Bool × Bool =>
      (if b.1 then p u else 1 - p u) * (if b.2 then p v else 1 - p v) * g b.1 b.2)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · intro ω
    set ω₀ : Fin M → Bool := (splitTwoEquiv u v huv).symm ((false, false), fun x => ω x.1)
    have hGe : G ω = G ω₀ := by
      apply hG
      intro x hx1 hx2
      simp [ω₀, splitTwoEquiv, hx1, hx2]
    change prodProb p ω * (g (ω u) (ω v) * G ω) =
      ((if ω u then p u else 1 - p u) * (if ω v then p v else 1 - p v) * g (ω u) (ω v)) *
      ((∏ x : {x : Fin M // x ≠ u ∧ x ≠ v}, if ω x.1 then p x.1 else 1 - p x.1) * G ω₀)
    unfold prodProb
    rw [prod_split_two huv, hGe]
    ring

/-- Independence factorization for two distinct coordinates `u ≠ v` under `prodProb`. -/
theorem sum_prodProb_mul_factor_two {M : ℕ} (p : Fin M → ℝ)
    {u v : Fin M} (huv : u ≠ v)
    (g : Bool → Bool → ℝ) (G : (Fin M → Bool) → ℝ)
    (hG : ∀ ω₁ ω₂ : Fin M → Bool, (∀ x, x ≠ u → x ≠ v → ω₁ x = ω₂ x) → G ω₁ = G ω₂) :
    ∑ ω : Fin M → Bool, prodProb p ω * (g (ω u) (ω v) * G ω) =
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then p u else 1 - p u) * (if b₂ then p v else 1 - p v) * g b₁ b₂) *
      (∑ ω : Fin M → Bool, prodProb p ω * G ω) := by
  have h1 := sum_prodProb_split_two p huv g G hG
  have h2 := sum_prodProb_split_two p huv (fun _ _ => (1 : ℝ)) G hG
  have hunit :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then p u else 1 - p u) * (if b₂ then p v else 1 - p v) * (1 : ℝ) = 1 := by
    simp
    ring
  simp only [one_mul] at h2
  rw [hunit, one_mul] at h2
  rw [h1, ← h2]

/-- A finset of directed pairs is vertex-disjoint if each pair has distinct endpoints
and distinct pairs share no endpoint. -/
def PairwiseDisjointPairs {ι : Type*} (E : Finset (ι × ι)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- MGF bound for a sum of indicators over pairwise vertex-disjoint pairs. -/
theorem pairs_mgf_le {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (E : Finset (Fin M × Fin M)) (hE : PairwiseDisjointPairs E)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∑ ω : Fin M → Bool,
      prodProb p ω *
        Real.exp (t * ∑ e ∈ E,
          ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)))
      ≤ Real.exp (t ^ 2 * (E.card : ℝ)) := by
  induction E using Finset.induction_on with
  | empty =>
    simp [sum_prodProb_eq_one]
  | @insert a E' ha ih =>
    have hE' : PairwiseDisjointPairs E' := by
      refine ⟨fun e he => hE.1 e (Finset.mem_insert_of_mem he),
        fun e₁ he₁ e₂ he₂ hne => hE.2 e₁ (Finset.mem_insert_of_mem he₁)
          e₂ (Finset.mem_insert_of_mem he₂) hne⟩
    have hauv : a.1 ≠ a.2 := hE.1 a (Finset.mem_insert_self a E')
    have hG_indep : ∀ ω₁ ω₂ : Fin M → Bool,
        (∀ x, x ≠ a.1 → x ≠ a.2 → ω₁ x = ω₂ x) →
        Real.exp (t * ∑ e ∈ E',
          ((if ω₁ e.1 = true ∧ ω₁ e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) =
        Real.exp (t * ∑ e ∈ E',
          ((if ω₂ e.1 = true ∧ ω₂ e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) := by
      intro ω₁ ω₂ hω
      congr 2
      apply Finset.sum_congr rfl
      intro e he
      have hne : a ≠ e := fun h => ha (h ▸ he)
      have hdisj := hE.2 a (Finset.mem_insert_self a E') e (Finset.mem_insert_of_mem he) hne
      rw [hω e.1 hdisj.1.symm hdisj.2.2.1.symm, hω e.2 hdisj.2.1.symm hdisj.2.2.2.symm]
    have hsplit :
        ∑ ω : Fin M → Bool,
          prodProb p ω *
            Real.exp (t * ∑ e ∈ insert a E',
              ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) =
        (∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ then p a.1 else 1 - p a.1) * (if b₂ then p a.2 else 1 - p a.2) *
            Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) - p a.1 * (1 - p a.2)))) *
        (∑ ω : Fin M → Bool,
          prodProb p ω *
            Real.exp (t * ∑ e ∈ E',
              ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)))) := by
      have hrew :
          ∑ ω : Fin M → Bool,
            prodProb p ω *
              Real.exp (t * ∑ e ∈ insert a E',
                ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) =
          ∑ ω : Fin M → Bool,
            prodProb p ω *
              (Real.exp (t * ((if ω a.1 = true ∧ ω a.2 = false then (1 : ℝ) else 0) -
                  p a.1 * (1 - p a.2))) *
                Real.exp (t * ∑ e ∈ E',
                  ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) -
                    p e.1 * (1 - p e.2)))) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [Finset.sum_insert ha, mul_add, Real.exp_add]
      rw [hrew]
      exact sum_prodProb_mul_factor_two p hauv
        (fun b₁ b₂ => Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) -
          p a.1 * (1 - p a.2))))
        (fun ω => Real.exp (t * ∑ e ∈ E',
          ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))))
        hG_indep
    rw [hsplit]
    have hfirst_nonneg :
        0 ≤ ∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ then p a.1 else 1 - p a.1) * (if b₂ then p a.2 else 1 - p a.2) *
            Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) -
              p a.1 * (1 - p a.2))) := by
      apply Finset.sum_nonneg
      intro b₁ _
      apply Finset.sum_nonneg
      intro b₂ _
      apply mul_nonneg (mul_nonneg _ _) (Real.exp_pos _).le
      · cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · linarith [(hp a.1).2]
        · exact (hp a.1).1
      · cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · linarith [(hp a.2).2]
        · exact (hp a.2).1
    have hsecond_nonneg :
        0 ≤ ∑ ω : Fin M → Bool,
          prodProb p ω *
            Real.exp (t * ∑ e ∈ E',
              ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) := by
      apply Finset.sum_nonneg
      intro ω _
      exact mul_nonneg (prodProb_nonneg p hp ω) (Real.exp_pos _).le
    have hfirst := pair_mgf_le (hp a.1).1 (hp a.1).2 (hp a.2).1 (hp a.2).2 ht
    have hsecond := ih hE'
    calc
      (∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ then p a.1 else 1 - p a.1) * (if b₂ then p a.2 else 1 - p a.2) *
            Real.exp (t * ((if b₁ = true ∧ b₂ = false then (1 : ℝ) else 0) -
              p a.1 * (1 - p a.2)))) *
        (∑ ω : Fin M → Bool,
          prodProb p ω *
            Real.exp (t * ∑ e ∈ E',
              ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))))
        ≤ Real.exp (t ^ 2) * Real.exp (t ^ 2 * (E'.card : ℝ)) :=
          mul_le_mul hfirst hsecond hsecond_nonneg (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((insert a E').card : ℝ)) := by
        rw [← Real.exp_add, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

/-- Upper-tail Chernoff bound for pairwise vertex-disjoint pairs. -/
theorem pairs_upper_tail {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (E : Finset (Fin M × Fin M)) (hE : PairwiseDisjointPairs E)
    {δ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset (Fin M → Bool))
    (hS : ∀ ω ∈ S, δ ≤ ∑ e ∈ E,
      ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))) :
    ∑ ω ∈ S, prodProb p ω ≤ Real.exp (-t * δ + t ^ 2 * (E.card : ℝ)) := by
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  exact exp_markov_le (prodProb p)
    (fun ω => ∑ e ∈ E,
      ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)))
    (prodProb_nonneg p hp) S ht0 hS (pairs_mgf_le p hp E hE ht)

/-- All index pairs `(a, b)` in `Fin M × Fin M` with difference `(a : ℤ) - (b : ℤ) = s`. -/
def shiftPairs (M : ℕ) (s : ℤ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun e => (e.1.val : ℤ) - (e.2.val : ℤ) = s

/-- Even-block half of `shiftPairs M s` with respect to step size `|s|`. -/
def shiftPairsEven (M : ℕ) (s : ℤ) : Finset (Fin M × Fin M) :=
  (shiftPairs M s).filter fun e => (e.2.val / s.natAbs) % 2 = 0

/-- Odd-block half of `shiftPairs M s` with respect to step size `|s|`. -/
def shiftPairsOdd (M : ℕ) (s : ℤ) : Finset (Fin M × Fin M) :=
  (shiftPairs M s).filter fun e => (e.2.val / s.natAbs) % 2 = 1

/-- Endpoints of a pair in `shiftPairs M s` (with `s ≠ 0`) have opposite block parity mod `2`. -/
private lemma shiftPairs_block_parity_ne {M : ℕ} {s : ℤ} (hs : s ≠ 0)
    {e : Fin M × Fin M} (he : e ∈ shiftPairs M s) :
    (e.1.val / s.natAbs) % 2 ≠ (e.2.val / s.natAbs) % 2 := by
  have hd : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  have hdiff : (e.1.val : ℤ) - (e.2.val : ℤ) = s := (Finset.mem_filter.mp he).2
  rcases Int.natAbs_eq s with hpos | hneg
  · have ha : e.1.val = e.2.val + s.natAbs := by omega
    rw [ha, Nat.add_div_right _ hd]
    omega
  · have hb : e.2.val = e.1.val + s.natAbs := by omega
    rw [hb, Nat.add_div_right _ hd]
    omega

/-- Any constant-block-parity subset of `shiftPairs M s` (for `s ≠ 0`) is pairwise disjoint. -/
private lemma shiftPairs_parity_pairwiseDisjoint {M : ℕ} {s : ℤ} (hs : s ≠ 0) (r : ℕ) :
    PairwiseDisjointPairs ((shiftPairs M s).filter fun e => (e.2.val / s.natAbs) % 2 = r) := by
  refine ⟨?_, ?_⟩
  · intro e he
    have he' : e ∈ shiftPairs M s := (Finset.mem_filter.mp he).1
    have hdiff : (e.1.val : ℤ) - (e.2.val : ℤ) = s := (Finset.mem_filter.mp he').2
    intro h
    rw [h, sub_self] at hdiff
    exact hs hdiff.symm
  · intro e₁ he₁ e₂ he₂ hne
    have he₁s : e₁ ∈ shiftPairs M s := (Finset.mem_filter.mp he₁).1
    have he₂s : e₂ ∈ shiftPairs M s := (Finset.mem_filter.mp he₂).1
    have hr₁ : (e₁.2.val / s.natAbs) % 2 = r := (Finset.mem_filter.mp he₁).2
    have hr₂ : (e₂.2.val / s.natAbs) % 2 = r := (Finset.mem_filter.mp he₂).2
    have hd₁ : (e₁.1.val : ℤ) - (e₁.2.val : ℤ) = s := (Finset.mem_filter.mp he₁s).2
    have hd₂ : (e₂.1.val : ℤ) - (e₂.2.val : ℤ) = s := (Finset.mem_filter.mp he₂s).2
    have hp₁ := shiftPairs_block_parity_ne hs he₁s
    have hp₂ := shiftPairs_block_parity_ne hs he₂s
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply hne
      ext
      · exact congrArg Fin.val h
      · have : (e₁.1.val : ℤ) = (e₂.1.val : ℤ) := congrArg (fun x : Fin M => (x.val : ℤ)) h
        omega
    · intro h
      apply hp₁
      rw [h, hr₁, hr₂]
    · intro h
      apply hp₂
      rw [← h, hr₁, hr₂]
    · intro h
      apply hne
      ext
      · have : (e₁.2.val : ℤ) = (e₂.2.val : ℤ) := congrArg (fun x : Fin M => (x.val : ℤ)) h
        omega
      · exact congrArg Fin.val h

/-- `shiftPairsEven M s` consists of pairwise vertex-disjoint pairs whenever `s ≠ 0`. -/
theorem shiftPairsEven_pairwiseDisjoint (M : ℕ) {s : ℤ} (hs : s ≠ 0) :
    PairwiseDisjointPairs (shiftPairsEven M s) :=
  shiftPairs_parity_pairwiseDisjoint hs 0

/-- `shiftPairsOdd M s` consists of pairwise vertex-disjoint pairs whenever `s ≠ 0`. -/
theorem shiftPairsOdd_pairwiseDisjoint (M : ℕ) {s : ℤ} (hs : s ≠ 0) :
    PairwiseDisjointPairs (shiftPairsOdd M s) :=
  shiftPairs_parity_pairwiseDisjoint hs 1

/-- `shiftPairsEven M s` and `shiftPairsOdd M s` are disjoint. -/
theorem shiftPairs_disjoint_even_odd (M : ℕ) (s : ℤ) :
    Disjoint (shiftPairsEven M s) (shiftPairsOdd M s) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 : (e.2.val / s.natAbs) % 2 = 0 := (Finset.mem_filter.mp he1).2
  have h2 : (e.2.val / s.natAbs) % 2 = 1 := (Finset.mem_filter.mp he2).2
  omega

/-- `shiftPairsEven M s` and `shiftPairsOdd M s` partition `shiftPairs M s`. -/
theorem shiftPairs_union_even_odd (M : ℕ) (s : ℤ) :
    shiftPairsEven M s ∪ shiftPairsOdd M s = shiftPairs M s := by
  ext e
  simp only [Finset.mem_union, shiftPairsEven, shiftPairsOdd, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Nat.mod_two_eq_zero_or_one (e.2.val / s.natAbs) with h0 | h1
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h1⟩

/-- Every shift has at most `M` pairs in `Fin M × Fin M`. -/
theorem shiftPairs_card_le (M : ℕ) (s : ℤ) : (shiftPairs M s).card ≤ M := by
  have hinj : Set.InjOn Prod.fst (shiftPairs M s : Set (Fin M × Fin M)) := by
    intro e₁ he₁ e₂ he₂ h
    have hd₁ : (e₁.1.val : ℤ) - (e₁.2.val : ℤ) = s := (Finset.mem_filter.mp he₁).2
    have hd₂ : (e₂.1.val : ℤ) - (e₂.2.val : ℤ) = s := (Finset.mem_filter.mp he₂).2
    ext
    · exact congrArg Fin.val h
    · have : (e₁.1.val : ℤ) = (e₂.1.val : ℤ) := congrArg (fun x : Fin M => (x.val : ℤ)) h
      omega
  calc
    (shiftPairs M s).card = ((shiftPairs M s).image Prod.fst).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = M := Fintype.card_fin M

/-- If `|s| ≥ M`, then `shiftPairs M s` is empty. -/
theorem shiftPairs_eq_empty_of_abs_ge {M : ℕ} {s : ℤ} (hs : (M : ℤ) ≤ |s|) :
    shiftPairs M s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hdiff : (e.1.val : ℤ) - (e.2.val : ℤ) = s := (Finset.mem_filter.mp he).2
  have ha : (e.1.val : ℤ) < M := by exact_mod_cast e.1.isLt
  have hb : (e.2.val : ℤ) < M := by exact_mod_cast e.2.isLt
  have ha0 : (0 : ℤ) ≤ e.1.val := Int.natCast_nonneg _
  have hb0 : (0 : ℤ) ≤ e.2.val := Int.natCast_nonneg _
  have habs : |s| < (M : ℤ) := by
    rw [← hdiff, abs_lt]
    constructor <;> omega
  omega

/-- Elementary decay bound: for `c > 0`, there is `N₀` such that
`(8 * N + 4) * exp (-c * N) < 1` for all `N ≥ N₀`. -/
private lemma linear_mul_exp_neg_lt_one {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (8 * (N : ℝ) + 4) * Real.exp (-c * (N : ℝ)) < 1 := by
  refine ⟨Nat.ceil (24 / c ^ 2) + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hN_gt : 24 / c ^ 2 < (N : ℝ) := by
    have hceil : 24 / c ^ 2 ≤ (Nat.ceil (24 / c ^ 2) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (24 / c ^ 2) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (24 / c ^ 2) < N)
    linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hquad : 8 * (N : ℝ) + 4 < (c * (N : ℝ)) ^ 2 / 2 := by
    have h1 : 24 < c ^ 2 * (N : ℝ) := by
      have := (div_lt_iff₀ hc2).mp hN_gt
      linarith
    have h2 : 24 * (N : ℝ) < c ^ 2 * (N : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    nlinarith
  have hsum : ∑ i ∈ Finset.range 3, (c * (N : ℝ)) ^ i / (i.factorial : ℝ) ≤
      Real.exp (c * (N : ℝ)) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg N)) 3
  have hexp_gt : 8 * (N : ℝ) + 4 < Real.exp (c * (N : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hcn0 : 0 ≤ c * (N : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg N)
    linarith
  have hexp_pos : 0 < Real.exp (c * (N : ℝ)) := Real.exp_pos _
  calc
    (8 * (N : ℝ) + 4) * Real.exp (-c * (N : ℝ))
      = (8 * (N : ℝ) + 4) * (Real.exp (c * (N : ℝ)))⁻¹ := by
        rw [← Real.exp_neg, neg_mul]
    _ < Real.exp (c * (N : ℝ)) * (Real.exp (c * (N : ℝ)))⁻¹ :=
        mul_lt_mul_of_pos_right hexp_gt (inv_pos.mpr hexp_pos)
    _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

/-- Union bound for finite sums of nonnegative functions. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- BiUnion bound for finite sums of nonnegative functions. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {g : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

/-- Main existence theorem: for any `ε > 0`, for all sufficiently large `N` and any `M ≤ 2 * N`
with marginals `p : Fin M → [0, 1]`, there exists a Boolean coloring `ω : Fin M → Bool` whose
total count is within `ε * N` of `∑ p` and whose shift overlap for every nonzero shift `s`
exceeds the expected overlap by at most `2 * ε * N`. -/
theorem exists_good_coloring
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (p : Fin M → ℝ),
      N₀ ≤ N → M ≤ 2 * N → (∀ x, 0 ≤ p x ∧ p x ≤ 1) →
      ∃ ω : Fin M → Bool,
        |((Finset.univ.filter (fun x => ω x = true)).card : ℝ) - ∑ x, p x| ≤ ε * N ∧
        ∀ s : ℤ, s ≠ 0 →
          ((shiftPairs M s).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).card ≤
            (∑ e ∈ shiftPairs M s, p e.1 * (1 - p e.2)) + 2 * ε * N := by
  classical
  set t : ℝ := min 1 (ε / 4)
  have ht0 : 0 < t := lt_min zero_lt_one (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_eps : t ≤ ε / 4 := min_le_right _ _
  set c : ℝ := t * ε / 2
  have hc : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := linear_mul_exp_neg_lt_one hc
  refine ⟨N₀, fun N M p hN hM hp => ?_⟩
  have hM_real : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hM
  have hexp_bound : ∀ K : ℕ, K ≤ M →
      -t * (ε * (N : ℝ)) + t ^ 2 * (K : ℝ) ≤ -c * (N : ℝ) := by
    intro K hK
    have hK_real : (K : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hK) hM_real
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : t ^ 2 * (K : ℝ) ≤ t ^ 2 * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hK_real (sq_nonneg t)
    have h2 : t ^ 2 * (2 * (N : ℝ)) ≤ (t * (ε / 2)) * (N : ℝ) := by
      have : 2 * t ^ 2 ≤ t * (ε / 2) := by nlinarith
      nlinarith [mul_nonneg ht0.le hN0]
    dsimp only [c]
    nlinarith
  let S_M : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  let BadCardUp : Finset (Fin M → Bool) :=
    Finset.univ.filter fun ω =>
      ε * (N : ℝ) < ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)
  let BadCardDown : Finset (Fin M → Bool) :=
    Finset.univ.filter fun ω =>
      ε * (N : ℝ) < -(∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x))
  let BadEven : ℤ → Finset (Fin M → Bool) := fun s =>
    Finset.univ.filter fun ω =>
      ε * (N : ℝ) < ∑ e ∈ shiftPairsEven M s,
        ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
  let BadOdd : ℤ → Finset (Fin M → Bool) := fun s =>
    Finset.univ.filter fun ω =>
      ε * (N : ℝ) < ∑ e ∈ shiftPairsOdd M s,
        ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
  let Bad : Finset (Fin M → Bool) :=
    BadCardUp ∪ BadCardDown ∪ S_M.biUnion BadEven ∪ S_M.biUnion BadOdd
  have hP_up : ∑ ω ∈ BadCardUp, prodProb p ω ≤ Real.exp (-c * (N : ℝ)) := by
    calc
      ∑ ω ∈ BadCardUp, prodProb p ω
        ≤ Real.exp (-t * (ε * (N : ℝ)) + t ^ 2 * (M : ℝ)) :=
          singleton_upper_tail p hp ht0.le ht1 BadCardUp
            (fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2)
      _ ≤ Real.exp (-c * (N : ℝ)) := Real.exp_le_exp.mpr (hexp_bound M le_rfl)
  have hP_down : ∑ ω ∈ BadCardDown, prodProb p ω ≤ Real.exp (-c * (N : ℝ)) := by
    calc
      ∑ ω ∈ BadCardDown, prodProb p ω
        ≤ Real.exp (-t * (ε * (N : ℝ)) + t ^ 2 * (M : ℝ)) :=
          singleton_lower_tail p hp ht0.le ht1 BadCardDown
            (fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2)
      _ ≤ Real.exp (-c * (N : ℝ)) := Real.exp_le_exp.mpr (hexp_bound M le_rfl)
  have hP_even : ∀ s ∈ S_M, ∑ ω ∈ BadEven s, prodProb p ω ≤ Real.exp (-c * (N : ℝ)) := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hcard : (shiftPairsEven M s).card ≤ M :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (shiftPairs_card_le M s)
    calc
      ∑ ω ∈ BadEven s, prodProb p ω
        ≤ Real.exp (-t * (ε * (N : ℝ)) + t ^ 2 * ((shiftPairsEven M s).card : ℝ)) :=
          pairs_upper_tail p hp (shiftPairsEven M s)
            (shiftPairsEven_pairwiseDisjoint M hs0) ht0.le ht1 (BadEven s)
            (fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2)
      _ ≤ Real.exp (-c * (N : ℝ)) := Real.exp_le_exp.mpr (hexp_bound _ hcard)
  have hP_odd : ∀ s ∈ S_M, ∑ ω ∈ BadOdd s, prodProb p ω ≤ Real.exp (-c * (N : ℝ)) := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hcard : (shiftPairsOdd M s).card ≤ M :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (shiftPairs_card_le M s)
    calc
      ∑ ω ∈ BadOdd s, prodProb p ω
        ≤ Real.exp (-t * (ε * (N : ℝ)) + t ^ 2 * ((shiftPairsOdd M s).card : ℝ)) :=
          pairs_upper_tail p hp (shiftPairsOdd M s)
            (shiftPairsOdd_pairwiseDisjoint M hs0) ht0.le ht1 (BadOdd s)
            (fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2)
      _ ≤ Real.exp (-c * (N : ℝ)) := Real.exp_le_exp.mpr (hexp_bound _ hcard)
  have hS_card : (S_M.card : ℝ) ≤ 4 * (N : ℝ) + 1 := by
    have h1 : S_M.card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    have h2 : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]
      omega
    have h3 : S_M.card ≤ 4 * N + 1 := by omega
    exact_mod_cast h3
  have hBad_prob : ∑ ω ∈ Bad, prodProb p ω < 1 := by
    have hnonneg : ∀ ω : Fin M → Bool, 0 ≤ prodProb p ω := prodProb_nonneg p hp
    have hu1 :
        ∑ ω ∈ Bad, prodProb p ω ≤
          ∑ ω ∈ BadCardUp ∪ BadCardDown ∪ S_M.biUnion BadEven, prodProb p ω +
            ∑ ω ∈ S_M.biUnion BadOdd, prodProb p ω :=
      sum_union_le_of_nonneg hnonneg
    have hu2 :
        ∑ ω ∈ BadCardUp ∪ BadCardDown ∪ S_M.biUnion BadEven, prodProb p ω ≤
          ∑ ω ∈ BadCardUp ∪ BadCardDown, prodProb p ω +
            ∑ ω ∈ S_M.biUnion BadEven, prodProb p ω :=
      sum_union_le_of_nonneg hnonneg
    have hu3 :
        ∑ ω ∈ BadCardUp ∪ BadCardDown, prodProb p ω ≤
          ∑ ω ∈ BadCardUp, prodProb p ω + ∑ ω ∈ BadCardDown, prodProb p ω :=
      sum_union_le_of_nonneg hnonneg
    have hb1 : ∑ ω ∈ S_M.biUnion BadEven, prodProb p ω ≤
        ∑ s ∈ S_M, ∑ ω ∈ BadEven s, prodProb p ω :=
      sum_biUnion_le_of_nonneg hnonneg
    have hb2 : ∑ ω ∈ S_M.biUnion BadOdd, prodProb p ω ≤
        ∑ s ∈ S_M, ∑ ω ∈ BadOdd s, prodProb p ω :=
      sum_biUnion_le_of_nonneg hnonneg
    have hbe : ∑ s ∈ S_M, ∑ ω ∈ BadEven s, prodProb p ω ≤
        (S_M.card : ℝ) * Real.exp (-c * (N : ℝ)) := by
      calc
        ∑ s ∈ S_M, ∑ ω ∈ BadEven s, prodProb p ω
          ≤ ∑ _s ∈ S_M, Real.exp (-c * (N : ℝ)) := Finset.sum_le_sum hP_even
        _ = (S_M.card : ℝ) * Real.exp (-c * (N : ℝ)) := by simp
    have hbo : ∑ s ∈ S_M, ∑ ω ∈ BadOdd s, prodProb p ω ≤
        (S_M.card : ℝ) * Real.exp (-c * (N : ℝ)) := by
      calc
        ∑ s ∈ S_M, ∑ ω ∈ BadOdd s, prodProb p ω
          ≤ ∑ _s ∈ S_M, Real.exp (-c * (N : ℝ)) := Finset.sum_le_sum hP_odd
        _ = (S_M.card : ℝ) * Real.exp (-c * (N : ℝ)) := by simp
    have htot :
        ∑ ω ∈ Bad, prodProb p ω ≤
          (2 + 2 * (S_M.card : ℝ)) * Real.exp (-c * (N : ℝ)) := by
      linarith
    have hlin : (2 + 2 * (S_M.card : ℝ)) * Real.exp (-c * (N : ℝ)) ≤
        (8 * (N : ℝ) + 4) * Real.exp (-c * (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    exact lt_of_le_of_lt (le_trans htot hlin) (hN₀ N hN)
  have hexists : ∃ ω : Fin M → Bool, ω ∉ Bad := by
    by_contra hall
    push Not at hall
    have huniv : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, sum_prodProb_eq_one] at hBad_prob
    exact lt_irrefl _ hBad_prob
  obtain ⟨ω, hω⟩ := hexists
  have hnotUp : ω ∉ BadCardUp := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hnotDown : ω ∉ BadCardDown := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hnotEven : ∀ s ∈ S_M, ω ∉ BadEven s := fun s hs h =>
    hω (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)))
  have hnotOdd : ∀ s ∈ S_M, ω ∉ BadOdd s := fun s hs h =>
    hω (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, h⟩))
  refine ⟨ω, ?_, ?_⟩
  · have hsum_card :
        ((Finset.univ.filter (fun x : Fin M => ω x = true)).card : ℝ) - ∑ x : Fin M, p x =
          ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole]
    rw [hsum_card, abs_le]
    have hup : ∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x) ≤ ε * (N : ℝ) := by
      by_contra h
      exact hnotUp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
    have hdn : -(∑ x : Fin M, ((if ω x then (1 : ℝ) else 0) - p x)) ≤ ε * (N : ℝ) := by
      by_contra h
      exact hnotDown (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
    constructor <;> linarith
  · intro s hs0
    by_cases hsM : |s| < (M : ℤ)
    · have hs_mem : s ∈ S_M := by
        rw [Finset.mem_erase, Finset.mem_Icc]
        have h1 := abs_lt.mp hsM
        exact ⟨hs0, by omega, by omega⟩
      have heven :
          ∑ e ∈ shiftPairsEven M s,
            ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
          ≤ ε * (N : ℝ) := by
        by_contra h
        exact hnotEven s hs_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
      have hodd :
          ∑ e ∈ shiftPairsOdd M s,
            ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
          ≤ ε * (N : ℝ) := by
        by_contra h
        exact hnotOdd s hs_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
      have htot_sum :
          ∑ e ∈ shiftPairs M s,
            ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
          ≤ 2 * ε * (N : ℝ) := by
        rw [← shiftPairs_union_even_odd M s,
          Finset.sum_union (shiftPairs_disjoint_even_odd M s)]
        linarith
      have hcast :
          (((shiftPairs M s).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).card : ℝ) -
            ∑ e ∈ shiftPairs M s, p e.1 * (1 - p e.2) =
          ∑ e ∈ shiftPairs M s,
            ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole]
      linarith
    · have hempty : shiftPairs M s = ∅ :=
        shiftPairs_eq_empty_of_abs_ge (not_lt.mp hsM)
      rw [hempty]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_empty, zero_add]
      positivity

end Erdos36.Ws60
