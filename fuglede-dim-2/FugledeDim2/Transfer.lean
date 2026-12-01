/-
Copyright 2026 Mira Leung.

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

public import FugledeDim2.Defs
public import Mathlib

@[expose] public section

namespace Fuglede

namespace FugledeDim2.Transfer

/-
# Finite-to-Infinite Transference (Proposition 2.1 of Tao Zhang, arXiv:2607.15632)

Formalizes:
1. Block lift `A[k]` of a finite subset `A ⊆ ZMod n₁ × ZMod n₂` into `ℤ × ℤ`.
2. Forward spectral transfer: a discrete spectrum `Λ` of `A` lifts to a `ℤ²`-incongruent
   orthogonal frequency set `Λ[k]` of cardinality `|Λ| * k² = |A[k]|`.
3. Quantitative non-tiling transfer: if `A` does not tile `ZMod n₁ × ZMod n₂`, `k ≥ 3`,
   and `8 * n₁ * n₂ < A.card * k`, then `A[k]` does not tile `ℤ × ℤ` by translations.
-/

/-- A finite subset `F ⊆ ℤ × ℤ` tiles `ℤ × ℤ` by translations if there is a translation
set `S ⊆ ℤ × ℤ` such that every `z ∈ ℤ × ℤ` has a unique representation `a + s = z`
with `a ∈ F` and `s ∈ S`. -/
def DiscreteTiles (F : Finset (ℤ × ℤ)) : Prop :=
  ∃ S : Set (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! p : {a // a ∈ F} × S,
    (p.1.1.1 + p.2.1.1, p.1.1.2 + p.2.1.2) = z

/-- Pointwise block lift sending `(a, j) ∈ (ZMod n₁ × ZMod n₂) × (Fin k × Fin k)` to
`(a₁.val + n₁ * j₁.val, a₂.val + n₂ * j₂.val) ∈ ℤ × ℤ`. -/
def liftPoint (n₁ n₂ : ℕ) {k : ℕ} (a : ZMod n₁ × ZMod n₂) (j : Fin k × Fin k) : ℤ × ℤ :=
  ((a.1.val : ℤ) + (n₁ : ℤ) * (j.1.val : ℤ), (a.2.val : ℤ) + (n₂ : ℤ) * (j.2.val : ℤ))

/-- Block lift `A[k] = A + Q_k ⊆ ℤ × ℤ` of `A ⊆ ZMod n₁ × ZMod n₂`. -/
def liftSet (n₁ n₂ k : ℕ) (A : Finset (ZMod n₁ × ZMod n₂)) : Finset (ℤ × ℤ) :=
  (A ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).image
    (fun p => liftPoint n₁ n₂ p.1 p.2)

lemma nat_div_mod_inj {n a₁ a₂ j₁ j₂ : ℕ} (hn : 0 < n)
    (ha₁ : a₁ < n) (ha₂ : a₂ < n)
    (h : a₁ + n * j₁ = a₂ + n * j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hmod : (a₁ + n * j₁) % n = (a₂ + n * j₂) % n := congrArg (· % n) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  refine ⟨hmod, ?_⟩
  rw [hmod] at h
  have hmul : n * j₁ = n * j₂ := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hn hmul

/-- When `0 < n₁` and `0 < n₂`, the block lift map `(a, j) ↦ liftPoint n₁ n₂ a j` is injective. -/
lemma liftPoint_injective {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Function.Injective (fun p : (ZMod n₁ × ZMod n₂) × (Fin k × Fin k) =>
      liftPoint n₁ n₂ p.1 p.2) := by
  have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
  have : NeZero n₂ := ⟨Nat.ne_of_gt hn₂⟩
  rintro ⟨⟨a₁, a₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨b₁, b₂⟩, ⟨l₁, l₂⟩⟩ h
  simp only [liftPoint, Prod.mk.injEq] at h
  have h1 : a₁.val + n₁ * j₁.val = b₁.val + n₁ * l₁.val := by exact_mod_cast h.1
  have h2 : a₂.val + n₂ * j₂.val = b₂.val + n₂ * l₂.val := by exact_mod_cast h.2
  obtain ⟨ha1, hj1⟩ := nat_div_mod_inj hn₁ (ZMod.val_lt a₁) (ZMod.val_lt b₁) h1
  obtain ⟨ha2, hj2⟩ := nat_div_mod_inj hn₂ (ZMod.val_lt a₂) (ZMod.val_lt b₂) h2
  ext
  · exact ZMod.val_injective n₁ ha1
  · exact ZMod.val_injective n₂ ha2
  · exact hj1
  · exact hj2

/-- Cardinality of the block lift: `|A[k]| = |A| * k²`. -/
lemma card_liftSet {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (A : Finset (ZMod n₁ × ZMod n₂)) :
    (liftSet n₁ n₂ k A).card = A.card * k ^ 2 := by
  unfold liftSet
  rw [Finset.card_image_of_injective _ (liftPoint_injective hn₁ hn₂)]
  simp [Finset.card_product, sq]

/- ### Part (i)-forward: Explicit Spectral Lift -/

/-- Lifted frequency in `[0, 1)²` corresponding to `(u, s) ∈ Λ × (Fin k × Fin k)`. -/
noncomputable def liftFreq (n₁ n₂ k : ℕ) (u : ZMod n₁ × ZMod n₂) (s : Fin k × Fin k) : ℝ × ℝ :=
  (((u.1.val : ℝ) + (s.1.val : ℝ) / k) / n₁, ((u.2.val : ℝ) + (s.2.val : ℝ) / k) / n₂)

lemma liftFreq_coord_bounds {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (u : ZMod n) (s : Fin k) :
    0 ≤ ((u.val : ℝ) + (s.val : ℝ) / k) / n ∧
    ((u.val : ℝ) + (s.val : ℝ) / k) / n < 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_lt : (s.val : ℝ) / k < 1 := by
    rw [div_lt_one hkR]
    exact Nat.cast_lt.mpr s.isLt
  have hu_le : (u.val : ℝ) + 1 ≤ n := by
    have : u.val + 1 ≤ n := ZMod.val_lt u
    exact_mod_cast this
  constructor
  · positivity
  · rw [div_lt_one hnR]
    linarith

lemma liftFreq_coord_mod_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {u v : ZMod n} {s t : Fin k} {m : ℤ}
    (hm : ((u.val : ℝ) + (s.val : ℝ) / k) / n - ((v.val : ℝ) + (t.val : ℝ) / k) / n = (m : ℝ)) :
    u = v ∧ s = t := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := liftFreq_coord_bounds hn hk u s
  have h2 := liftFreq_coord_bounds hn hk v t
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
  have hm_lt : (m : ℝ) < 1 := by linarith
  have hm_gtZ : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_ltZ : m < (1 : ℤ) := by exact_mod_cast hm_lt
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, sub_eq_zero] at hm
  have hnum : (u.val : ℝ) + (s.val : ℝ) / k = (v.val : ℝ) + (t.val : ℝ) / k := by
    rwa [div_left_inj' (ne_of_gt hnR)] at hm
  have hmul : (u.val : ℝ) * k + (s.val : ℝ) = (v.val : ℝ) * k + (t.val : ℝ) := by
    have := congrArg (· * (k : ℝ)) hnum
    simp only [add_mul, div_mul_cancel₀ _ (ne_of_gt hkR)] at this
    exact this
  have hnat : s.val + k * u.val = t.val + k * v.val := by
    have hnat' : u.val * k + s.val = v.val * k + t.val := by exact_mod_cast hmul
    linarith
  obtain ⟨hs, hu⟩ := nat_div_mod_inj hk s.isLt t.isLt hnat
  exact ⟨ZMod.val_injective n hu, Fin.ext hs⟩

/-- Distinct lifted frequency indices `(u, s) ≠ (v, t)` have frequencies distinct modulo `ℤ²`. -/
lemma liftFreq_mod_ne {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {u v : ZMod n₁ × ZMod n₂} {s t : Fin k × Fin k} (h : (u, s) ≠ (v, t)) :
    ¬ (∃ m : ℤ × ℤ,
      (liftFreq n₁ n₂ k u s).1 - (liftFreq n₁ n₂ k v t).1 = m.1 ∧
      (liftFreq n₁ n₂ k u s).2 - (liftFreq n₁ n₂ k v t).2 = m.2) := by
  rintro ⟨⟨m₁, m₂⟩, hm₁, hm₂⟩
  simp only [liftFreq] at hm₁ hm₂
  obtain ⟨hu₁, hs₁⟩ := liftFreq_coord_mod_eq hn₁ hk hm₁
  obtain ⟨hu₂, hs₂⟩ := liftFreq_coord_mod_eq hn₂ hk hm₂
  apply h
  exact Prod.ext (Prod.ext hu₁ hu₂) (Prod.ext hs₁ hs₂)

lemma geom_sum_exp_fin_eq_zero {k : ℕ} (hk : 0 < k) {a b : Fin k} (hab : a ≠ b) :
    ∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I *
      ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j.val : ℝ))) = 0 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b.val : ℝ) - (a.val : ℝ)) / k))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j : ℝ))) =
      ζ ^ j := by
    intro j
    change Complex.exp _ = (Complex.exp _) ^ j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : ∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I *
      ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j.val : ℝ))) = ∑ j ∈ Finset.range k, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    refine Finset.sum_congr rfl fun j _ => hpow j.val
  rw [hsum]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : ((((b.val : ℝ) - (a.val : ℝ)) / k : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * ↑Real.pi * Complex.I * ↑(((b.val : ℝ) - (a.val : ℝ)) / (k : ℝ))
            = ↑m * (2 * ↑Real.pi * Complex.I) := by simpa [mul_assoc] using hm
        _ = 2 * ↑Real.pi * Complex.I * ↑m := by ring
    have hEqR : ((b.val : ℝ) - (a.val : ℝ)) / k = (m : ℝ) := by
      have := congrArg Complex.re hEqC
      simpa using this
    have hb_lt : (b.val : ℝ) < k := Nat.cast_lt.mpr b.isLt
    have ha_lt : (a.val : ℝ) < k := Nat.cast_lt.mpr a.isLt
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by
      rw [← hEqR, lt_div_iff₀ hkR]
      linarith [Nat.cast_nonneg (α := ℝ) b.val]
    have hm_lt : (m : ℝ) < 1 := by
      rw [← hEqR, div_lt_iff₀ hkR]
      linarith [Nat.cast_nonneg (α := ℝ) a.val]
    have hm0 : m = 0 := by
      have hgt : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      have hlt : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    rw [hm0, Int.cast_zero, div_eq_zero_iff] at hEqR
    rcases hEqR with hba | hk0
    · have : b.val = a.val := by exact_mod_cast sub_eq_zero.mp hba
      exact hab (Fin.ext this.symm)
    · linarith
  have hζ_pow : ζ ^ k = 1 := by
    rw [← hpow k]
    have harg : 2 * ↑Real.pi * Complex.I *
        ((((b.val : ℂ) - (a.val : ℂ)) / (k : ℂ)) * (k : ℂ)) =
        (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [div_mul_cancel₀ _ hkC]
      push_cast
      ring
    simp only [Complex.ofReal_natCast]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I ((b.val : ℤ) - (a.val : ℤ))
  have hmul : (∑ j ∈ Finset.range k, ζ ^ j) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

lemma exp_two_pi_I_mul_add_int (x : ℂ) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (x + m)) =
    Complex.exp (2 * Real.pi * Complex.I * x) := by
  rw [mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, mul_one]

/-- Orthogonality of lifted frequencies on `A[k]`, valid for every `k ≥ 1`. -/
lemma liftFreq_orth {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {A Λ : Finset (ZMod n₁ × ZMod n₂)}
    (h_orth : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0)
    {u v : ZMod n₁ × ZMod n₂} (hu : u ∈ Λ) (hv : v ∈ Λ)
    {s t : Fin k × Fin k} (hne : (u, s) ≠ (v, t)) :
    ∑ x ∈ liftSet n₁ n₂ k A,
      Complex.exp (2 * Real.pi * Complex.I *
        (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * (x.1 : ℝ) +
         ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * (x.2 : ℝ))) = 0 := by
  have hn₁R : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₁)
  have hn₂R : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₂)
  unfold liftSet
  rw [Finset.sum_image (fun p _ q _ hpq => liftPoint_injective hn₁ hn₂ hpq)]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  let Δ₁ : ℝ := (liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1
  let Δ₂ : ℝ := (liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2
  have hsplit : ∀ (a : ZMod n₁ × ZMod n₂) (j₁ j₂ : Fin k),
      Complex.exp (2 * Real.pi * Complex.I *
        (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
         ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ))) := by
    intro a j₁ j₂
    let m : ℤ := ((v.1.val : ℤ) - (u.1.val : ℤ)) * (j₁.val : ℤ) +
                 ((v.2.val : ℤ) - (u.2.val : ℤ)) * (j₂.val : ℤ)
    have hphase :
        (((liftFreq n₁ n₂ k v t).1 : ℂ) - ((liftFreq n₁ n₂ k u s).1 : ℂ)) *
          ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℂ) +
        (((liftFreq n₁ n₂ k v t).2 : ℂ) - ((liftFreq n₁ n₂ k u s).2 : ℂ)) *
          ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℂ) =
        (((Δ₁ : ℂ) * (a.1.val : ℂ) + (Δ₂ : ℂ) * (a.2.val : ℂ)) +
         ((((t.1.val : ℂ) - (s.1.val : ℂ)) / (k : ℂ)) * (j₁.val : ℂ)) +
         ((((t.2.val : ℂ) - (s.2.val : ℂ)) / (k : ℂ)) * (j₂.val : ℂ))) + (m : ℂ) := by
      have hR : Δ₁ * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
          Δ₂ * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ) =
          (Δ₁ * (a.1.val : ℝ) + Δ₂ * (a.2.val : ℝ) +
           (((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ) +
           (((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)) + (m : ℝ) := by
        simp only [Δ₁, Δ₂, liftFreq, liftPoint, m]
        push_cast
        field_simp [hn₁R, hn₂R]
        ring
      have hC := congrArg Complex.ofReal hR
      simpa only [Δ₁, Δ₂, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using hC
    have hexp_eq :
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((liftFreq n₁ n₂ k v t).1 : ℂ) - ((liftFreq n₁ n₂ k u s).1 : ℂ)) *
            ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℂ) +
           (((liftFreq n₁ n₂ k v t).2 : ℂ) - ((liftFreq n₁ n₂ k u s).2 : ℂ)) *
            ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℂ) + (Δ₂ : ℂ) * (a.2.val : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((t.1.val : ℂ) - (s.1.val : ℂ)) / (k : ℂ)) * (j₁.val : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((t.2.val : ℂ) - (s.2.val : ℂ)) / (k : ℂ)) * (j₂.val : ℂ))) := by
      rw [hphase, exp_two_pi_I_mul_add_int]
      simp only [mul_add, Complex.exp_add]
    simpa only [Complex.ofReal_intCast, Complex.ofReal_natCast] using hexp_eq
  have hfactor :
      ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        Complex.exp (2 * Real.pi * Complex.I *
          (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
           ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ))) =
      (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ)))) *
      (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
        ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
      (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
        ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
    calc
      ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          Complex.exp (2 * Real.pi * Complex.I *
            (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
             ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ)))
          = ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
              Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ))) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => hsplit a j₁ j₂
      _ = ∑ a ∈ A, ∑ j₁ : Fin k,
            (Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
             Complex.exp (2 * Real.pi * Complex.I *
               ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
            (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
              ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ A,
            (Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
             (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
               ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))))) *
            (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
              ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ)))) *
          (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
            ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
          (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
            ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hfactor]
  by_cases hs1 : s.1 = t.1
  · by_cases hs2 : s.2 = t.2
    · have hst : s = t := Prod.ext hs1 hs2
      have huv : u ≠ v := fun h => hne (Prod.ext h hst)
      have hΔ₁ : (Δ₁ : ℂ) = (((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁ : ℂ) := by
        have : Δ₁ = ((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁ := by
          simp only [Δ₁, liftFreq, hs1]; ring
        rw [this]
        push_cast
        rfl
      have hΔ₂ : (Δ₂ : ℂ) = (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂ : ℂ) := by
        have : Δ₂ = ((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂ := by
          simp only [Δ₂, liftFreq, hs2]; ring
        rw [this]
        push_cast
        rfl
      rw [hΔ₁, hΔ₂, h_orth u hu v hv huv, zero_mul, zero_mul]
    · rw [geom_sum_exp_fin_eq_zero hk hs2, mul_zero]
  · rw [geom_sum_exp_fin_eq_zero hk hs1, mul_zero, zero_mul]

/-- Bundled forward spectral transfer conditions for `A[k]` and `Λ[k]`. -/
lemma lift_spectral_conditions {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {A Λ : Finset (ZMod n₁ × ZMod n₂)} (hcard : Λ.card = A.card)
    (h_orth : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0) :
    (Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).card =
      (liftSet n₁ n₂ k A).card ∧
    (∀ p ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
     ∀ q ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
       p ≠ q →
       ¬ (∃ m : ℤ × ℤ,
         (liftFreq n₁ n₂ k p.1 p.2).1 - (liftFreq n₁ n₂ k q.1 q.2).1 = m.1 ∧
         (liftFreq n₁ n₂ k p.1 p.2).2 - (liftFreq n₁ n₂ k q.1 q.2).2 = m.2)) ∧
    (∀ p ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
     ∀ q ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
       p ≠ q →
       ∑ x ∈ liftSet n₁ n₂ k A,
         Complex.exp (2 * Real.pi * Complex.I *
           (((liftFreq n₁ n₂ k q.1 q.2).1 - (liftFreq n₁ n₂ k p.1 p.2).1) * (x.1 : ℝ) +
            ((liftFreq n₁ n₂ k q.1 q.2).2 - (liftFreq n₁ n₂ k p.1 p.2).2) * (x.2 : ℝ))) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_liftSet hn₁ hn₂ A, ← hcard]
    simp [Finset.card_product, sq]
  · intro p _ q _ hpq
    exact liftFreq_mod_ne hn₁ hn₂ hk hpq
  · intro p hp q hq hpq
    rw [Finset.mem_product] at hp hq
    exact liftFreq_orth hn₁ hn₂ hk h_orth hp.1 hq.1 hpq

/- ### Part (ii)-converse: Quantitative Non-Tiling Transfer -/

noncomputable def rect (x₀ x₁ y₀ y₁ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₀ x₁ ×ˢ Finset.Ico y₀ y₁

lemma mem_rect {x₀ x₁ y₀ y₁ : ℤ} {z : ℤ × ℤ} :
    z ∈ rect x₀ x₁ y₀ y₁ ↔ (x₀ ≤ z.1 ∧ z.1 < x₁) ∧ (y₀ ≤ z.2 ∧ z.2 < y₁) := by
  simp [rect, Finset.mem_product, Finset.mem_Ico]

lemma card_rect (x₀ x₁ y₀ y₁ : ℤ) :
    (rect x₀ x₁ y₀ y₁).card = (x₁ - x₀).toNat * (y₁ - y₀).toNat := by
  simp [rect, Finset.card_product, Int.card_Ico]

def modL (n₁ n₂ : ℕ) (z : ℤ × ℤ) : ZMod n₁ × ZMod n₂ :=
  ((z.1 : ZMod n₁), (z.2 : ZMod n₂))

lemma modL_add (n₁ n₂ : ℕ) (z w : ℤ × ℤ) :
    modL n₁ n₂ (z + w) = modL n₁ n₂ z + modL n₁ n₂ w := by
  simp [modL]

lemma modL_sub (n₁ n₂ : ℕ) (z w : ℤ × ℤ) :
    modL n₁ n₂ (z - w) = modL n₁ n₂ z - modL n₁ n₂ w := by
  simp [modL]

lemma mem_liftSet_iff {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (A : Finset (ZMod n₁ × ZMod n₂)) (z : ℤ × ℤ) :
    z ∈ liftSet n₁ n₂ k A ↔
    z ∈ rect 0 ((k * n₁ : ℕ) : ℤ) 0 ((k * n₂ : ℕ) : ℤ) ∧ modL n₁ n₂ z ∈ A := by
  have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
  have : NeZero n₂ := ⟨Nat.ne_of_gt hn₂⟩
  constructor
  · intro hz
    unfold liftSet at hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨a, ⟨j₁, j₂⟩⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    constructor
    · rw [mem_rect]
      simp only [liftPoint]
      have ha1 : a.1.val < n₁ := ZMod.val_lt a.1
      have ha2 : a.2.val < n₂ := ZMod.val_lt a.2
      have hj1 : j₁.val + 1 ≤ k := j₁.isLt
      have hj2 : j₂.val + 1 ≤ k := j₂.isLt
      constructor
      · constructor
        · positivity
        · have : a.1.val + n₁ * j₁.val < k * n₁ := by nlinarith
          exact_mod_cast this
      · constructor
        · positivity
        · have : a.2.val + n₂ * j₂.val < k * n₂ := by nlinarith
          exact_mod_cast this
    · have hmod : modL n₁ n₂ (liftPoint n₁ n₂ a (j₁, j₂)) = a := by
        ext <;> simp [modL, liftPoint]
      rw [hmod]
      exact hp.1
  · rintro ⟨hzrect, hmod⟩
    rw [mem_rect] at hzrect
    rcases hzrect with ⟨⟨hz1_ge, hz1_lt⟩, ⟨hz2_ge, hz2_lt⟩⟩
    have hz1_nat : z.1.toNat < k * n₁ := by omega
    have hz2_nat : z.2.toNat < k * n₂ := by omega
    have hj1_lt : z.1.toNat / n₁ < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj2_lt : z.2.toNat / n₂ < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    unfold liftSet
    rw [Finset.mem_image]
    refine ⟨(modL n₁ n₂ z, (⟨z.1.toNat / n₁, hj1_lt⟩, ⟨z.2.toNat / n₂, hj2_lt⟩)), ?_, ?_⟩
    · simp [Finset.mem_product, hmod]
    · ext
      · simp only [liftPoint, modL]
        have hz1_eq : (z.1 : ZMod n₁) = (z.1.toNat : ZMod n₁) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz1_ge]
        rw [hz1_eq, ZMod.val_natCast]
        have hdm : z.1.toNat % n₁ + n₁ * (z.1.toNat / n₁) = z.1.toNat := Nat.mod_add_div _ _
        have : ((z.1.toNat % n₁ : ℕ) : ℤ) + (n₁ : ℤ) * ((z.1.toNat / n₁ : ℕ) : ℤ) =
            (z.1.toNat : ℤ) := by exact_mod_cast hdm
        rw [this, Int.toNat_of_nonneg hz1_ge]
      · simp only [liftPoint, modL]
        have hz2_eq : (z.2 : ZMod n₂) = (z.2.toNat : ZMod n₂) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz2_ge]
        rw [hz2_eq, ZMod.val_natCast]
        have hdm : z.2.toNat % n₂ + n₂ * (z.2.toNat / n₂) = z.2.toNat := Nat.mod_add_div _ _
        have : ((z.2.toNat % n₂ : ℕ) : ℤ) + (n₂ : ℤ) * ((z.2.toNat / n₂ : ℕ) : ℤ) =
            (z.2.toNat : ℤ) := by exact_mod_cast hdm
        rw [this, Int.toNat_of_nonneg hz2_ge]

lemma exists_rep_in_Ico {n : ℕ} (hn : 0 < n) (x₀ : ℤ) (g : ZMod n) :
    ∃ z : ℤ, x₀ ≤ z ∧ z < x₀ + n ∧ (z : ZMod n) = g := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let r : ZMod n := g - (x₀ : ZMod n)
  refine ⟨x₀ + (r.val : ℤ), by omega, ?_, ?_⟩
  · have : r.val < n := ZMod.val_lt r
    omega
  · push_cast
    rw [ZMod.natCast_zmod_val]
    simp [r]

lemma exists_large_N {n₁ n₂ k c : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 3 ≤ k)
    (hα : 8 * n₁ * n₂ < c * k) :
    ∃ N : ℕ, k * n₁ < N ∧ k * n₂ < N ∧
      (8 * n₁ * n₂) * (N + 2 * k * n₁) * (N + 2 * k * n₂) <
      (c * k) * (N - n₁) * (N - n₂) := by
  let M : ℕ := 8 * n₁ * n₂
  let L : ℕ := (M + 1) * (2 * k + 1) * (n₁ + n₂)
  let N : ℕ := 2 * L + 1
  have hkn₁ : k * n₁ < N := by
    have hL : k * n₁ ≤ L := by
      have h1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : k ≤ 2 * k + 1 := by omega
      have h3 : n₁ ≤ n₁ + n₂ := Nat.le_add_right _ _
      calc
        k * n₁ = 1 * k * n₁ := by ring
        _ ≤ (M + 1) * (2 * k + 1) * (n₁ + n₂) := by gcongr
    omega
  have hkn₂ : k * n₂ < N := by
    have hL : k * n₂ ≤ L := by
      have h1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : k ≤ 2 * k + 1 := by omega
      have h3 : n₂ ≤ n₁ + n₂ := Nat.le_add_left _ _
      calc
        k * n₂ = 1 * k * n₂ := by ring
        _ ≤ (M + 1) * (2 * k + 1) * (n₁ + n₂) := by gcongr
    omega
  have hn₁_le : n₁ ≤ N := by nlinarith
  have hn₂_le : n₂ ≤ N := by nlinarith
  refine ⟨N, hkn₁, hkn₂, ?_⟩
  have hck : M + 1 ≤ c * k := hα
  suffices hstep : M * (N + 2 * k * n₁) * (N + 2 * k * n₂) <
      (M + 1) * (N - n₁) * (N - n₂) by
    have hmono : (M + 1) * (N - n₁) * (N - n₂) ≤ (c * k) * (N - n₁) * (N - n₂) := by gcongr
    exact lt_of_lt_of_le hstep hmono
  zify [hn₁_le, hn₂_le]
  have hlin : ((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ)) ≤ (L : ℤ) := by
    have : (M : ℤ) * (2 * (k : ℤ) + 1) + 1 ≤ ((M : ℤ) + 1) * (2 * (k : ℤ) + 1) := by nlinarith
    have hnn : (0 : ℤ) ≤ (n₁ : ℤ) + (n₂ : ℤ) := by positivity
    calc
      ((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ))
          ≤ ((M : ℤ) + 1) * (2 * (k : ℤ) + 1) * ((n₁ : ℤ) + (n₂ : ℤ)) :=
        mul_le_mul_of_nonneg_right this hnn
      _ = (L : ℤ) := by push_cast [L]; ring
  have hconst : 4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ) ≤ (L : ℤ) ^ 2 := by
    have h1 : (M : ℤ) ≤ ((M : ℤ) + 1) ^ 2 := by nlinarith
    have h2 : 4 * (k : ℤ) ^ 2 ≤ (2 * (k : ℤ) + 1) ^ 2 := by nlinarith
    have h3 : (n₁ : ℤ) * (n₂ : ℤ) ≤ ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 := by nlinarith
    have h12 : (M : ℤ) * (4 * (k : ℤ) ^ 2) ≤ ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h123 : (M : ℤ) * (4 * (k : ℤ) ^ 2) * ((n₁ : ℤ) * (n₂ : ℤ)) ≤
        ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 * ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 :=
      mul_le_mul h12 h3 (by positivity) (by positivity)
    calc
      4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ)
          = (M : ℤ) * (4 * (k : ℤ) ^ 2) * ((n₁ : ℤ) * (n₂ : ℤ)) := by ring
      _ ≤ ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 * ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 := h123
      _ = (L : ℤ) ^ 2 := by push_cast [L]; ring
  have hN : (N : ℤ) = 2 * (L : ℤ) + 1 := by push_cast [N]; ring
  have hN_nn : (0 : ℤ) ≤ (N : ℤ) := by positivity
  have hprod_nn : (0 : ℤ) ≤ ((M : ℤ) + 1) * (n₁ : ℤ) * (n₂ : ℤ) := by positivity
  have hdiff : ((M : ℤ) + 1) * ((N : ℤ) - (n₁ : ℤ)) * ((N : ℤ) - (n₂ : ℤ)) -
      (M : ℤ) * ((N : ℤ) + 2 * (k : ℤ) * (n₁ : ℤ)) * ((N : ℤ) + 2 * (k : ℤ) * (n₂ : ℤ)) =
      (N : ℤ) ^ 2 - (((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ))) * (N : ℤ) +
      ((M : ℤ) + 1) * (n₁ : ℤ) * (n₂ : ℤ) -
      4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ) := by ring
  nlinarith

/-- Quantitative non-tiling transference (Proposition 2.1(ii)-converse):
if `A ⊆ ZMod n₁ × ZMod n₂` does not tile `ZMod n₁ × ZMod n₂`, `k ≥ 3`, and
`8 * n₁ * n₂ < A.card * k`, then `A[k]` does not tile `ℤ × ℤ`. -/
lemma not_discreteTiles_liftSet {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 3 ≤ k)
    {A : Finset (ZMod n₁ × ZMod n₂)} (hA_nonempty : A.Nonempty)
    (hα : 8 * n₁ * n₂ < A.card * k)
    (hnot : ¬ ∃ B : Finset (ZMod n₁ × ZMod n₂),
      ∀ g : ZMod n₁ × ZMod n₂, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g) :
    ¬ DiscreteTiles (liftSet n₁ n₂ k A) := by
  classical
  rintro ⟨S, hS⟩
  let F : Finset (ℤ × ℤ) := liftSet n₁ n₂ k A
  let R_k : Finset (ℤ × ℤ) := rect 0 ((k * n₁ : ℕ) : ℤ) 0 ((k * n₂ : ℕ) : ℤ)
  have hF_sub_Rk : ∀ f ∈ F, f ∈ R_k := fun f hf => (mem_liftSet_iff hn₁ hn₂ A f).mp hf |>.1
  have hF_card : F.card = A.card * k ^ 2 := card_liftSet hn₁ hn₂ A
  -- Step 1: choose large N
  obtain ⟨N, hkn₁, hkn₂, hN_ineq⟩ := exists_large_N hn₁ hn₂ hk hα
  have hn₁_le : n₁ ≤ N := by nlinarith
  have hn₂_le : n₂ ≤ N := by nlinarith
  -- Step 2: define C_N and SigmaN
  let C_N : Finset (ℤ × ℤ) := rect 0 (N : ℤ) 0 (N : ℤ)
  let B_box : Finset (ℤ × ℤ) :=
    rect (-((k * n₁ : ℕ) : ℤ)) (N : ℤ) (-((k * n₂ : ℕ) : ℤ)) (N : ℤ)
  let SigmaN : Finset (ℤ × ℤ) :=
    B_box.filter (fun σ => σ ∈ S ∧ (F.image (σ + ·) ∩ C_N).Nonempty)
  have hmem_SigmaN : ∀ σ : ℤ × ℤ, σ ∈ SigmaN ↔ σ ∈ S ∧ (F.image (σ + ·) ∩ C_N).Nonempty := by
    intro σ
    simp only [SigmaN, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨_, ⟨z, hz⟩⟩
    rw [Finset.mem_inter, Finset.mem_image] at hz
    rcases hz with ⟨⟨f, hf, rfl⟩, hzC⟩
    have hfR := hF_sub_Rk f hf
    rw [mem_rect] at hfR hzC ⊢
    simp only [Prod.fst_add, Prod.snd_add] at hzC
    omega
  -- Step 3: counting bound on SigmaN
  let E_N : Finset (ℤ × ℤ) :=
    rect (-((k * n₁ : ℕ) : ℤ)) ((N + k * n₁ : ℕ) : ℤ)
         (-((k * n₂ : ℕ) : ℤ)) ((N + k * n₂ : ℕ) : ℤ)
  have hSigmaN_sub_EN : SigmaN.biUnion (fun σ => F.image (σ + ·)) ⊆ E_N := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨σ, hσ, hz⟩
    rw [Finset.mem_image] at hz
    rcases hz with ⟨f, hf, rfl⟩
    have hσB : σ ∈ B_box := (Finset.mem_filter.mp hσ).1
    have hfR := hF_sub_Rk f hf
    rw [mem_rect] at hσB hfR ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    omega
  have hSigmaN_disj : (SigmaN : Set (ℤ × ℤ)).PairwiseDisjoint (fun σ => F.image (σ + ·)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    show Disjoint (F.image (σ₁ + ·)) (F.image (σ₂ + ·))
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨f₁, hf₁, rfl⟩
    rcases hz₂ with ⟨f₂, hf₂, hEq⟩
    have hσ₁S : σ₁ ∈ S := ((hmem_SigmaN σ₁).mp hσ₁).1
    have hσ₂S : σ₂ ∈ S := ((hmem_SigmaN σ₂).mp hσ₂).1
    have huniq := (hS (σ₁ + f₁)).unique
      (y₁ := (⟨f₁, hf₁⟩, ⟨σ₁, hσ₁S⟩))
      (y₂ := (⟨f₂, hf₂⟩, ⟨σ₂, hσ₂S⟩))
      (by ext <;> simp [add_comm])
      (by
        have hEq' : (f₂.1 + σ₂.1, f₂.2 + σ₂.2) = (σ₁.1 + f₁.1, σ₁.2 + f₁.2) := by
          have := congrArg Prod.fst hEq
          have := congrArg Prod.snd hEq
          simp only [Prod.fst_add, Prod.snd_add] at *
          ext <;> omega
        exact hEq')
    have : σ₁ = σ₂ := congrArg (fun p => p.2.1) huniq
    exact hne this
  have hSigmaN_card_bound :
      SigmaN.card * (A.card * k ^ 2) ≤ (N + 2 * k * n₁) * (N + 2 * k * n₂) := by
    have h1 : (SigmaN.biUnion (fun σ => F.image (σ + ·))).card ≤ E_N.card :=
      Finset.card_le_card hSigmaN_sub_EN
    rw [Finset.card_biUnion hSigmaN_disj] at h1
    have h2 : ∑ σ ∈ SigmaN, (F.image (σ + ·)).card = SigmaN.card * F.card := by
      have : ∀ σ ∈ SigmaN, (F.image (σ + ·)).card = F.card := fun σ _ =>
        Finset.card_image_of_injective F (add_right_injective σ)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [h2, hF_card] at h1
    have hE_card : E_N.card = (N + 2 * k * n₁) * (N + 2 * k * n₂) := by
      rw [card_rect]
      have hx : (((N + k * n₁ : ℕ) : ℤ) - -((k * n₁ : ℕ) : ℤ)).toNat = N + 2 * k * n₁ := by
        have h : ((N + k * n₁ : ℕ) : ℤ) - -((k * n₁ : ℕ) : ℤ) = ((N + 2 * k * n₁ : ℕ) : ℤ) := by
          push_cast; ring
        rw [h, Int.toNat_natCast]
      have hy : (((N + k * n₂ : ℕ) : ℤ) - -((k * n₂ : ℕ) : ℤ)).toNat = N + 2 * k * n₂ := by
        have h : ((N + k * n₂ : ℕ) : ℤ) - -((k * n₂ : ℕ) : ℤ) = ((N + 2 * k * n₂ : ℕ) : ℤ) := by
          push_cast; ring
        rw [h, Int.toNat_natCast]
      rw [hx, hy]
    rwa [hE_card] at h1
  -- Step 4: boundary ring R_ring and uncovered corner x ∈ D_N \ bad
  let outer : Finset (ℤ × ℤ) :=
    rect (-(n₁ : ℤ)) (((k + 1) * n₁ : ℕ) : ℤ) (-(n₂ : ℤ)) (((k + 1) * n₂ : ℕ) : ℤ)
  let inner : Finset (ℤ × ℤ) :=
    rect (n₁ : ℤ) (((k - 1) * n₁ : ℕ) : ℤ) (n₂ : ℤ) (((k - 1) * n₂ : ℕ) : ℤ)
  let R_ring : Finset (ℤ × ℤ) := outer \ inner
  have hinner_sub : inner ⊆ outer := by
    intro z hz
    rw [mem_rect] at hz ⊢
    have h1 : (k - 1) * n₁ ≤ (k + 1) * n₁ := Nat.mul_le_mul_right n₁ (by omega)
    have h2 : (k - 1) * n₂ ≤ (k + 1) * n₂ := Nat.mul_le_mul_right n₂ (by omega)
    omega
  have hR_ring_card : R_ring.card = 8 * k * n₁ * n₂ := by
    rw [Finset.card_sdiff_of_subset hinner_sub, card_rect, card_rect]
    have hx_out : ((((k + 1) * n₁ : ℕ) : ℤ) - -(n₁ : ℤ)).toNat = (k + 2) * n₁ := by
      have h : (((k + 1) * n₁ : ℕ) : ℤ) - -(n₁ : ℤ) = (((k + 2) * n₁ : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    have hy_out : ((((k + 1) * n₂ : ℕ) : ℤ) - -(n₂ : ℤ)).toNat = (k + 2) * n₂ := by
      have h : (((k + 1) * n₂ : ℕ) : ℤ) - -(n₂ : ℤ) = (((k + 2) * n₂ : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    have hx_in : ((((k - 1) * n₁ : ℕ) : ℤ) - (n₁ : ℤ)).toNat = (k - 2) * n₁ := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : (k - 1) * n₁ = (k - 2) * n₁ + n₁ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      omega
    have hy_in : ((((k - 1) * n₂ : ℕ) : ℤ) - (n₂ : ℤ)).toNat = (k - 2) * n₂ := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : (k - 1) * n₂ = (k - 2) * n₂ + n₂ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      omega
    rw [hx_out, hy_out, hx_in, hy_in]
    have hsub : (k + 2) * n₁ * ((k + 2) * n₂) - (k - 2) * n₁ * ((k - 2) * n₂) =
        8 * k * n₁ * n₂ := by
      zify [show (k - 2) * n₁ * ((k - 2) * n₂) ≤ (k + 2) * n₁ * ((k + 2) * n₂) by
        gcongr <;> omega, show 2 ≤ k by omega]
      ring
    exact hsub
  let D_N : Finset (ℤ × ℤ) := rect 0 ((N - n₁ : ℕ) : ℤ) 0 ((N - n₂ : ℕ) : ℤ)
  have hD_card : D_N.card = (N - n₁) * (N - n₂) := by
    rw [card_rect]
    simp
  let bad : Finset (ℤ × ℤ) := SigmaN.biUnion (fun σ => R_ring.image (σ + ·))
  have hbad_lt_D : bad.card < D_N.card := by
    have hbad_le : bad.card ≤ SigmaN.card * R_ring.card := by
      calc
        bad.card ≤ ∑ σ ∈ SigmaN, (R_ring.image (σ + ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ SigmaN, R_ring.card :=
          Finset.sum_le_sum fun σ _ => Finset.card_image_le
        _ = SigmaN.card * R_ring.card := by simp
    rw [hR_ring_card] at hbad_le
    have hAk_pos : 0 < A.card * k := Nat.mul_pos hA_nonempty.card_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a := A.card * k)
    calc
      bad.card * (A.card * k)
          ≤ (SigmaN.card * (8 * k * n₁ * n₂)) * (A.card * k) := Nat.mul_le_mul_right _ hbad_le
      _ = (SigmaN.card * (A.card * k ^ 2)) * (8 * n₁ * n₂) := by ring
      _ ≤ ((N + 2 * k * n₁) * (N + 2 * k * n₂)) * (8 * n₁ * n₂) :=
          Nat.mul_le_mul_right _ hSigmaN_card_bound
      _ = (8 * n₁ * n₂) * (N + 2 * k * n₁) * (N + 2 * k * n₂) := by ring
      _ < (A.card * k) * (N - n₁) * (N - n₂) := hN_ineq
      _ = D_N.card * (A.card * k) := by rw [hD_card]; ring
  have huncovered : (D_N \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : D_N ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt.mpr (Finset.card_le_card hsub) hbad_lt_D
  obtain ⟨x, hx⟩ := huncovered
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxD, hxbad⟩
  -- Step 5: P_x, I_x, B_x and direct factorization
  let P_x : Finset (ℤ × ℤ) := rect x.1 (x.1 + (n₁ : ℤ)) x.2 (x.2 + (n₂ : ℤ))
  have hPx_sub_CN : P_x ⊆ C_N := by
    intro z hz
    rw [mem_rect] at hz hxD ⊢
    omega
  let I_x : Finset (ℤ × ℤ) := SigmaN.filter (fun σ => (F.image (σ + ·) ∩ P_x).Nonempty)
  have hmem_Ix : ∀ σ : ℤ × ℤ, σ ∈ I_x ↔ σ ∈ S ∧ (F.image (σ + ·) ∩ P_x).Nonempty := by
    intro σ
    simp only [I_x, Finset.mem_filter, hmem_SigmaN]
    constructor
    · rintro ⟨⟨hσS, _⟩, hne⟩; exact ⟨hσS, hne⟩
    · rintro ⟨hσS, ⟨w, hw⟩⟩
      rw [Finset.mem_inter] at hw
      exact ⟨⟨hσS, ⟨w, Finset.mem_inter.mpr ⟨hw.1, hPx_sub_CN hw.2⟩⟩⟩,
             ⟨w, Finset.mem_inter.mpr hw⟩⟩
  have hPx_sub_shift_Rk : ∀ σ ∈ I_x, ∀ z ∈ P_x, z - σ ∈ R_k := by
    intro σ hσ z hzP
    have hσSigma : σ ∈ SigmaN := (Finset.mem_filter.mp hσ).1
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_inter, Finset.mem_image] at hw
    rcases hw with ⟨⟨f, hf, hwf⟩, hwP⟩
    have hfR := hF_sub_Rk f hf
    have hx_outer : x - σ ∈ outer := by
      rw [mem_rect] at hfR hwP ⊢
      have hw1 : σ.1 + f.1 = w.1 := congrArg Prod.fst hwf
      have hw2 : σ.2 + f.2 = w.2 := congrArg Prod.snd hwf
      have hk1 : ((k * n₁ : ℕ) : ℤ) ≤ (((k + 1) * n₁ : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right n₁ (Nat.le_succ k))
      have hk2 : ((k * n₂ : ℕ) : ℤ) ≤ (((k + 1) * n₂ : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right n₂ (Nat.le_succ k))
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    have hx_not_ring : x - σ ∉ R_ring := by
      intro hmem
      apply hxbad
      rw [Finset.mem_biUnion]
      refine ⟨σ, hσSigma, Finset.mem_image.mpr ⟨x - σ, hmem, ?_⟩⟩
      ext <;> simp
    have hx_inner : x - σ ∈ inner := by
      by_contra hnot_in
      exact hx_not_ring (Finset.mem_sdiff.mpr ⟨hx_outer, hnot_in⟩)
    rw [mem_rect] at hx_inner hzP ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at hx_inner ⊢
    have hkn1_eq : (((k - 1) * n₁ : ℕ) : ℤ) + (n₁ : ℤ) = ((k * n₁ : ℕ) : ℤ) := by
      have : (k - 1) * n₁ + n₁ = k * n₁ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      exact_mod_cast this
    have hkn2_eq : (((k - 1) * n₂ : ℕ) : ℤ) + (n₂ : ℤ) = ((k * n₂ : ℕ) : ℤ) := by
      have : (k - 1) * n₂ + n₂ = k * n₂ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      exact_mod_cast this
    omega
  let B_x : Finset (ZMod n₁ × ZMod n₂) := I_x.image (modL n₁ n₂)
  apply hnot
  refine ⟨B_x, fun g => ?_⟩
  obtain ⟨z₁, hz₁_ge, hz₁_lt, hz₁_mod⟩ := exists_rep_in_Ico hn₁ x.1 g.1
  obtain ⟨z₂, hz₂_ge, hz₂_lt, hz₂_mod⟩ := exists_rep_in_Ico hn₂ x.2 g.2
  let z : ℤ × ℤ := (z₁, z₂)
  have hzP : z ∈ P_x := by
    rw [mem_rect]
    exact ⟨⟨hz₁_ge, hz₁_lt⟩, ⟨hz₂_ge, hz₂_lt⟩⟩
  have hz_mod : modL n₁ n₂ z = g := Prod.ext hz₁_mod hz₂_mod
  obtain ⟨⟨⟨f₀, hf₀⟩, ⟨σ₀, hσ₀⟩⟩, hsum₀, _⟩ := hS z
  have hσ₀_Ix : σ₀ ∈ I_x := by
    rw [hmem_Ix]
    refine ⟨hσ₀, ⟨z, Finset.mem_inter.mpr ⟨?_, hzP⟩⟩⟩
    refine Finset.mem_image.mpr ⟨f₀, hf₀, ?_⟩
    ext
    · have := congrArg Prod.fst hsum₀; simp only [Prod.fst_add] at *; omega
    · have := congrArg Prod.snd hsum₀; simp only [Prod.snd_add] at *; omega
  have ha₀ : modL n₁ n₂ f₀ ∈ A := ((mem_liftSet_iff hn₁ hn₂ A f₀).mp hf₀).2
  have hb₀ : modL n₁ n₂ σ₀ ∈ B_x := Finset.mem_image.mpr ⟨σ₀, hσ₀_Ix, rfl⟩
  have hab₀ : modL n₁ n₂ f₀ + modL n₁ n₂ σ₀ = g := by
    rw [← modL_add, ← hz_mod, show f₀ + σ₀ = z from hsum₀]
  refine ⟨(⟨modL n₁ n₂ f₀, ha₀⟩, ⟨modL n₁ n₂ σ₀, hb₀⟩), hab₀, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
  rcases Finset.mem_image.mp hb with ⟨σ, hσ_Ix, rfl⟩
  have hσS : σ ∈ S := ((hmem_Ix σ).mp hσ_Ix).1
  have hf_Rk : z - σ ∈ R_k := hPx_sub_shift_Rk σ hσ_Ix z hzP
  have hf_mod : modL n₁ n₂ (z - σ) = a := by
    rw [modL_sub, hz_mod]
    have : a + modL n₁ n₂ σ = g := hab
    exact eq_sub_of_add_eq this |>.symm
  have hf_F : z - σ ∈ F := (mem_liftSet_iff hn₁ hn₂ A (z - σ)).mpr ⟨hf_Rk, hf_mod.symm ▸ ha⟩
  have hsum_z : ((z - σ).1 + σ.1, (z - σ).2 + σ.2) = z := by
    ext <;> simp
  have huniq := (hS z).unique
    (y₁ := (⟨z - σ, hf_F⟩, ⟨σ, hσS⟩))
    (y₂ := (⟨f₀, hf₀⟩, ⟨σ₀, hσ₀⟩))
    hsum_z hsum₀
  have hf_eq : z - σ = f₀ := congrArg (fun p => p.1.1) huniq
  have hσ_eq : σ = σ₀ := congrArg (fun p => p.2.1) huniq
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [← hf_mod, hf_eq]
  · simp [hσ_eq]

end FugledeDim2.Transfer

end Fuglede
