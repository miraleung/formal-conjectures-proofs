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
public import Erdos390.Lower

/-!
# Erdős Problem 390: Bridge to `Erdos390.f`

This file connects `Erdos390PNT` and `Erdos390Lower` to the `sInf`-based definition of `Erdos390.f`
(without importing `390.lean`) and provides one-line bridge theorems for the lower bound,
the upper bound from finset representations, the asymptotic equivalence `~`, and the
`Θ(n / log n)` variant.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Real

namespace Erdos390Bridge

private lemma C0_pos : 0 < Erdos390Lower.C0 := by
  rw [Erdos390Lower.C0]
  norm_num

/-- Convert a `Finset ℕ` representation of `n!` inside `Ioc n M` into a strictly monotone
sequence witness with maximum element `m ≤ M`. -/
theorem finset_to_strictMono {n M : ℕ} {S : Finset ℕ}
    (hn : 2 ≤ n) (hS : S ⊆ Finset.Ioc n M) (hprod : ∏ x ∈ S, x = n !) :
    ∃ m ≤ M, ∃ k, ∃ g : ℕ → ℕ,
      StrictMono g ∧ n < g 0 ∧ g (k - 1) = m ∧ (∏ i < k, g i) = n ! := by
  have hk_pos : 0 < S.card := by
    by_contra h0
    have hcard : S.card = 0 := by omega
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    have hfac : 2 ≤ n ! := by
      calc
        2 = 2! := by decide
        _ ≤ n ! := Nat.factorial_le hn
    simp at hprod
    omega
  set k : ℕ := S.card
  let e : Fin k ↪o ℕ := S.orderEmbOfFin rfl
  let m : ℕ := e ⟨k - 1, by omega⟩
  let g : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else m + (i - (k - 1))
  have hm_mem : m ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨k - 1, by omega⟩
  have hm_le : m ≤ M := (Finset.mem_Ioc.mp (hS hm_mem)).2
  have hg_mono : StrictMono g := by
    intro i j hij
    by_cases hj : j < k
    · have hi : i < k := lt_trans hij hj
      simp only [g, dite_eq_left hi, dite_eq_left hj]
      exact e.strictMono (by exact hij)
    · by_cases hi : i < k
      · simp only [g, dite_eq_left hi, dite_eq_right hj]
        have hle : e ⟨i, hi⟩ ≤ m := e.monotone (show (⟨i, hi⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by
          change i ≤ k - 1; omega)
        have hgt : 0 < j - (k - 1) := by omega
        omega
      · simp only [g, dite_eq_right hi, dite_eq_right hj]
        omega
  have hg0 : n < g 0 := by
    have h0k : 0 < k := hk_pos
    simp only [g, dite_eq_left h0k]
    have hmem : e ⟨0, h0k⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, h0k⟩
    exact (Finset.mem_Ioc.mp (hS hmem)).1
  have hgk : g (k - 1) = m := by
    have hkk : k - 1 < k := by omega
    simp only [g, dite_eq_left hkk, m]
  have himg_eq : (Finset.Iio k).image g = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_Iio] at hi
      simp only [g, dite_eq_left hi]
      exact Finset.orderEmbOfFin_mem S rfl ⟨i, hi⟩
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Nat.card_Iio]
  have hg_prod : (∏ i < k, g i) = n ! := by
    calc
      (∏ i ∈ Finset.Iio k, g i) = ∏ x ∈ (Finset.Iio k).image g, x :=
        (Finset.prod_image (f := id) (fun x _ y _ h => hg_mono.injective h)).symm
      _ = ∏ x ∈ S, x := by rw [himg_eq]
      _ = n ! := hprod
  exact ⟨m, hm_le, k, g, hg_mono, hg0, hgk, hg_prod⟩

/-- Any `Finset ℕ` representation of `n!` inside `Ioc n M` bounds `f_fn n ≤ M`. -/
theorem f_le_of_finset (f_fn : ℕ → ℕ)
    (hf_eq : ∀ n, f_fn n = sInf {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !})
    {n M : ℕ} {S : Finset ℕ}
    (hn : 2 ≤ n) (hS : S ⊆ Finset.Ioc n M) (hprod : ∏ x ∈ S, x = n !) :
    f_fn n ≤ M := by
  obtain ⟨m, hm_le, k, g, hg, h0, hgk, hgp⟩ := finset_to_strictMono hn hS hprod
  rw [hf_eq n]
  exact le_trans (Nat.sInf_le ⟨k, g, hg, h0, hgk, hgp⟩) hm_le

/-- Unconditional asymptotic lower bound for `f_fn n - 2 * n`. -/
theorem lower_bound_f (f_fn : ℕ → ℕ)
    (hf_eq : ∀ n, f_fn n = sInf {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !}) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (Erdos390Lower.C0 - ε) * (n : ℝ) / Real.log (n : ℝ) ≤ (f_fn n : ℝ) - 2 * (n : ℝ) := by
  refine Erdos390Lower.lower_bound_of_rep Erdos390PNT.primeCounting_isEquivalent f_fn fun n hn => ?_
  have hmem : f_fn n ∈ {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !} := by
    rw [hf_eq n]
    exact Nat.sInf_mem (Erdos390Lower.f_set_nonempty hn)
  rcases hmem with ⟨k, g, hg, h0, hm, hprod⟩
  exact Erdos390Lower.exists_finset_of_strictMono hn hg h0 hm hprod

/-- Asymptotic upper bound for `f_fn n - 2 * n` from finset representations of `n!`. -/
theorem upper_bound_f_of_rep (f_fn : ℕ → ℕ)
    (hf_eq : ∀ n, f_fn n = sInf {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !})
    (hRep : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset ℕ, S ⊆ Finset.Ioc n
          (2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))) ∧
        ∏ x ∈ S, x = n !) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (f_fn n : ℝ) - 2 * (n : ℝ) ≤ (Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) := by
  intro ε hε
  filter_upwards [hRep ε hε, eventually_ge_atTop 2] with n hS hn
  rcases hS with ⟨S, hsub, hprod⟩
  have hf_le : f_fn n ≤ 2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)) :=
    f_le_of_finset f_fn hf_eq hn hsub hprod
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnonneg : 0 ≤ (Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (mul_nonneg (by linarith [C0_pos]) (Nat.cast_nonneg n)) hlog_pos.le
  have hfloor : (Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)) : ℝ) ≤
      (Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le hnonneg
  have hf_leR : (f_fn n : ℝ) ≤
      2 * (n : ℝ) + (Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)) : ℝ) := by
    exact_mod_cast hf_le
  linarith

/-- Full asymptotic equivalence `f_fn n - 2 * n ~ C0 * n / log n` given upper-bound
finset representations. -/
theorem erdos_390_of_upper (f_fn : ℕ → ℕ)
    (hf_eq : ∀ n, f_fn n = sInf {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !})
    (hRep : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset ℕ, S ⊆ Finset.Ioc n
          (2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))) ∧
        ∏ x ∈ S, x = n !) :
    (fun n => (f_fn n : ℝ) - 2 * (n : ℝ)) ~[Filter.atTop]
      (fun n => Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ)) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c * Erdos390Lower.C0 := mul_pos hc C0_pos
  filter_upwards [lower_bound_f f_fn hf_eq (c * Erdos390Lower.C0) hε,
    upper_bound_f_of_rep f_fn hf_eq hRep (c * Erdos390Lower.C0) hε,
    eventually_ge_atTop 2] with n hlo hhi hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hg_pos : 0 < Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (mul_pos C0_pos hn_pos) hlog_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_pos.le, abs_le]
  simp only [Pi.sub_apply]
  have h1 : (Erdos390Lower.C0 - c * Erdos390Lower.C0) * (n : ℝ) / Real.log (n : ℝ) =
      Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ) -
        c * (Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ)) := by ring
  have h2 : (Erdos390Lower.C0 + c * Erdos390Lower.C0) * (n : ℝ) / Real.log (n : ℝ) =
      Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ) +
        c * (Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ)) := by ring
  constructor <;> linarith

/-- Deduce `f_fn n - 2 * n =Θ(n / log n)` from the asymptotic equivalence `~ C0 * n / log n`. -/
theorem erdos_390_theta_of_equiv (f_fn : ℕ → ℕ)
    (heq : (fun n => (f_fn n : ℝ) - 2 * (n : ℝ)) ~[Filter.atTop]
      (fun n => Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ))) :
    (fun n => (f_fn n : ℝ) - 2 * (n : ℝ)) =Θ[Filter.atTop]
      (fun n => (n : ℝ) / Real.log (n : ℝ)) := by
  have hmul : (fun n : ℕ => Erdos390Lower.C0 * ((n : ℝ) / Real.log (n : ℝ))) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) :=
    Asymptotics.isTheta_const_mul_left (ne_of_gt C0_pos) |>.mpr Asymptotics.isTheta_rfl
  have hcongr : (fun n : ℕ => Erdos390Lower.C0 * (n : ℝ) / Real.log (n : ℝ)) =
      (fun n : ℕ => Erdos390Lower.C0 * ((n : ℝ) / Real.log (n : ℝ))) := by
    ext n
    ring
  rw [hcongr] at heq
  exact heq.isTheta.trans hmul

end Erdos390Bridge
