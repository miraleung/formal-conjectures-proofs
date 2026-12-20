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

/-!
# Erdős Problem 1154: Hausdorff Dimension of Subrings and Subfields of `ℝ`

Formal verification library for `FormalConjectures/ErdosProblems/1154.lean`,
proving the Edgar–Miller theorem (`erdos_1154.variants.analytic_ring`):
every analytic subring `R` of `ℝ` is either all of `ℝ` or has Hausdorff dimension `0`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Pointwise
open MeasureTheory Set Filter

namespace Erdos1154Partial

/- ## Section 1: Upstream Statements, Endpoints, and Steinhaus Exhaustion -/

/-- Exact statement of `Erdos1154.erdos_1154.parts.i`. -/
def Erdos1154PartsI : Prop :=
  ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

/-- Exact statement of `Erdos1154.erdos_1154.parts.ii`. -/
def Erdos1154PartsII : Prop :=
  ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subfield ℝ, dimH (R : Set ℝ) = a

/-- Exact statement of `Erdos1154.erdos_1154.variants.analytic_ring`. -/
def Erdos1154AnalyticRing : Prop :=
  ∀ {R : Subring ℝ}, AnalyticSet (R : Set ℝ) → R = ⊤ ∨ dimH (R : Set ℝ) = 0

/-- Part (ii) implies Part (i), since every subfield of `ℝ` has an underlying subring. -/
theorem parts_ii_imp_parts_i (h : Erdos1154PartsII) : Erdos1154PartsI := by
  intro a ha
  rcases h a ha with ⟨K, hK⟩
  exact ⟨K.toSubring, hK⟩

/-- The rational subfield `⊥ : Subfield ℝ` has Hausdorff dimension `0`. -/
theorem dimH_bot_subfield_eq_zero : dimH ((⊥ : Subfield ℝ) : Set ℝ) = 0 := by
  have hcount : ((⊥ : Subfield ℝ) : Set ℝ).Countable := by
    have hsub : ((⊥ : Subfield ℝ) : Set ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      have hle : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
      rcases hle hx with ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    exact (Set.countable_range _).mono hsub
  exact hcount.dimH_zero

/-- The integer subring `⊥ : Subring ℝ` has Hausdorff dimension `0`. -/
theorem dimH_bot_subring_eq_zero : dimH ((⊥ : Subring ℝ) : Set ℝ) = 0 := by
  have hcount : ((⊥ : Subring ℝ) : Set ℝ).Countable := by
    have : ((⊥ : Subring ℝ) : Set ℝ) = Set.range ((↑) : ℤ → ℝ) := by
      ext x
      simp [Subring.mem_bot, Set.mem_range]
    rw [this]
    exact Set.countable_range _
  exact hcount.dimH_zero

/-- The full subring `⊤ : Subring ℝ` has Hausdorff dimension `1`. -/
theorem dimH_top_subring_eq_one : dimH ((⊤ : Subring ℝ) : Set ℝ) = 1 := by
  simp [Real.dimH_univ]

/-- Any additive subgroup of `ℝ` containing a neighborhood of `0` is all of `ℝ`. -/
theorem addSubgroup_eq_top_of_nhds_zero {G : AddSubgroup ℝ} (hG : (G : Set ℝ) ∈ 𝓝 (0 : ℝ)) :
    G = ⊤ := by
  rw [Metric.mem_nhds_iff] at hG
  rcases hG with ⟨δ, hδ, hball⟩
  ext x
  simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / δ)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : |x / ((n : ℝ) + 1)| < δ := by
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    have h1 : |x| < δ * (n : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hn
    nlinarith
  have hmem : x / ((n : ℝ) + 1) ∈ G := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hlt)
  have hmul : (n + 1) • (x / ((n : ℝ) + 1)) ∈ G := G.nsmul_mem hmem (n + 1)
  have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hnpos
  have heq : (n + 1) • (x / ((n : ℝ) + 1)) = x := by
    rw [nsmul_eq_mul]
    push_cast
    field_simp [hne]
  rwa [heq] at hmul

/-- Steinhaus subgroup exhaustion: if an additive subgroup `G ≤ ℝ` contains a compact set `E`
of positive Lebesgue measure, then `G = ⊤`. -/
theorem addSubgroup_eq_top_of_compact_pos_volume {G : AddSubgroup ℝ} {E : Set ℝ}
    (hEcomp : IsCompact E) (hEsub : E ⊆ (G : Set ℝ)) (hEpos : 0 < volume E) :
    G = ⊤ := by
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume E hEcomp.measurableSet hEpos
      hEcomp.measure_lt_top.ne
  have hsub : E - E ⊆ (G : Set ℝ) := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact G.sub_mem (hEsub hx) (hEsub hy)
  exact addSubgroup_eq_top_of_nhds_zero (Filter.mem_of_superset hnhds hsub)

/- ## Section 2: Algebraic Rigidity (Cayley–Hamilton Integrality & Artin–Schreier Collapse) -/

/-- If `R : Subring ℝ` and `ℝ` is a finitely generated `R`-module, then every nonzero element
of `R` has its real inverse in `R`. -/
theorem inv_mem_of_finite_module_real {R : Subring ℝ} (hfin : Module.Finite R ℝ)
    {r : ℝ} (hr : r ∈ R) (hr0 : r ≠ 0) : r⁻¹ ∈ R := by
  have hint : IsIntegral R (r⁻¹ : ℝ) := Algebra.IsIntegral.isIntegral (r⁻¹ : ℝ)
  rcases hint with ⟨p, hpmonic, hpeval⟩
  have hdeg : p.natDegree ≥ 1 := by
    by_contra hlt
    have h0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic h0
    rw [hp1, Polynomial.eval₂_one] at hpeval
    exact one_ne_zero hpeval
  set d := p.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), ((p.coeff i : R) : ℝ) * (r⁻¹) ^ i = 0 := by
    have h1 := hpeval
    rw [Polynomial.eval₂_eq_sum_range] at h1
    exact h1
  have hsplit : ∑ i ∈ Finset.range d, ((p.coeff i : R) : ℝ) * (r⁻¹) ^ i +
      ((p.coeff d : R) : ℝ) * (r⁻¹) ^ d = 0 := by
    simpa [Finset.sum_range_succ] using hsum
  have hlead : ((p.coeff d : R) : ℝ) = 1 := by
    have : p.coeff d = 1 := hpmonic.coeff_natDegree
    simp [this]
  rw [hlead, one_mul] at hsplit
  have hmul : (∑ i ∈ Finset.range d, ((p.coeff i : R) : ℝ) * (r⁻¹) ^ i) * r ^ (d - 1) +
      (r⁻¹) ^ d * r ^ (d - 1) = 0 := by
    have := congrArg (· * r ^ (d - 1)) hsplit
    simpa [add_mul] using this
  have hinv_eq : (r⁻¹) ^ d * r ^ (d - 1) = r⁻¹ := by
    have hd : d = (d - 1) + 1 := by omega
    calc (r⁻¹) ^ d * r ^ (d - 1)
        = (r⁻¹) ^ ((d - 1) + 1) * r ^ (d - 1) := by rw [← hd]
      _ = r⁻¹ * ((r⁻¹) ^ (d - 1) * r ^ (d - 1)) := by rw [pow_succ]; ring
      _ = r⁻¹ * (r⁻¹ * r) ^ (d - 1) := by rw [mul_pow]
      _ = r⁻¹ := by rw [inv_mul_cancel₀ hr0, one_pow, mul_one]
  rw [hinv_eq] at hmul
  have hrepr : r⁻¹ = - ∑ i ∈ Finset.range d, ((p.coeff i : R) : ℝ) * r ^ (d - 1 - i) := by
    have hterm : (∑ i ∈ Finset.range d, ((p.coeff i : R) : ℝ) * (r⁻¹) ^ i) * r ^ (d - 1) =
        ∑ i ∈ Finset.range d, ((p.coeff i : R) : ℝ) * r ^ (d - 1 - i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [mul_assoc]
      congr 1
      have hsplitpow : r ^ (d - 1) = r ^ i * r ^ (d - 1 - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hsplitpow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0, one_pow, one_mul]
    rw [hterm] at hmul
    linarith
  rw [hrepr]
  refine R.neg_mem (R.sum_mem fun i _ => R.mul_mem (p.coeff i).2 (R.pow_mem hr _))

/-- Artin–Schreier collapse over `ℂ`: any subfield `F ⊆ ℂ` containing `I` with
`FiniteDimensional F ℂ` must be all of `ℂ`. -/
theorem subfield_eq_top_of_finiteDimensional_complex (F : Subfield ℂ)
    (hI : Complex.I ∈ F) [FiniteDimensional F ℂ] : F = ⊤ := by
  by_contra hne
  have : Algebra.IsAlgebraic F ℂ := Algebra.IsAlgebraic.of_finite F ℂ
  have : Normal F ℂ := { splits' := fun x => IsAlgClosed.splits _ }
  have : IsGalois F ℂ := ⟨⟩
  have hfin_gt : 1 < Module.finrank F ℂ := by
    have hpos : 0 < Module.finrank F ℂ := Module.finrank_pos
    have hne1 : Module.finrank F ℂ ≠ 1 := by
      intro h1
      apply hne
      ext z
      simp only [Subfield.mem_top, iff_true]
      have hspan : (⊥ : IntermediateField F ℂ) = ⊤ := by
        apply IntermediateField.eq_of_le_of_finrank_eq le_top
        rw [IntermediateField.finrank_bot, IntermediateField.finrank_top', h1]
      have hz : z ∈ (⊥ : IntermediateField F ℂ) := by
        rw [hspan]; trivial
      rcases IntermediateField.mem_bot.mp hz with ⟨a, rfl⟩
      exact a.2
    omega
  have hcard_gt : 1 < Fintype.card (ℂ ≃ₐ[F] ℂ) := by
    have hcard := IsGalois.card_aut_eq_finrank F ℂ
    have hnat : Nat.card (ℂ ≃ₐ[F] ℂ) = Fintype.card (ℂ ≃ₐ[F] ℂ) := Nat.card_eq_fintype_card
    omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Fintype.card (ℂ ≃ₐ[F] ℂ) ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd
  let H : Subgroup (ℂ ≃ₐ[F] ℂ) := Subgroup.zpowers σ
  let L : IntermediateField F ℂ := IntermediateField.fixedField H
  have hL_finrank : Module.finrank L ℂ = p := by
    rw [IntermediateField.finrank_fixedField_eq_card H, Nat.card_zpowers, hσ_ord]
  have hI_mem_L : Complex.I ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    change τ (algebraMap F ℂ ⟨Complex.I, hI⟩) = algebraMap F ℂ ⟨Complex.I, hI⟩
    exact τ.commutes ⟨Complex.I, hI⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp_prime.ne_zero
  have hζ_pow : ζ ^ p = 1 := hζ_prim.pow_eq_one
  have hζ_ne_one : ζ ≠ 1 := hζ_prim.ne_one hp_prime.one_lt
  -- Show `ζ ∈ L` since `[L(ζ) : L] ≤ p - 1` and `[L(ζ) : L] ∣ p`.
  have hζ_mem_L : ζ ∈ L := by
    let M : IntermediateField L ℂ := IntermediateField.adjoin L ({ζ} : Set ℂ)
    have hM_dvd : Module.finrank L M ∣ p := by
      have hmul := Module.finrank_mul_finrank L M ℂ
      rw [hL_finrank] at hmul
      exact ⟨Module.finrank M ℂ, hmul.symm⟩
    have hM_lt : Module.finrank L M < p := by
      have hint_ζ : IsIntegral L ζ := Algebra.IsIntegral.isIntegral ζ
      have hfin_adjoin : Module.finrank L M = (minpoly L ζ).natDegree := by
        simpa [M] using IntermediateField.adjoin.finrank hint_ζ
      rw [hfin_adjoin]
      let q : Polynomial L := ∑ i ∈ Finset.range p, Polynomial.X ^ i
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hc := congrArg (fun f => f.coeff 0) hq0
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
          Polynomial.coeff_zero] at hc
        have : ∑ i ∈ Finset.range p, (if 0 = i then (1 : L) else 0) = 1 := by
          rw [Finset.sum_ite_eq]
          simp [hp_prime.pos]
        rw [this] at hc
        exact one_ne_zero hc
      have hq_eval : Polynomial.aeval ζ q = 0 := by
        have hmul_eval : (ζ - 1) * Polynomial.aeval ζ q = 0 := by
          have hgeom : (ζ - 1) * ∑ i ∈ Finset.range p, ζ ^ i = ζ ^ p - 1 := by
            simpa [mul_comm] using geom_sum_mul ζ p
          have hq_eq : Polynomial.aeval ζ q = ∑ i ∈ Finset.range p, ζ ^ i := by
            simp [q, map_sum, map_pow]
          rw [hq_eq, hgeom, hζ_pow, sub_self]
        exact (mul_eq_zero.mp hmul_eval).resolve_left (sub_ne_zero.mpr hζ_ne_one)
      have hdvd_min : minpoly L ζ ∣ q := minpoly.dvd L ζ hq_eval
      have hdeg_le : (minpoly L ζ).natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_min hq_ne
      have hq_deg : q.natDegree ≤ p - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i hi => ?_⟩
        change (Polynomial.X ^ i : Polynomial L).natDegree ≤ p - 1
        rw [Polynomial.natDegree_X_pow]
        have := Finset.mem_range.mp hi
        omega
      have hp_pos : 0 < p := hp_prime.pos
      omega
    have hM_eq1 : Module.finrank L M = 1 := by
      rcases (Nat.dvd_prime hp_prime).mp hM_dvd with h1 | hp_eq
      · exact h1
      · omega
    have hM_bot : M = ⊥ := by
      symm
      apply IntermediateField.eq_of_le_of_finrank_eq bot_le
      rw [IntermediateField.finrank_bot, hM_eq1]
    have hmem : ζ ∈ (⊥ : IntermediateField L ℂ) := by
      rw [← hM_bot]
      exact IntermediateField.subset_adjoin L {ζ} (Set.mem_singleton ζ)
    rcases IntermediateField.mem_bot.mp hmem with ⟨a, ha⟩
    exact ha ▸ a.2
  -- Restrict `σ` to an `L`-automorphism `σL : ℂ ≃ₐ[L] ℂ` of order `p`.
  let σL : ℂ ≃ₐ[L] ℂ :=
    { toFun := σ
      invFun := σ.symm
      left_inv := σ.left_inv
      right_inv := σ.right_inv
      map_mul' := σ.map_mul'
      map_add' := σ.map_add'
      commutes' := fun x => by
        exact (IntermediateField.mem_fixedField_iff H (x : ℂ)).mp x.2 σ (Subgroup.mem_zpowers σ) }
  have hσL_pow_apply : ∀ (k : ℕ) (z : ℂ), (σL ^ k) z = (σ ^ k) z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      simp only [pow_succ', AlgEquiv.mul_apply]
      exact congrArg σ (ih z)
  -- Dedekind independence gives a nonzero Lagrange resolvent `α` with `σL α = ζ * α`.
  have h_inj : Function.Injective (fun i : Fin p => (σL ^ (i : ℕ)).toAlgHom) := by
    intro i j hij
    have hpow : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
      ext z
      have hz := congrArg (fun f => f z) hij
      simpa [hσL_pow_apply] using hz
    have hmod : (i : ℕ) % orderOf σ = (j : ℕ) % orderOf σ :=
      pow_eq_pow_iff_modEq.mp hpow
    rw [hσ_ord, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
    exact Fin.ext hmod
  have h_li : LinearIndependent ℂ (fun i : Fin p => (σL ^ (i : ℕ)).toAlgHom.toLinearMap) := by
    have h1 := linearIndependent_algHom_toLinearMap L ℂ ℂ
    exact h1.comp (fun i : Fin p => (σL ^ (i : ℕ)).toAlgHom) h_inj
  have h_lin_ne : (∑ i : Fin p, (ζ⁻¹ ^ (i : ℕ)) • (σL ^ (i : ℕ)).toAlgHom.toLinearMap) ≠ 0 := by
    intro h0
    have hcoeff := Fintype.linearIndependent_iff.mp h_li (fun i : Fin p => ζ⁻¹ ^ (i : ℕ)) h0
      ⟨0, hp_prime.pos⟩
    simp at hcoeff
  have h_exists_x : ∃ x : ℂ, ∑ i : Fin p, ζ⁻¹ ^ (i : ℕ) * (σL ^ (i : ℕ)) x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h_lin_ne
    ext x
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hall x
  rcases h_exists_x with ⟨x, hx⟩
  set α : ℂ := ∑ i : Fin p, ζ⁻¹ ^ (i : ℕ) * (σL ^ (i : ℕ)) x
  have hα_ne : α ≠ 0 := hx
  have hζ_inv_L : ζ⁻¹ ∈ L := L.inv_mem hζ_mem_L
  have hσ_ζ_inv : σL ζ⁻¹ = ζ⁻¹ := σL.commutes ⟨ζ⁻¹, hζ_inv_L⟩
  have hσL_p : σL ^ p = 1 := by
    ext z
    rw [hσL_pow_apply, ← hσ_ord, pow_orderOf_eq_one]
    rfl
  have hσ_α : σL α = ζ * α := by
    have h1 : σL α = ∑ i : Fin p, ζ⁻¹ ^ (i : ℕ) * (σL ^ ((i : ℕ) + 1)) x := by
      simp only [α, map_sum, map_mul, map_pow, hσ_ζ_inv]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [pow_succ', AlgEquiv.mul_apply]
    have h2 : ζ * α = ∑ i : Fin p, ζ * (ζ⁻¹ ^ (i : ℕ) * (σL ^ (i : ℕ)) x) := by
      rw [Finset.mul_sum]
    rw [h1, h2]
    let e : Fin p ≃ Fin p :=
      { toFun := fun i => ⟨(i.1 + 1) % p, Nat.mod_lt _ hp_prime.pos⟩
        invFun := fun i => ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp_prime.pos⟩
        left_inv := fun i => by
          ext; dsimp
          have hi : i.1 < p := i.2
          have hp1 : 1 ≤ p := hp_prime.one_le
          calc ((i.1 + 1) % p + (p - 1)) % p
              = (i.1 + 1 + (p - 1)) % p := by rw [Nat.mod_add_mod]
            _ = (i.1 + p) % p := by congr 1; omega
            _ = i.1 % p := Nat.add_mod_right _ _
            _ = i.1 := Nat.mod_eq_of_lt hi
        right_inv := fun i => by
          ext; dsimp
          have hi : i.1 < p := i.2
          have hp1 : 1 ≤ p := hp_prime.one_le
          calc ((i.1 + (p - 1)) % p + 1) % p
              = (i.1 + (p - 1) + 1) % p := by rw [Nat.mod_add_mod]
            _ = (i.1 + p) % p := by congr 1; omega
            _ = i.1 % p := Nat.add_mod_right _ _
            _ = i.1 := Nat.mod_eq_of_lt hi }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [e]
    have hζ0 : ζ ≠ 0 := hζ_prim.ne_zero hp_prime.ne_zero
    by_cases h0 : i.1 = 0
    · have hmod : (i.1 + (p - 1)) % p = p - 1 := by
        rw [h0, zero_add]
        exact Nat.mod_eq_of_lt (by have := hp_prime.pos; omega)
      have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.one_le
      rw [hmod, hsucc, hσL_p, h0]
      simp only [pow_zero, AlgEquiv.one_apply, one_mul]
      have hinv_p : ζ⁻¹ ^ p = 1 := by rw [inv_pow, hζ_pow, inv_one]
      have hEq : ζ⁻¹ ^ (p - 1) = ζ := by
        have hstep : ζ⁻¹ ^ (p - 1) * ζ⁻¹ = 1 := by rw [← pow_succ, hsucc, hinv_p]
        have := congrArg (· * ζ) hstep
        simpa [mul_assoc, inv_mul_cancel₀ hζ0] using this
      rw [hEq]
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero h0
      have hlt : i.1 < p := i.2
      have hmod : (i.1 + (p - 1)) % p = i.1 - 1 := by
        have heq : i.1 + (p - 1) = (i.1 - 1) + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsucc : i.1 - 1 + 1 = i.1 := by omega
      rw [hmod, hsucc]
      have hpow : ζ * ζ⁻¹ ^ i.1 = ζ⁻¹ ^ (i.1 - 1) := by
        conv_lhs => rw [← hsucc, pow_succ]
        rw [← mul_assoc, mul_comm ζ (ζ⁻¹ ^ (i.1 - 1)), mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
      rw [← mul_assoc, hpow]
  have hσ_ζ : σL ζ = ζ := σL.commutes ⟨ζ, hζ_mem_L⟩
  have hσ_pow_α : ∀ k : ℕ, (σL ^ k) α = ζ ^ k * α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσ_ζ, hσ_α, pow_succ']
      ring
  -- `α ∉ L` because `σL α = ζ * α ≠ α`.
  have hα_not_L : α ∉ L := by
    intro hmem
    have hfix : σL α = α := σL.commutes ⟨α, hmem⟩
    rw [hσ_α] at hfix
    have : (ζ - 1) * α = 0 := by linear_combination hfix
    exact (mul_eq_zero.mp this).elim (sub_ne_zero.mpr hζ_ne_one) hα_ne
  -- Take a `p`-th root `β` of `α` in `ℂ` and form its `H`-norm `u = ∏_{j < p} σL^j(β) ∈ L`.
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hp_prime.pos
  set u : ℂ := ∏ i : Fin p, (σL ^ (i : ℕ)) β
  have hu_mem_L : u ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨m, rfl⟩
    have hσ_fix_u : σ u = u := by
      have h1 : σ u = ∏ i : Fin p, (σL ^ ((i : ℕ) + 1)) β := by
        change σL u = _
        simp only [u, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [pow_succ', AlgEquiv.mul_apply]
      let e : Fin p ≃ Fin p :=
        { toFun := fun i => ⟨(i.1 + 1) % p, Nat.mod_lt _ hp_prime.pos⟩
          invFun := fun i => ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp_prime.pos⟩
          left_inv := fun i => by
            ext; dsimp
            have hi : i.1 < p := i.2
            have hp1 : 1 ≤ p := hp_prime.one_le
            calc ((i.1 + 1) % p + (p - 1)) % p
                = (i.1 + 1 + (p - 1)) % p := by rw [Nat.mod_add_mod]
              _ = (i.1 + p) % p := by congr 1; omega
              _ = i.1 % p := Nat.add_mod_right _ _
              _ = i.1 := Nat.mod_eq_of_lt hi
          right_inv := fun i => by
            ext; dsimp
            have hi : i.1 < p := i.2
            have hp1 : 1 ≤ p := hp_prime.one_le
            calc ((i.1 + (p - 1)) % p + 1) % p
                = (i.1 + (p - 1) + 1) % p := by rw [Nat.mod_add_mod]
              _ = (i.1 + p) % p := by congr 1; omega
              _ = i.1 % p := Nat.add_mod_right _ _
              _ = i.1 := Nat.mod_eq_of_lt hi }
      calc σ u
          = ∏ i : Fin p, (σL ^ ((i : ℕ) + 1)) β := h1
        _ = ∏ i : Fin p, (σL ^ ((e i : ℕ))) β := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp [e]
            by_cases hlast : i.1 + 1 = p
            · rw [hlast, Nat.mod_self, hσL_p]
              rfl
            · have hlt : i.1 + 1 < p := by have := i.2; omega
              rw [Nat.mod_eq_of_lt hlt]
        _ = ∏ i : Fin p, (σL ^ (i : ℕ)) β := Equiv.prod_comp e (fun i : Fin p => (σL ^ (i : ℕ)) β)
        _ = u := rfl
    have hpow_fix : ∀ k : ℕ, (σ ^ k) u = u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσ_fix_u]
    have hinv_fix : σ⁻¹ u = u := by
      have := congrArg (σ⁻¹ : ℂ ≃ₐ[F] ℂ) hσ_fix_u
      simpa using this.symm
    have hzpow_fix : ∀ k : ℤ, (σ ^ k) u = u := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hσ_fix_u, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hinv_fix, ih]
    exact hzpow_fix m
  -- Compute `u ^ p = ζ ^ (p * (p - 1) / 2) * α ^ p`.
  have hup : u ^ p = (∏ i : Fin p, ζ ^ (i : ℕ)) * α ^ p := by
    calc u ^ p
        = ∏ i : Fin p, ((σL ^ (i : ℕ)) β) ^ p := (Finset.prod_pow _ _ _).symm
      _ = ∏ i : Fin p, (σL ^ (i : ℕ)) (β ^ p) := by
          refine Finset.prod_congr rfl fun i _ => (map_pow (σL ^ (i : ℕ)) β p).symm
      _ = ∏ i : Fin p, (ζ ^ (i : ℕ) * α) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hβ, hσ_pow_α]
      _ = (∏ i : Fin p, ζ ^ (i : ℕ)) * (∏ _i : Fin p, α) := Finset.prod_mul_distrib
      _ = (∏ i : Fin p, ζ ^ (i : ℕ)) * α ^ p := by simp
  have hsum_fin : ∑ i : Fin p, (i : ℕ) = p * (p - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) p, Finset.sum_range_id]
  have hprod_ζ : ∏ i : Fin p, ζ ^ (i : ℕ) = ζ ^ (p * (p - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum_fin]
  rw [hprod_ζ] at hup
  rcases hp_prime.eq_two_or_odd with rfl | hodd
  · -- Case `p = 2`: `ζ = -1`, so `u^2 = -α^2 = (I * α)^2`, hence `α ∈ L`.
    have hζ_neg : ζ = -1 := by
      have hsq : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ_pow
      have hplus : ζ + 1 = 0 := (mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hζ_ne_one)
      linear_combination hplus
    have hsq : (Complex.I * u) ^ 2 = α ^ 2 := by
      have : u ^ 2 = -α ^ 2 := by
        simpa [hζ_neg] using hup
      calc (Complex.I * u) ^ 2 = Complex.I ^ 2 * u ^ 2 := mul_pow _ _ _
        _ = (-1) * (-α ^ 2) := by rw [Complex.I_sq, this]
        _ = α ^ 2 := by ring
    have hfac : (α - Complex.I * u) * (α + Complex.I * u) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hα_eq : α = Complex.I * u := sub_eq_zero.mp h1
      exact hα_not_L (hα_eq ▸ L.mul_mem hI_mem_L hu_mem_L)
    · have hα_eq : α = -(Complex.I * u) := eq_neg_of_add_eq_zero_left h2
      exact hα_not_L (hα_eq ▸ L.neg_mem (L.mul_mem hI_mem_L hu_mem_L))
  · -- Case `p` odd: `p ∣ p * (p - 1) / 2`, so `u^p = α^p`, hence `α / u` is a power of `ζ` in `L`.
    have heven : 2 ∣ p - 1 := by omega
    rcases heven with ⟨k, hk⟩
    have hdiv : p * (p - 1) / 2 = p * k := by
      rw [hk, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have hζ_one : ζ ^ (p * (p - 1) / 2) = 1 := by
      rw [hdiv, pow_mul, hζ_pow, one_pow]
    rw [hζ_one, one_mul] at hup
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_pow hp_prime.ne_zero] at hup
      exact hα_ne (eq_zero_of_pow_eq_zero hup.symm)
    have hratio_pow : (α / u) ^ p = 1 := by
      rw [div_pow, ← hup, div_self (pow_ne_zero p hu_ne)]
    obtain ⟨m, _, hm⟩ := hζ_prim.eq_pow_of_pow_eq_one hratio_pow
    have hratio_L : α / u ∈ L := by
      rw [← hm]
      exact L.pow_mem hζ_mem_L m
    have hα_eq : α = (α / u) * u := (div_mul_cancel₀ α hu_ne).symm
    exact hα_not_L (hα_eq ▸ L.mul_mem hratio_L hu_mem_L)

/-- Real Artin–Schreier collapse: any subfield `K ⊆ ℝ` with `FiniteDimensional K ℝ`
equals `⊤`. -/
theorem subfield_eq_top_of_finiteDimensional_real (K : Subfield ℝ)
    [FiniteDimensional K ℝ] : K = ⊤ := by
  let F : Subfield ℂ :=
    { carrier := {z : ℂ | z.re ∈ K ∧ z.im ∈ K}
      zero_mem' := ⟨K.zero_mem, K.zero_mem⟩
      one_mem' := ⟨K.one_mem, K.zero_mem⟩
      add_mem' := fun ha hb => ⟨K.add_mem ha.1 hb.1, K.add_mem ha.2 hb.2⟩
      neg_mem' := fun ha => ⟨K.neg_mem ha.1, K.neg_mem ha.2⟩
      mul_mem' := fun ha hb =>
        ⟨by simpa [Complex.mul_re] using K.sub_mem (K.mul_mem ha.1 hb.1) (K.mul_mem ha.2 hb.2),
         by simpa [Complex.mul_im] using K.add_mem (K.mul_mem ha.1 hb.2) (K.mul_mem ha.2 hb.1)⟩
      inv_mem' := fun {z} hz => by
        have hns : Complex.normSq z ∈ K :=
          K.add_mem (K.mul_mem hz.1 hz.1) (K.mul_mem hz.2 hz.2)
        refine ⟨?_, ?_⟩
        · simpa [Complex.inv_re] using K.div_mem hz.1 hns
        · simpa [Complex.inv_im] using K.div_mem (K.neg_mem hz.2) hns }
  have hI : Complex.I ∈ F := ⟨K.zero_mem, K.one_mem⟩
  have : FiniteDimensional F ℂ := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := ℝ)
    refine Module.Finite.of_fg_top ⟨s.image Complex.ofReal, ?_⟩
    rw [eq_top_iff]
    intro z _
    have hre : z.re ∈ Submodule.span K (s : Set ℝ) := by rw [hs]; trivial
    have him : z.im ∈ Submodule.span K (s : Set ℝ) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hre him
    rcases hre with ⟨c, hc_eq⟩
    rcases him with ⟨d, hd_eq⟩
    have hz_eq : z = ∑ x ∈ s, ((⟨(c x : ℝ) + (d x : ℝ) * Complex.I,
        ⟨by simp [(c x).2], by simp [(d x).2]⟩⟩ : F) : ℂ) * (x : ℂ) := by
      apply Complex.ext
      · rw [← hc_eq.2]
        simp [Complex.re_sum]
        rfl
      · rw [← hd_eq.2]
        simp [Complex.im_sum]
        rfl
    rw [hz_eq]
    refine Submodule.sum_mem _ fun x hx => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hx)))
  have hFtop : F = ⊤ := subfield_eq_top_of_finiteDimensional_complex F hI
  ext x
  simp only [Subfield.mem_top, iff_true]
  have hx : (x : ℂ) ∈ F := by rw [hFtop]; trivial
  simpa using hx.1

/-- Algebraic rigidity for real subrings: if `ℝ` is spanned as an `R`-module by finitely many
real numbers `a : Fin n → ℝ`, then `R = ⊤`. -/
theorem subring_eq_top_of_linear_surj {R : Subring ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hsurj : Function.Surjective (fun r : Fin n → R => ∑ i : Fin n, a i * (r i : ℝ))) :
    R = ⊤ := by
  have hfin : Module.Finite R ℝ := by
    refine Module.Finite.of_fg_top ⟨Finset.univ.image a, ?_⟩
    rw [eq_top_iff]
    intro x _
    rcases hsurj x with ⟨r, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : a i ∈ Submodule.span R ((Finset.univ.image a : Finset ℝ) : Set ℝ) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have := Submodule.smul_mem _ (r i) hmem
    simpa [Subring.smul_def, mul_comm] using this
  let K : Subfield ℝ :=
    { R with
      inv_mem' := fun {x} hx => by
        by_cases hx0 : x = 0
        · simp [hx0]
        · exact inv_mem_of_finite_module_real hfin hx hx0 }
  have : FiniteDimensional K ℝ := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ℝ)
    refine Module.Finite.of_fg_top ⟨s, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span R (s : Set ℝ) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hx
    rcases hx with ⟨c, hc_eq⟩
    rw [← hc_eq.2]
    refine Submodule.sum_mem _ fun y hy => ?_
    have := Submodule.smul_mem (Submodule.span K (s : Set ℝ)) (⟨(c y : ℝ), (c y).2⟩ : K)
      (Submodule.subset_span (Finset.mem_coe.mpr hy))
    exact this
  have hKtop : K = ⊤ := subfield_eq_top_of_finiteDimensional_real K
  ext x
  simp only [Subring.mem_top, iff_true]
  change x ∈ K
  rw [hKtop]; trivial

/- ## Section 3: Fourier-Free Gaussian Marstrand Projection -/

/-- The 1D Gaussian heat kernel of width `ε > 0`. -/
noncomputable def gaussKernel (ε : ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ε)⁻¹ * Real.exp (-(u ^ 2) / (2 * ε ^ 2)))

/-- `lintegral` of a shifted 1D Gaussian `exp (-b * (t - m)^2)` for `b > 0`. -/
lemma lintegral_exp_neg_mul_sq_shift {b : ℝ} (hb : 0 < b) (m : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * (t - m) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  have hshift :
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * (t - m) ^ 2))) =
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * t ^ 2)) := by
    have h1 := MeasureTheory.lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => ENNReal.ofReal (Real.exp (-b * t ^ 2))) (-m)
    simpa [sub_eq_add_neg] using h1
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian]

/-- The 1D Gaussian kernel integrates to `1`. -/
lemma lintegral_gaussKernel {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t : ℝ, gaussKernel ε t = 1 := by
  have hb : 0 < (2 * ε ^ 2)⁻¹ := by positivity
  have h1 : ∀ t : ℝ, gaussKernel ε t =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ε)⁻¹) *
        ENNReal.ofReal (Real.exp (-(2 * ε ^ 2)⁻¹ * (t - 0) ^ 2)) := by
    intro t
    unfold gaussKernel
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [sub_zero, div_eq_mul_inv, neg_mul, neg_mul, mul_comm]
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq_shift hb 0,
    ← ENNReal.ofReal_mul (by positivity)]
  have hval : (Real.sqrt (2 * Real.pi) * ε)⁻¹ * Real.sqrt (Real.pi / (2 * ε ^ 2)⁻¹) = 1 := by
    rw [div_inv_eq_mul, show Real.pi * (2 * ε ^ 2) = (2 * Real.pi) * ε ^ 2 by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hε.le]
    have hne : Real.sqrt (2 * Real.pi) * ε ≠ 0 := by positivity
    exact inv_mul_cancel₀ hne
  rw [hval, ENNReal.ofReal_one]

/-- Exact 1D Gaussian convolution:
`∫⁻ t, gaussKernel ε (t - u₁) * gaussKernel ε (t - u₂) = (2√π ε)⁻¹ exp(-(u₁ - u₂)² / (4ε²))`. -/
lemma lintegral_gaussKernel_mul {ε : ℝ} (hε : 0 < ε) (u₁ u₂ : ℝ) :
    ∫⁻ t : ℝ, gaussKernel ε (t - u₁) * gaussKernel ε (t - u₂) =
      ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
        Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2))) := by
  have hb : 0 < (ε ^ 2)⁻¹ := by positivity
  set m : ℝ := (u₁ + u₂) / 2
  have hpt : ∀ t : ℝ, gaussKernel ε (t - u₁) * gaussKernel ε (t - u₂) =
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2) *
        Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2))) *
        ENNReal.ofReal (Real.exp (-(ε ^ 2)⁻¹ * (t - m) ^ 2)) := by
    intro t
    unfold gaussKernel
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : -((t - u₁) ^ 2) / (2 * ε ^ 2) + -((t - u₂) ^ 2) / (2 * ε ^ 2) =
        -((u₁ - u₂) ^ 2) / (4 * ε ^ 2) + -(ε ^ 2)⁻¹ * (t - m) ^ 2 := by
      have hε2 : ε ^ 2 ≠ 0 := by positivity
      dsimp only [m]
      field_simp [hε2]
      ring
    calc ((Real.sqrt (2 * Real.pi) * ε)⁻¹ * Real.exp (-((t - u₁) ^ 2) / (2 * ε ^ 2))) *
          ((Real.sqrt (2 * Real.pi) * ε)⁻¹ * Real.exp (-((t - u₂) ^ 2) / (2 * ε ^ 2)))
        = (Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 *
            (Real.exp (-((t - u₁) ^ 2) / (2 * ε ^ 2)) *
              Real.exp (-((t - u₂) ^ 2) / (2 * ε ^ 2))) := by ring
      _ = (Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 *
            Real.exp (-((t - u₁) ^ 2) / (2 * ε ^ 2) + -((t - u₂) ^ 2) / (2 * ε ^ 2)) := by
            rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 *
            Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2) + -(ε ^ 2)⁻¹ * (t - m) ^ 2) := by
            rw [hsq]
      _ = ((Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 *
            Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2))) *
            Real.exp (-(ε ^ 2)⁻¹ * (t - m) ^ 2) := by
            rw [Real.exp_add]; ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq_shift hb m,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hconst : (Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 * Real.sqrt (Real.pi / (ε ^ 2)⁻¹) =
      (2 * Real.sqrt Real.pi * ε)⁻¹ := by
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hε.le,
      inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqpi0 : Real.sqrt Real.pi ≠ 0 := by positivity
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp [hpi, hsqpi0, hε0]
    nlinarith [hsqpi]
  calc ((Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 * Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2))) *
        Real.sqrt (Real.pi / (ε ^ 2)⁻¹)
      = ((Real.sqrt (2 * Real.pi) * ε)⁻¹ ^ 2 * Real.sqrt (Real.pi / (ε ^ 2)⁻¹)) *
          Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2)) := by ring
    _ = (2 * Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-((u₁ - u₂) ^ 2) / (4 * ε ^ 2)) := by
          rw [hconst]

/-- 1D standard Gaussian probability measure `γ₁ = gaussKernel 1 · volume`. -/
noncomputable def stdGauss1 : Measure ℝ :=
  volume.withDensity (gaussKernel 1)

instance isProbabilityMeasure_stdGauss1 : IsProbabilityMeasure stdGauss1 := by
  constructor
  rw [stdGauss1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_gaussKernel one_pos

/-- 1D Gaussian expectation bound (uniform in shift `c`):
`∫⁻ u, exp(-(v * u + c)² / (4ε²)) ∂stdGauss1 ≤ (1 + v² / (2ε²))^(-1/2)`. -/
lemma lintegral_exp_neg_affine_sq_stdGauss1 {ε : ℝ} (hε : 0 < ε) (v c : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((v * u + c) ^ 2) / (4 * ε ^ 2))) ∂stdGauss1 ≤
      ENNReal.ofReal ((Real.sqrt (1 + v ^ 2 / (2 * ε ^ 2)))⁻¹) := by
  rw [stdGauss1, lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussKernel; fun_prop)
    (by fun_prop)]
  set A : ℝ := v ^ 2 / (4 * ε ^ 2) + 1 / 2
  have hA : 0 < A := by positivity
  set u₀ : ℝ := v * c / (4 * ε ^ 2 * A)
  have hle : ∀ u : ℝ,
      gaussKernel 1 u * ENNReal.ofReal (Real.exp (-((v * u + c) ^ 2) / (4 * ε ^ 2))) ≤
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ENNReal.ofReal (Real.exp (-A * (u - (-u₀)) ^ 2)) := by
    intro u
    unfold gaussKernel
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmul : (Real.sqrt (2 * Real.pi) * 1)⁻¹ * Real.exp (-(u ^ 2) / (2 * 1 ^ 2)) *
        Real.exp (-((v * u + c) ^ 2) / (4 * ε ^ 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(u ^ 2 / 2 + (v * u + c) ^ 2 / (4 * ε ^ 2))) := by
      rw [mul_one, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hmul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hcomp : u ^ 2 / 2 + (v * u + c) ^ 2 / (4 * ε ^ 2) - A * (u - (-u₀)) ^ 2 =
        c ^ 2 / (8 * ε ^ 2 * A) := by
      have hε2 : ε ^ 2 ≠ 0 := by positivity
      have hA0 : A ≠ 0 := hA.ne'
      dsimp only [u₀]
      have hAdef : A = v ^ 2 / (4 * ε ^ 2) + 1 / 2 := rfl
      field_simp [hε2, hA0]
      rw [hAdef]
      field_simp [hε2]
      ring
    have hnonneg : 0 ≤ c ^ 2 / (8 * ε ^ 2 * A) := by positivity
    linarith
  calc ∫⁻ u : ℝ, gaussKernel 1 u *
          ENNReal.ofReal (Real.exp (-((v * u + c) ^ 2) / (4 * ε ^ 2)))
      ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ENNReal.ofReal (Real.exp (-A * (u - (-u₀)) ^ 2)) := lintegral_mono hle
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ENNReal.ofReal (Real.sqrt (Real.pi / A)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq_shift hA (-u₀)]
    _ = ENNReal.ofReal ((Real.sqrt (1 + v ^ 2 / (2 * ε ^ 2)))⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2A : 2 * A = 1 + v ^ 2 / (2 * ε ^ 2) := by
            dsimp only [A]; ring
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
          congr 1
          rw [← h2A]
          field_simp [hpi, hA.ne']

/-- Coordinate-projected Gaussian bound on `Fin n → ℝ` against product standard Gaussian `γ_n`:
for any nonzero `v : Fin n → ℝ`,
`∫⁻ a, (2√π ε)⁻¹ exp(-⟨a, v⟩² / (4ε²)) ∂γ_n ≤ (√(2π) * ‖v‖)⁻¹`. -/
lemma lintegral_gauss_proj_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∫⁻ a : Fin n → ℝ, ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
        Real.exp (-((∑ i : Fin n, a i * v i) ^ 2) / (4 * ε ^ 2)))
      ∂(Measure.pi fun _ : Fin n => stdGauss1) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖v‖)⁻¹) := by
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ m =>
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), |v j| = ‖v‖ := by
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
        ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
      refine ⟨j, le_antisymm ?_ ?_⟩
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (v j))]
        intro i
        simpa [Real.norm_eq_abs] using hjmax i (Finset.mem_univ i)
    set γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => stdGauss1
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGauss1) j
    have hmeas_fn : Measurable (fun a : Fin (m + 1) → ℝ =>
        ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
          Real.exp (-((∑ i : Fin (m + 1), a i * v i) ^ 2) / (4 * ε ^ 2)))) := by
      fun_prop
    have hrew :
        (∫⁻ a : Fin (m + 1) → ℝ, ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((∑ i : Fin (m + 1), a i * v i) ^ 2) / (4 * ε ^ 2)))
          ∂(Measure.pi fun _ : Fin (m + 1) => stdGauss1)) =
        ∫⁻ p : ℝ × (Fin m → ℝ), ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((p.1 * v j + ∑ k : Fin m, p.2 k * v (j.succAbove k)) ^ 2) /
              (4 * ε ^ 2)))
          ∂(stdGauss1.prod γm) := by
      rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ j).symm.measurableEmbedding]
      refine lintegral_congr fun p => ?_
      have hsum := Fin.sum_univ_succAbove (fun i : Fin (m + 1) =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm p i * v i) j
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum ⊢
      rw [hsum]
    rw [hrew, lintegral_prod_symm _ (by fun_prop)]
    have hinner : ∀ y : Fin m → ℝ,
        (∫⁻ u : ℝ, ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((u * v j + ∑ k : Fin m, y k * v (j.succAbove k)) ^ 2) /
              (4 * ε ^ 2))) ∂stdGauss1) ≤
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖v‖)⁻¹) := by
      intro y
      set c : ℝ := ∑ k : Fin m, y k * v (j.succAbove k)
      have hpull : ∀ u : ℝ,
          ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((u * v j + c) ^ 2) / (4 * ε ^ 2))) =
          ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹) *
            ENNReal.ofReal (Real.exp (-((v j * u + c) ^ 2) / (4 * ε ^ 2))) := by
        intro u
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm u (v j)]
      simp_rw [hpull]
      rw [lintegral_const_mul _ (by fun_prop)]
      calc ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹) *
            (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((v j * u + c) ^ 2) / (4 * ε ^ 2))) ∂stdGauss1)
          ≤ ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹) *
              ENNReal.ofReal ((Real.sqrt (1 + (v j) ^ 2 / (2 * ε ^ 2)))⁻¹) :=
            mul_le_mul_right (lintegral_exp_neg_affine_sq_stdGauss1 hε (v j) c) _
        _ = ENNReal.ofReal (((2 * Real.sqrt Real.pi * ε) *
              Real.sqrt (1 + (v j) ^ 2 / (2 * ε ^ 2)))⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_inv]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖v‖)⁻¹) := by
            apply ENNReal.ofReal_le_ofReal
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            have hsq_le : (Real.sqrt (2 * Real.pi) * ‖v‖) ^ 2 ≤
                (2 * Real.sqrt Real.pi * ε * Real.sqrt (1 + (v j) ^ 2 / (2 * ε ^ 2))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity), ← hj, sq_abs]
              have hε2 : ε ^ 2 ≠ 0 := by positivity
              have h1 : 2 ^ 2 * Real.pi * ε ^ 2 * (1 + v j ^ 2 / (2 * ε ^ 2)) =
                  4 * Real.pi * ε ^ 2 + 2 * Real.pi * v j ^ 2 := by
                field_simp [hε2]
                ring
              rw [h1]
              nlinarith [Real.pi_pos, sq_nonneg ε]
            exact le_of_sq_le_sq hsq_le (by positivity)
    calc ∫⁻ y : Fin m → ℝ, ∫⁻ u : ℝ, ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((u * v j + ∑ k : Fin m, y k * v (j.succAbove k)) ^ 2) /
              (4 * ε ^ 2))) ∂stdGauss1 ∂γm
        ≤ ∫⁻ _y : Fin m → ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖v‖)⁻¹) ∂γm :=
          lintegral_mono hinner
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖v‖)⁻¹) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- Finite 1-energy of the `n`-fold product of an `s`-Frostman probability measure
whenever `n * s > 1`. -/
lemma lintegral_inv_norm_lt_top_of_frostman
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s C : ℝ} (hC : 0 < C)
    (hfrost : ∀ x : ℝ, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    {n : ℕ} (hns : 1 < (n : ℝ) * s) :
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹
      ∂(Measure.pi fun _ : Fin n => μ) ∂(Measure.pi fun _ : Fin n => μ) < ⊤ := by
  set ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => μ
  have hball : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C ^ n * r ^ ((n : ℝ) * s)) := by
    intro x r hr
    have hcb : Metric.closedBall x r = Set.univ.pi (fun i : Fin n => Metric.closedBall (x i) r) := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_univ_pi, dist_pi_le_iff hr.le]
    rw [hcb, Measure.pi_pi]
    calc ∏ i : Fin n, μ (Metric.closedBall (x i) r)
        ≤ ∏ _i : Fin n, ENNReal.ofReal (C * r ^ s) :=
          Finset.prod_le_prod fun i _ => hfrost (x i) r hr
      _ = (ENNReal.ofReal (C * r ^ s)) ^ n := by simp
      _ = ENNReal.ofReal ((C * r ^ s) ^ n) := (ENNReal.ofReal_pow (by positivity) n).symm
      _ = ENNReal.ofReal (C ^ n * r ^ ((n : ℝ) * s)) := by
          congr 1
          rw [mul_pow, ← Real.rpow_natCast (r ^ s) n, ← Real.rpow_mul hr.le, mul_comm s (n : ℝ)]
  have hsingle : ∀ x : Fin n → ℝ, ν {x} = 0 := by
    intro x
    apply le_antisymm _ (by simp)
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    rw [zero_add]
    have hlim : Tendsto (fun k : ℕ => C ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ ((n : ℝ) * s))
        atTop (𝓝 0) := by
      have hbase : ((2 : ℝ) ^ (-((n : ℝ) * s))) < 1 := by
        rw [Real.rpow_lt_one_iff (by norm_num)]
        right; left; exact ⟨by norm_num, by linarith⟩
      have hpos0 : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * s)) := by positivity
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hpos0 hbase
      have hrew : (fun k : ℕ => C ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ ((n : ℝ) * s)) =
          fun k : ℕ => C ^ n * ((2 : ℝ) ^ (-((n : ℝ) * s))) ^ k := by
        ext k
        congr 1
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hrew]
      simpa using hpow.const_mul (C ^ n)
    have hδpos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim (δ : ℝ) hδpos
    have hrpos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
    have hsub : ({x} : Set (Fin n → ℝ)) ⊆ Metric.closedBall x ((2 : ℝ) ^ (-(k : ℝ))) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact Metric.mem_closedBall_self hrpos.le
    calc ν {x} ≤ ν (Metric.closedBall x ((2 : ℝ) ^ (-(k : ℝ)))) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ ((n : ℝ) * s)) := hball x _ hrpos
      _ ≤ (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
          have hlt := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact hlt.le
  set q : ℝ := (2 : ℝ) ^ (1 - (n : ℝ) * s)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [Real.rpow_lt_one_iff (by norm_num)]
    right; left; exact ⟨by norm_num, by linarith⟩
  set B : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * C ^ n * (1 - q)⁻¹)
  have hB : B < ⊤ := by
    apply ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  have hslice : ∀ x : Fin n → ℝ,
      ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ≤ B := by
    intro x
    let S_far : Set (Fin n → ℝ) := {y | 1 ≤ ‖x - y‖}
    let T_shell : ℕ → Set (Fin n → ℝ) :=
      fun k => {y | (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) < ‖x - y‖ ∧ ‖x - y‖ ≤ (2 : ℝ) ^ (-(k : ℝ))}
    have hcov' : ({x} : Set (Fin n → ℝ))ᶜ ⊆ S_far ∪ ⋃ k : ℕ, T_shell k := by
      intro y hy
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hy (by simp [h])))
      by_cases h1 : 1 < ‖x - y‖
      · exact Or.inl h1.le
      · push Not at h1
        right
        have hle_inv : 1 ≤ ‖x - y‖⁻¹ := one_le_inv₀ hpos |>.mpr h1
        have hlog_nn : 0 ≤ Real.log ‖x - y‖⁻¹ / Real.log 2 :=
          div_nonneg (Real.log_nonneg hle_inv) (Real.log_pos (by norm_num)).le
        set k : ℕ := Nat.floor (Real.log ‖x - y‖⁻¹ / Real.log 2)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
        · have hk1 : Real.log ‖x - y‖⁻¹ / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hmul : Real.log ‖x - y‖⁻¹ < ((k : ℝ) + 1) * Real.log 2 :=
            (div_lt_iff₀ hlog2).mp hk1
          have hexp : ‖x - y‖⁻¹ < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
            rw [← Real.exp_log (inv_pos.mpr hpos), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact Real.exp_lt_exp.mpr (by push_cast; linarith)
          rw [Real.rpow_neg (by norm_num)]
          have hinv := (inv_lt_inv₀ (by positivity) (inv_pos.mpr hpos)).mpr hexp
          simpa [inv_inv] using hinv
        · have hk0 : (k : ℝ) ≤ Real.log ‖x - y‖⁻¹ / Real.log 2 := Nat.floor_le hlog_nn
          have hmul : (k : ℝ) * Real.log 2 ≤ Real.log ‖x - y‖⁻¹ :=
            (le_div_iff₀ hlog2).mp hk0
          have hexp : (2 : ℝ) ^ (k : ℝ) ≤ ‖x - y‖⁻¹ := by
            rw [← Real.exp_log (inv_pos.mpr hpos), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact Real.exp_le_exp.mpr (by linarith)
          rw [Real.rpow_neg (by norm_num)]
          have := (inv_le_inv₀ (inv_pos.mpr hpos) (by positivity)).mpr hexp
          simpa using this
    have hsplit_zero :
        (∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) =
          ∫⁻ y in ({x} : Set (Fin n → ℝ))ᶜ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν := by
      have hcompl : ({x} : Set (Fin n → ℝ))ᶜ =ᵐ[ν] Set.univ := by
        rw [ae_eq_univ, compl_compl]
        exact hsingle x
      rw [Measure.restrict_congr_set hcompl, Measure.restrict_univ]
    rw [hsplit_zero]
    have hle_union :
        (∫⁻ y in ({x} : Set (Fin n → ℝ))ᶜ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) ≤
          (∫⁻ y in S_far, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) +
            ∑' k : ℕ, ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν := by
      calc (∫⁻ y in ({x} : Set (Fin n → ℝ))ᶜ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν)
          ≤ ∫⁻ y in S_far ∪ ⋃ k : ℕ, T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν :=
            lintegral_mono_set hcov'
        _ ≤ (∫⁻ y in S_far, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) +
              ∫⁻ y in ⋃ k : ℕ, T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in S_far, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) +
              ∑' k : ℕ, ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν :=
            add_le_add_right (lintegral_iUnion_le _ _) _
    have hfar : ∫⁻ y in S_far, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ≤ 1 := by
      calc ∫⁻ y in S_far, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν
          ≤ ∫⁻ _y in S_far, (1 : ℝ≥0∞) ∂ν := by
            refine setLIntegral_mono_ae' (by measurability) (ae_of_all _ fun y hy => ?_)
            have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖x - y‖ := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hy
            exact ENNReal.inv_le_one.mpr h1
        _ = ν S_far := by simp
        _ ≤ 1 := by simpa using measure_mono (Set.subset_univ S_far) (μ := ν)
    have hshell : ∀ k : ℕ,
        ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ≤
          ENNReal.ofReal (2 * C ^ n * q ^ k) := by
      intro k
      have hrpos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
      have hsub_cb : T_shell k ⊆ Metric.closedBall x ((2 : ℝ) ^ (-(k : ℝ))) := by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hy.2
      calc ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν
          ≤ ∫⁻ _y in T_shell k, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ∂ν := by
            refine setLIntegral_mono_ae' (by measurability) (ae_of_all _ fun y hy => ?_)
            have hlt : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) < ‖x - y‖ := hy.1
            have hpos_l : 0 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by positivity
            rw [← ENNReal.ofReal_inv_of_pos (hpos_l.trans hlt)]
            apply ENNReal.ofReal_le_ofReal
            have := inv_le_inv₀ (hpos_l.trans hlt) hpos_l |>.mpr hlt.le
            rwa [Real.rpow_neg (by norm_num), inv_inv] at this
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) * ν (T_shell k) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) *
              ENNReal.ofReal (C ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ ((n : ℝ) * s)) :=
            mul_le_mul_right ((measure_mono hsub_cb).trans (hball x _ hrpos)) _
        _ = ENNReal.ofReal (2 * C ^ n * q ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (k : ℝ) := by
              push_cast
              rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
            have h2 : ((2 : ℝ) ^ (-(k : ℝ))) ^ ((n : ℝ) * s) =
                (2 : ℝ) ^ (-(k : ℝ) * ((n : ℝ) * s)) := by
              rw [← Real.rpow_mul (by norm_num)]
            have h3 : q ^ k = (2 : ℝ) ^ ((k : ℝ) * (1 - (n : ℝ) * s)) := by
              dsimp only [q]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
            rw [h1, h2, h3]
            have h4 : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * ((n : ℝ) * s)) =
                (2 : ℝ) ^ ((k : ℝ) * (1 - (n : ℝ) * s)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1; ring
            calc 2 * (2 : ℝ) ^ (k : ℝ) * (C ^ n * (2 : ℝ) ^ (-(k : ℝ) * ((n : ℝ) * s)))
                = 2 * C ^ n * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * ((n : ℝ) * s))) := by
                    ring
              _ = 2 * C ^ n * (2 : ℝ) ^ ((k : ℝ) * (1 - (n : ℝ) * s)) := by rw [h4]
    have hsum_le :
        (∑' k : ℕ, ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν) ≤
          ENNReal.ofReal (2 * C ^ n * (1 - q)⁻¹) := by
      calc (∑' k : ℕ, ∫⁻ y in T_shell k, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν)
          ≤ ∑' k : ℕ, ENNReal.ofReal (2 * C ^ n * q ^ k) := ENNReal.tsum_le_tsum hshell
        _ = ENNReal.ofReal (∑' k : ℕ, (2 * C ^ n) * q ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              ((summable_geometric_of_lt_one hq0 hq1).mul_left _)]
        _ = ENNReal.ofReal (2 * C ^ n * (1 - q)⁻¹) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    exact hle_union.trans (add_le_add hfar hsum_le)
  calc ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν
      ≤ ∫⁻ _x : Fin n → ℝ, B ∂ν := lintegral_mono hslice
    _ = B := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := hB

/-- `ENNReal` Cauchy–Schwarz on a set `U`:
`(∫⁻ t in U, f t)^2 ≤ volume U * ∫⁻ t in U, (f t)^2` whenever `∫⁻ t in U, (f t)^2 ≠ ⊤`. -/
lemma sq_setLIntegral_le_mul_setLIntegral_sq {U : Set ℝ} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hfin : ∫⁻ t in U, (f t) ^ 2 ≠ ⊤) :
    (∫⁻ t in U, f t) ^ 2 ≤ volume U * ∫⁻ t in U, (f t) ^ 2 := by
  by_cases hU0 : volume U = 0
  · have hzero : ∫⁻ t in U, f t = 0 := by
      rw [Measure.restrict_eq_zero.mpr hU0, lintegral_zero_measure]
    simp [hzero]
  by_cases hUtop : volume U = ⊤
  · by_cases hf0 : ∫⁻ t in U, (f t) ^ 2 = 0
    · have hae : ∀ᵐ t ∂(volume.restrict U), f t ^ 2 = 0 :=
        (lintegral_eq_zero_iff (hf.pow_const 2)).mp hf0
      have hae' : ∀ᵐ t ∂(volume.restrict U), f t = 0 :=
        hae.mono fun t ht => by simpa using ht
      have hzero : ∫⁻ t in U, f t = 0 := lintegral_eq_zero_iff hf |>.mpr hae'
      simp [hzero]
    · rw [hUtop, ENNReal.top_mul hf0]
      exact le_top
  set A : ℝ≥0∞ := volume U
  set B : ℝ≥0∞ := ∫⁻ t in U, (f t) ^ 2
  by_cases hB0 : B = 0
  · have hae : ∀ᵐ t ∂(volume.restrict U), f t ^ 2 = 0 :=
      (lintegral_eq_zero_iff (hf.pow_const 2)).mp hB0
    have hae' : ∀ᵐ t ∂(volume.restrict U), f t = 0 :=
      hae.mono fun t ht => by simpa using ht
    have hzero : ∫⁻ t in U, f t = 0 := lintegral_eq_zero_iff hf |>.mpr hae'
    simp [hzero]
  -- Both `A` and `B` are strictly positive and finite; apply Young's inequality with `c = √(B / A)`.
  set c : ℝ := Real.sqrt (B.toReal / A.toReal)
  have hApos : 0 < A.toReal := ENNReal.toReal_pos hU0 hUtop
  have hBpos : 0 < B.toReal := ENNReal.toReal_pos hB0 hfin
  have hcpos : 0 < c := Real.sqrt_pos.mpr (div_pos hBpos hApos)
  have hpt : ∀ t : ℝ, ENNReal.ofReal (2 * c) * f t ≤
      ENNReal.ofReal (c ^ 2) + (f t) ^ 2 := by
    intro t
    by_cases hft : f t = ⊤
    · simp [hft]
    · have hreal : 2 * c * (f t).toReal ≤ c ^ 2 + (f t).toReal ^ 2 := by
        nlinarith [sq_nonneg (c - (f t).toReal)]
      have hlhs : ENNReal.ofReal (2 * c) * f t = ENNReal.ofReal (2 * c * (f t).toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hft]
        rw [← ENNReal.ofReal_mul (by positivity)]
      have hrhs : ENNReal.ofReal (c ^ 2) + (f t) ^ 2 =
          ENNReal.ofReal (c ^ 2 + (f t).toReal ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hft]
      rw [hlhs, hrhs]
      exact ENNReal.ofReal_le_ofReal hreal
  have hint : ENNReal.ofReal (2 * c) * ∫⁻ t in U, f t ≤
      ENNReal.ofReal (c ^ 2) * A + B := by
    calc ENNReal.ofReal (2 * c) * ∫⁻ t in U, f t
        = ∫⁻ t in U, ENNReal.ofReal (2 * c) * f t := (lintegral_const_mul _ hf).symm
      _ ≤ ∫⁻ t in U, (ENNReal.ofReal (c ^ 2) + (f t) ^ 2) := lintegral_mono hpt
      _ = (∫⁻ _t in U, ENNReal.ofReal (c ^ 2)) + B :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (c ^ 2) * A + B := by
          rw [setLIntegral_const]
  have hc2 : c ^ 2 = B.toReal / A.toReal := Real.sq_sqrt (div_nonneg hBpos.le hApos.le)
  have hrhs_eq : ENNReal.ofReal (c ^ 2) * A + B = 2 * B := by
    have hA_eq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hUtop).symm
    conv_lhs => rw [hA_eq]
    rw [← ENNReal.ofReal_mul (by positivity), hc2, div_mul_cancel₀ _ hApos.ne',
      ENNReal.ofReal_toReal hfin, two_mul]
  rw [hrhs_eq] at hint
  have hI_fin : ∫⁻ t in U, f t ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by positivity)] at hint
    exact absurd (top_le_iff.mp hint) (ENNReal.mul_ne_top (by norm_num) hfin)
  have hreal_ineq : 2 * c * (∫⁻ t in U, f t).toReal ≤ 2 * B.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hsq_real : (∫⁻ t in U, f t).toReal ^ 2 ≤ A.toReal * B.toReal := by
    have h1 : c * (∫⁻ t in U, f t).toReal ≤ B.toReal := by linarith
    have h2 : c ^ 2 * (∫⁻ t in U, f t).toReal ^ 2 ≤ B.toReal ^ 2 := by
      have hnn : 0 ≤ c * (∫⁻ t in U, f t).toReal := mul_nonneg hcpos.le ENNReal.toReal_nonneg
      nlinarith
    rw [hc2] at h2
    have h3 : B.toReal * (∫⁻ t in U, f t).toReal ^ 2 ≤ B.toReal ^ 2 * A.toReal := by
      have hmul := mul_le_mul_of_nonneg_right h2 hApos.le
      have hsimp : B.toReal / A.toReal * (∫⁻ t in U, f t).toReal ^ 2 * A.toReal =
          B.toReal * (∫⁻ t in U, f t).toReal ^ 2 := by
        field_simp [hApos.ne']
      linarith
    nlinarith
  rw [← ENNReal.ofReal_toReal hI_fin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal hUtop, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Tail bound for the 1D Gaussian kernel: if `0 < ε ≤ δ / 3`, then
`∫⁻ u in Ioo (-δ) δ, gaussKernel ε u ≥ 1 / 2`. -/
lemma half_le_setLIntegral_gaussKernel_Ioo {ε δ : ℝ} (hε : 0 < ε) (hδ : 3 * ε ≤ δ) :
    (1 / 2 : ℝ≥0∞) ≤ ∫⁻ u in Ioo (-δ) δ, gaussKernel ε u := by
  have htail : ∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u ≤ 1 / 2 := by
    have hpt : ∀ u ∈ (Ioo (-δ) δ)ᶜ, gaussKernel ε u ≤
        ENNReal.ofReal (Real.exp (-(δ ^ 2) / (4 * ε ^ 2)) * (Real.sqrt (2 * Real.pi) * ε)⁻¹) *
          ENNReal.ofReal (Real.exp (-(4 * ε ^ 2)⁻¹ * (u - 0) ^ 2)) := by
      intro u hu
      have habs : δ ≤ |u| := by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
        rcases hu with h | h
        · exact (le_abs.mpr (Or.inr (by linarith)))
        · exact (le_abs.mpr (Or.inl h))
      have hsq : δ ^ 2 ≤ u ^ 2 := by
        have hδ0 : 0 ≤ δ := by linarith
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hδ0])
      unfold gaussKernel
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (Real.exp (-(δ ^ 2) / (4 * ε ^ 2))), mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hε2 : 0 < 4 * ε ^ 2 := by positivity
      have hrew : -(u ^ 2) / (2 * ε ^ 2) = -(u ^ 2) / (4 * ε ^ 2) + -(4 * ε ^ 2)⁻¹ * (u - 0) ^ 2 := by
        have hε2' : ε ^ 2 ≠ 0 := by positivity
        field_simp [hε2']
        ring
      rw [hrew]
      apply add_le_add_left
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) hε2.le
    calc ∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u
        ≤ ∫⁻ u in (Ioo (-δ) δ)ᶜ,
            ENNReal.ofReal (Real.exp (-(δ ^ 2) / (4 * ε ^ 2)) * (Real.sqrt (2 * Real.pi) * ε)⁻¹) *
              ENNReal.ofReal (Real.exp (-(4 * ε ^ 2)⁻¹ * (u - 0) ^ 2)) :=
          setLIntegral_mono_ae' (measurableSet_Ioo.compl) (ae_of_all _ hpt)
      _ ≤ ∫⁻ u : ℝ,
            ENNReal.ofReal (Real.exp (-(δ ^ 2) / (4 * ε ^ 2)) * (Real.sqrt (2 * Real.pi) * ε)⁻¹) *
              ENNReal.ofReal (Real.exp (-(4 * ε ^ 2)⁻¹ * (u - 0) ^ 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (-(δ ^ 2) / (4 * ε ^ 2)) * (Real.sqrt (2 * Real.pi) * ε)⁻¹) *
            ENNReal.ofReal (Real.sqrt (Real.pi / (4 * ε ^ 2)⁻¹)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq_shift (by positivity) 0]
      _ = ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (4 * ε ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : Real.sqrt (Real.pi / (4 * ε ^ 2)⁻¹) =
              Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * ε) := by
            rw [div_inv_eq_mul, show Real.pi * (4 * ε ^ 2) = 2 * ((2 * Real.pi) * ε ^ 2) by ring,
              Real.sqrt_mul (by norm_num),
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hε.le]
          rw [hsq]
          have hne : Real.sqrt (2 * Real.pi) * ε ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ 1 / 2 := by
          have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          rw [hhalf]
          apply ENNReal.ofReal_le_ofReal
          have h94 : (9 / 4 : ℝ) ≤ δ ^ 2 / (4 * ε ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have hexp_inv : Real.exp (-(δ ^ 2) / (4 * ε ^ 2)) ≤ 4 / 13 := by
            rw [show -(δ ^ 2) / (4 * ε ^ 2) = -(δ ^ 2 / (4 * ε ^ 2)) by ring, Real.exp_neg]
            have hadd : (13 / 4 : ℝ) ≤ Real.exp (δ ^ 2 / (4 * ε ^ 2)) := by
              have h1 := Real.add_one_le_exp (δ ^ 2 / (4 * ε ^ 2))
              linarith
            have h1 := inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 13 / 4) |>.mpr hadd
            linarith
          have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_iff]
            norm_num
          nlinarith [Real.exp_pos (-(δ ^ 2) / (4 * ε ^ 2))]
  have hsum : (∫⁻ u in Ioo (-δ) δ, gaussKernel ε u) +
      (∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u) = 1 := by
    rw [lintegral_add_compl _ measurableSet_Ioo, lintegral_gaussKernel hε]
  have h1 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
  by_contra hlt
  push Not at hlt
  have htail_ne : (∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u) ≠ ⊤ :=
    ne_of_lt (htail.trans_lt (by norm_num))
  have hlt1 : (∫⁻ u in Ioo (-δ) δ, gaussKernel ε u) +
      (∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u) < 1 := by
    calc (∫⁻ u in Ioo (-δ) δ, gaussKernel ε u) +
          (∫⁻ u in (Ioo (-δ) δ)ᶜ, gaussKernel ε u)
        < (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) :=
          ENNReal.add_lt_add_of_lt_of_le htail_ne hlt htail
      _ = 1 := h1
  exact lt_irrefl 1 (hsum ▸ hlt1)

/-- Gaussian-mollified projection density of a measure `ν` on `Fin n → ℝ` along `a`. -/
noncomputable def gaussProjDensity {n : ℕ} (ν : Measure (Fin n → ℝ))
    (a : Fin n → ℝ) (ε t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ, gaussKernel ε (t - ∑ i : Fin n, a i * x i) ∂ν

lemma measurable_gaussProjDensity {n : ℕ} (ν : Measure (Fin n → ℝ)) [SFinite ν] (ε : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => gaussProjDensity ν p.1 ε p.2) := by
  have hm : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
      gaussKernel ε (q.1.2 - ∑ i : Fin n, q.1.1 i * q.2 i)) := by
    unfold gaussKernel; fun_prop
  exact hm.lintegral_prod_right'

lemma measurable_gaussProjDensity_right {n : ℕ} (ν : Measure (Fin n → ℝ)) [SFinite ν]
    (a : Fin n → ℝ) (ε : ℝ) :
    Measurable (gaussProjDensity ν a ε) := by
  have hm : Measurable (fun q : ℝ × (Fin n → ℝ) =>
      gaussKernel ε (q.1 - ∑ i : Fin n, a i * q.2 i)) := by
    unfold gaussKernel; fun_prop
  exact hm.lintegral_prod_right'

/-- Average `L²` norm of the Gaussian-mollified projection over `a ~ N(0, I_n)` is bounded by
`(√(2π))⁻¹ * I₁(ν)`. -/
lemma lintegral_gaussProjDensity_sq_le {n : ℕ} (hn : 0 < n)
    (ν : Measure (Fin n → ℝ)) [SFinite ν] {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ a : Fin n → ℝ, (∫⁻ t : ℝ, (gaussProjDensity ν a ε t) ^ 2)
      ∂(Measure.pi fun _ : Fin n => stdGauss1) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν := by
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => stdGauss1
  have hJ_eq : ∀ a : Fin n → ℝ,
      (∫⁻ t : ℝ, (gaussProjDensity ν a ε t) ^ 2) =
        ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((∑ i : Fin n, a i * (x i - y i)) ^ 2) / (4 * ε ^ 2))) ∂ν ∂ν := by
    intro a
    have hsq : ∀ t : ℝ, (gaussProjDensity ν a ε t) ^ 2 =
        ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          gaussKernel ε (t - ∑ i : Fin n, a i * x i) *
            gaussKernel ε (t - ∑ i : Fin n, a i * y i) ∂ν ∂ν := by
      intro t
      rw [sq]
      have h1 : ∀ x : Fin n → ℝ,
          gaussKernel ε (t - ∑ i : Fin n, a i * x i) * gaussProjDensity ν a ε t =
            ∫⁻ y : Fin n → ℝ, gaussKernel ε (t - ∑ i : Fin n, a i * x i) *
              gaussKernel ε (t - ∑ i : Fin n, a i * y i) ∂ν := by
        intro x
        exact (lintegral_const_mul _ (by unfold gaussKernel; fun_prop)).symm
      calc gaussProjDensity ν a ε t * gaussProjDensity ν a ε t
          = ∫⁻ x : Fin n → ℝ,
              gaussKernel ε (t - ∑ i : Fin n, a i * x i) * gaussProjDensity ν a ε t ∂ν :=
            (lintegral_mul_const _ (by unfold gaussKernel; fun_prop)).symm
        _ = ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
              gaussKernel ε (t - ∑ i : Fin n, a i * x i) *
                gaussKernel ε (t - ∑ i : Fin n, a i * y i) ∂ν ∂ν := by
            simp_rw [h1]
    simp_rw [hsq]
    rw [lintegral_lintegral_swap (by unfold gaussKernel; fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_lintegral_swap (by unfold gaussKernel; fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [lintegral_gaussKernel_mul hε]
    have hdiff : (∑ i : Fin n, a i * x i) - (∑ i : Fin n, a i * y i) =
        ∑ i : Fin n, a i * (x i - y i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
  simp_rw [hJ_eq]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hstep : ∀ x : Fin n → ℝ,
      (∫⁻ a : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((∑ i : Fin n, a i * (x i - y i)) ^ 2) / (4 * ε ^ 2))) ∂ν ∂γ) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν := by
    intro x
    rw [lintegral_lintegral_swap (by fun_prop)]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    by_cases hxy : x - y = 0
    · have hnorm0 : ‖x - y‖ = 0 := by rw [hxy, norm_zero]
      rw [hnorm0, ENNReal.ofReal_zero, ENNReal.inv_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    · calc ∫⁻ a : Fin n → ℝ, ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
              Real.exp (-((∑ i : Fin n, a i * (x i - y i)) ^ 2) / (4 * ε ^ 2))) ∂γ
          ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖x - y‖)⁻¹) :=
            lintegral_gauss_proj_le hn hε hxy
        _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * (ENNReal.ofReal ‖x - y‖)⁻¹ := by
            rw [mul_inv, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hxy)]
  calc ∫⁻ x : Fin n → ℝ, ∫⁻ a : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal ((2 * Real.sqrt Real.pi * ε)⁻¹ *
            Real.exp (-((∑ i : Fin n, a i * (x i - y i)) ^ 2) / (4 * ε ^ 2))) ∂ν ∂γ ∂ν
      ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν :=
        lintegral_mono hstep
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν := by
        rw [lintegral_const_mul _ (by fun_prop)]

/-- **Fourier-Free Gaussian Marstrand Projection**: if a compact set `K ⊆ ℝ` carries an
`s`-Frostman probability measure `μ` (`s > 0`), then there exist `n : ℕ` and `a : Fin n → ℝ`
such that the linear projection `π_a(K^n)` has positive Lebesgue measure. -/
theorem exists_linear_proj_pos_volume_of_frostman
    {K : Set ℝ} (hK : IsCompact K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hfrost : ∀ x : ℝ, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∃ (n : ℕ) (a : Fin n → ℝ),
      0 < volume ((fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) '' (Set.univ.pi fun _ => K)) := by
  set n : ℕ := Nat.floor (1 / s) + 2
  have hn_pos : 0 < n := by omega
  have hns : 1 < (n : ℝ) * s := by
    have h1 : 1 / s < (Nat.floor (1 / s) : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
    have h2 : (1 : ℝ) < ((Nat.floor (1 / s) : ℝ) + 1) * s := (div_lt_iff₀ hs).mp h1
    have h3 : (Nat.floor (1 / s) : ℝ) + 1 ≤ (n : ℝ) := by
      dsimp only [n]; push_cast; linarith
    nlinarith
  set ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => μ
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => stdGauss1
  have hI1_fin : ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν < ⊤ :=
    lintegral_inv_norm_lt_top_of_frostman hC hfrost hns
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal ‖x - y‖)⁻¹ ∂ν ∂ν
  have hM_fin : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI1_fin
  let J : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun ε a => ∫⁻ t : ℝ, (gaussProjDensity ν a ε t) ^ 2
  have hJ_meas : ∀ ε : ℝ, Measurable (J ε) := fun ε =>
    Measurable.lintegral_prod_right' ((measurable_gaussProjDensity ν ε).pow_const 2)
  let eps : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have heps_pos : ∀ m : ℕ, 0 < eps m := fun m => by dsimp [eps]; positivity
  have hfatou :
      ∫⁻ a : Fin n → ℝ, liminf (fun m : ℕ => J (eps m) a) atTop ∂γ ≤ M := by
    calc ∫⁻ a : Fin n → ℝ, liminf (fun m : ℕ => J (eps m) a) atTop ∂γ
        ≤ liminf (fun m : ℕ => ∫⁻ a : Fin n → ℝ, J (eps m) a ∂γ) atTop :=
          lintegral_liminf_le (fun m => hJ_meas (eps m))
      _ ≤ M := liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun m =>
          lintegral_gaussProjDensity_sq_le hn_pos ν (heps_pos m))
  set L : ℝ≥0∞ := M + 1
  have hL_fin : L ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hM_fin, ENNReal.one_lt_top⟩).ne
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one le_add_self
  have hex_a : ∃ a : Fin n → ℝ, liminf (fun m : ℕ => J (eps m) a) atTop < L := by
    by_contra hall
    push Not at hall
    have hge : L ≤ ∫⁻ a : Fin n → ℝ, liminf (fun m : ℕ => J (eps m) a) atTop ∂γ := by
      calc L = ∫⁻ _a : Fin n → ℝ, L ∂γ := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ a : Fin n → ℝ, liminf (fun m : ℕ => J (eps m) a) atTop ∂γ :=
            lintegral_mono hall
    have hML : M + 1 ≤ M := hge.trans hfatou
    have hreal := ENNReal.toReal_mono hM_fin.ne hML
    rw [ENNReal.toReal_add hM_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one] at hreal
    linarith
  rcases hex_a with ⟨a, ha_liminf⟩
  refine ⟨n, a, ?_⟩
  set Kn : Set (Fin n → ℝ) := Set.univ.pi fun _ => K
  set E : Set ℝ := (fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) '' Kn
  have hKn_meas : MeasurableSet Kn :=
    MeasurableSet.univ_pi fun _ => hK.measurableSet
  have hν_Kn : ν Kn = 1 := by
    rw [Measure.pi_pi]
    have hμK1 : μ K = 1 := by
      have := measure_add_measure_compl (μ := μ) hK.measurableSet
      rw [hμK, add_zero, measure_univ] at this
      exact this
    simp [hμK1]
  have hE_comp : IsCompact E := (isCompact_univ_pi fun _ => hK).image (by fun_prop)
  have hopen_lb : ∀ U : Set ℝ, IsOpen U → E ⊆ U → (4 * L)⁻¹ ≤ volume U := by
    intro U hU_open hEU
    obtain ⟨δ, hδ_pos, hthick⟩ := hE_comp.exists_thickening_subset_open hU_open hEU
    have hfreq : ∃ᶠ m : ℕ in atTop, J (eps m) a < L :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) ha_liminf
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / δ)
    obtain ⟨m, hmN, hmJ⟩ := Filter.frequently_atTop.mp hfreq N
    have h3eps : 3 * eps m ≤ δ := by
      dsimp only [eps]
      rw [mul_inv_le_iff₀ (by positivity)]
      have h1 : 3 < δ * (N : ℝ) := by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hN
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
      nlinarith
    have hhalf_int : (1 / 2 : ℝ≥0∞) ≤ ∫⁻ t in U, gaussProjDensity ν a (eps m) t := by
      have hswap : ∫⁻ t in U, gaussProjDensity ν a (eps m) t =
          ∫⁻ x : Fin n → ℝ,
            (∫⁻ t in U, gaussKernel (eps m) (t - ∑ i : Fin n, a i * x i)) ∂ν := by
        dsimp only [gaussProjDensity]
        exact lintegral_lintegral_swap (by unfold gaussKernel; fun_prop)
      rw [hswap]
      have hle_Kn :
          ∫⁻ x in Kn, (∫⁻ t in U, gaussKernel (eps m) (t - ∑ i : Fin n, a i * x i)) ∂ν ≤
            ∫⁻ x : Fin n → ℝ,
              (∫⁻ t in U, gaussKernel (eps m) (t - ∑ i : Fin n, a i * x i)) ∂ν :=
        setLIntegral_le_lintegral _ _
      refine le_trans ?_ hle_Kn
      calc (1 / 2 : ℝ≥0∞)
          = ∫⁻ _x in Kn, (1 / 2 : ℝ≥0∞) ∂ν := by rw [setLIntegral_const, hν_Kn, mul_one]
        _ ≤ ∫⁻ x in Kn, (∫⁻ t in U, gaussKernel (eps m) (t - ∑ i : Fin n, a i * x i)) ∂ν := by
            refine setLIntegral_mono_ae' hKn_meas (ae_of_all _ fun x hx => ?_)
            set p : ℝ := ∑ i : Fin n, a i * x i
            have hpE : p ∈ E := ⟨x, hx, rfl⟩
            have hsub : (fun u : ℝ => u + p) '' Ioo (-δ) δ ⊆ U := by
              rintro t ⟨u, hu, rfl⟩
              apply hthick
              rw [Metric.mem_thickening_iff]
              refine ⟨p, hpE, ?_⟩
              rw [Real.dist_eq, add_sub_cancel_right]
              exact abs_lt.mpr hu
            have hshift :
                ∫⁻ u in Ioo (-δ) δ, gaussKernel (eps m) u =
                  ∫⁻ t in (fun u : ℝ => u + p) '' Ioo (-δ) δ, gaussKernel (eps m) (t - p) := by
              have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) p
              have hemb : MeasurableEmbedding (fun u : ℝ => u + p) :=
                measurableEmbedding_addRight p
              rw [← hmp.setLIntegral_comp_preimage_emb hemb _ ((fun u : ℝ => u + p) '' Ioo (-δ) δ)]
              have hpre : (fun u : ℝ => u + p) ⁻¹' ((fun u : ℝ => u + p) '' Ioo (-δ) δ) =
                  Ioo (-δ) δ :=
                Set.preimage_image_eq _ (add_left_injective p)
              rw [hpre]
              refine setLIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
              simp
            calc (1 / 2 : ℝ≥0∞)
                ≤ ∫⁻ u in Ioo (-δ) δ, gaussKernel (eps m) u :=
                  half_le_setLIntegral_gaussKernel_Ioo (heps_pos m) h3eps
              _ = ∫⁻ t in (fun u : ℝ => u + p) '' Ioo (-δ) δ, gaussKernel (eps m) (t - p) :=
                  hshift
              _ ≤ ∫⁻ t in U, gaussKernel (eps m) (t - p) := lintegral_mono_set hsub
    have hL_set_fin : ∫⁻ t in U, (gaussProjDensity ν a (eps m) t) ^ 2 ≠ ⊤ := by
      have hle : ∫⁻ t in U, (gaussProjDensity ν a (eps m) t) ^ 2 ≤ J (eps m) a :=
        setLIntegral_le_lintegral _ _
      exact ne_of_lt (lt_of_le_of_lt hle (lt_trans hmJ hL_fin.lt_top))
    have hcs := sq_setLIntegral_le_mul_setLIntegral_sq
      (f := gaussProjDensity ν a (eps m))
      (measurable_gaussProjDensity_right ν a (eps m))
      hL_set_fin
    have h4 : (1 / 4 : ℝ≥0∞) ≤ volume U * L := by
      have hsq_half : (1 / 4 : ℝ≥0∞) ≤ (∫⁻ t in U, gaussProjDensity ν a (eps m) t) ^ 2 := by
        have h1 : ((1 / 2 : ℝ≥0∞) ^ 2) = 1 / 4 := by
          rw [sq, one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        rw [← h1]
        exact pow_le_pow_left' hhalf_int 2
      have hJ_le : ∫⁻ t in U, (gaussProjDensity ν a (eps m) t) ^ 2 ≤ L :=
        (setLIntegral_le_lintegral _ _).trans hmJ.le
      exact hsq_half.trans (hcs.trans (mul_le_mul_right hJ_le _))
    have h4L_ne0 : (4 * L) ≠ 0 := mul_ne_zero (by norm_num) hL_pos.ne'
    have h4L_netop : (4 * L) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hL_fin
    rw [ENNReal.inv_le_iff_le_mul (fun _ => h4L_ne0) (fun h => absurd h h4L_netop)]
    have h1 : (1 : ℝ≥0∞) = 4 * (1 / 4 : ℝ≥0∞) := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc (1 : ℝ≥0∞) = 4 * (1 / 4 : ℝ≥0∞) := h1
      _ ≤ 4 * (volume U * L) := mul_le_mul_right h4 4
      _ = 4 * L * volume U := by ring
  by_contra hnotpos
  have hE0 : volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnotpos)
  have hpos_lb : (0 : ℝ≥0∞) < (4 * L)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) hL_fin)
  obtain ⟨U, hEU, hU_open, hU_lt⟩ := E.exists_isOpen_lt_of_lt (4 * L)⁻¹ (hE0 ▸ hpos_lb)
  exact not_lt_of_ge (hopen_lb U hU_open hEU) hU_lt

/- ## Section 4: Cantor-Space Cylinder Content, Capacitability, and Analytic Frostman Measure -/

/-- Cylinder set in Cantor space `ℕ → Bool` determined by a finite binary word `w`. -/
def cyl (w : List Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i (hi : i < w.length), ω i = w[i]}

lemma cyl_nil : cyl [] = Set.univ := by
  ext ω
  simp [cyl]

lemma cyl_isOpen (w : List Bool) : IsOpen (cyl w) := by
  have heq : cyl w = ⋂ i : Fin w.length, {ω : ℕ → Bool | ω i.1 = w[i.1]} := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hcont : Continuous (fun ω : ℕ → Bool => ω i.1) := continuous_apply i.1
  exact isOpen_discrete ({w[i.1]} : Set Bool) |>.preimage hcont

lemma cyl_isClosed (w : List Bool) : IsClosed (cyl w) := by
  have heq : cyl w = ⋂ i : Fin w.length, {ω : ℕ → Bool | ω i.1 = w[i.1]} := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  refine isClosed_iInter fun i => ?_
  exact isClosed_eq (continuous_apply i.1) continuous_const

lemma cyl_isCompact (w : List Bool) : IsCompact (cyl w) :=
  (cyl_isClosed w).isCompact

lemma cyl_subset_of_prefix {u v : List Bool} (h : u <+: v) : cyl v ⊆ cyl u := by
  intro ω hω i hi
  rcases h with ⟨t, rfl⟩
  have hi' : i < (u ++ t).length := Nat.lt_of_lt_of_le hi (by simp)
  have h1 := hω i hi'
  simpa [List.getElem_append_left hi] using h1

lemma cyl_split (w : List Bool) :
    cyl w = cyl (w ++ [false]) ∪ cyl (w ++ [true]) := by
  ext ω
  constructor
  · intro hω
    cases hb : ω w.length
    · left
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < w.length
      · rw [List.getElem_append_left hlt]; exact hω i hlt
      · have heq : i = w.length := by omega
        subst heq
        simp [hb]
    · right
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < w.length
      · rw [List.getElem_append_left hlt]; exact hω i hlt
      · have heq : i = w.length := by omega
        subst heq
        simp [hb]
  · rintro (h | h)
    · exact cyl_subset_of_prefix (List.prefix_append w [false]) h
    · exact cyl_subset_of_prefix (List.prefix_append w [true]) h

lemma cyl_disjoint_children (w : List Bool) :
    Disjoint (cyl (w ++ [false])) (cyl (w ++ [true])) := by
  rw [Set.disjoint_left]
  intro ω h0 h1
  have hlt : w.length < (w ++ [false]).length := by simp
  have hlt' : w.length < (w ++ [true]).length := by simp
  have e0 := h0 w.length hlt
  have e1 := h1 w.length hlt'
  simp at e0 e1
  rw [e0] at e1
  exact Bool.false_ne_true e1

lemma prefix_or_prefix_of_mem_cyl_inter {u v : List Bool} {ω : ℕ → Bool}
    (hu : ω ∈ cyl u) (hv : ω ∈ cyl v) : u <+: v ∨ v <+: u := by
  by_cases hlen : u.length ≤ v.length
  · left
    refine ⟨v.drop u.length, ?_⟩
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu, ← hu i hiu, hv i hi2]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hiu), List.getElem_drop]
      congr 1; omega
  · right
    have hlen' : v.length ≤ u.length := Nat.le_of_not_le hlen
    refine ⟨u.drop v.length, ?_⟩
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hiv : i < v.length
    · rw [List.getElem_append_left hiv, ← hv i hiv, hu i hi2]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hiv), List.getElem_drop]
      congr 1; omega

lemma strict_prefix_child {u v : List Bool} (h : u <+: v) (hne : u ≠ v) :
    u ++ [false] <+: v ∨ u ++ [true] <+: v := by
  rcases h with ⟨t, rfl⟩
  cases t with
  | nil => exact (hne (by simp)).elim
  | cons b t' =>
    cases b
    · left; exact ⟨t', by simp⟩
    · right; exact ⟨t', by simp⟩

lemma isOpen_eq_iUnion_cyl {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    U = ⋃ w : {w : List Bool // cyl w ⊆ U}, cyl w.1 := by
  ext ω
  constructor
  · intro hω
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu, hIsub⟩ := hU ω hω
    set N : ℕ := I.sup id + 1
    let w : List Bool := List.ofFn (fun i : Fin N => ω i.1)
    have hw_sub : cyl w ⊆ U := by
      intro ω' hω'
      apply hIsub
      intro i hi
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hlen : i < w.length := by rw [List.length_ofFn]; exact hiN
      have heq := hω' i hlen
      have hwi : w[i] = ω i := by simp only [w, List.getElem_ofFn]
      rw [heq, hwi]
      exact (hu i hi).2
    refine Set.mem_iUnion.mpr ⟨⟨w, hw_sub⟩, ?_⟩
    intro i hi
    simp only [w, List.getElem_ofFn]
  · rintro h
    rcases Set.mem_iUnion.mp h with ⟨⟨w, hw⟩, hω⟩
    exact hw hω

/-- Binary evaluation map `binEval : (ℕ → Bool) → ℝ`, mapping Cantor space onto `[0, 1]`. -/
noncomputable def binEval (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if ω n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0

lemma summable_two_zpow_neg_succ :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) =
      fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, one_div, inv_pow, mul_comm]
  rw [hrew]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tsum_two_zpow_neg_succ :
    ∑' n : ℕ, (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = 1 := by
  have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) =
      fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, one_div, inv_pow, mul_comm]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma summable_binEval (ω : ℕ → Bool) :
    Summable (fun n : ℕ => if ω n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    summable_two_zpow_neg_succ
  split_ifs
  · exact le_rfl
  · positivity

lemma binEval_continuous : Continuous binEval := by
  refine continuous_tsum (fun n => ?_) summable_two_zpow_neg_succ (fun n ω => ?_)
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool => if b then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0)).comp
      (continuous_apply n)
  · rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp; positivity

lemma binEval_mem_Icc (ω : ℕ → Bool) : binEval ω ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun n => by split_ifs <;> positivity
  · rw [← tsum_two_zpow_neg_succ]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_binEval ω) summable_two_zpow_neg_succ
    split_ifs
    · exact le_rfl
    · positivity

/-- Binary prefix value `binPrefix w = ∑_{i < |w|} w[i] * 2^{-(i+1)}`. -/
noncomputable def binPrefix (w : List Bool) : ℝ :=
  ∑ i : Fin w.length, if w[i.1] then (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) else 0

/-- Integer index `binNat w ∈ [0, 2^|w|)` with `binPrefix w = binNat w * 2^(-|w|)`. -/
def binNat (w : List Bool) : ℕ :=
  ∑ i : Fin w.length, if w[i.1] then 2 ^ (w.length - 1 - i.1) else 0

lemma binPrefix_eq_binNat (w : List Bool) :
    binPrefix w = (binNat w : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ)) := by
  unfold binPrefix binNat
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
    congr 1
    have hi : i.1 < w.length := i.2
    omega
  · simp

lemma binNat_injective_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (hnat : binNat u = binNat v) : u = v := by
  have hbit : ∀ k : ℕ, ∀ (a b : List Bool), a.length = k → b.length = k →
      binNat a = binNat b → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _
      rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
    | succ k ih =>
      intro a b ha hb heq
      cases a with
      | nil => simp at ha
      | cons ba ta =>
        cases b with
        | nil => simp at hb
        | cons bb tb =>
          have hta : ta.length = k := by simpa using ha
          have htb : tb.length = k := by simpa using hb
          have hsplit : ∀ (hd : Bool) (tl : List Bool),
              binNat (hd :: tl) = (if hd then 2 ^ tl.length else 0) + binNat tl := by
            intro hd tl
            unfold binNat
            change (∑ i : Fin (tl.length + 1),
              if (hd :: tl)[i.1] then 2 ^ (tl.length + 1 - 1 - i.1) else 0) = _
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
              Nat.add_sub_cancel, Nat.sub_zero]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have : tl.length - (i.1 + 1) = tl.length - 1 - i.1 := by omega
            rw [this]
          have hbound : ∀ (tl : List Bool), binNat tl < 2 ^ tl.length := by
            intro tl
            induction tl with
            | nil => simp [binNat]
            | cons x xs ihx =>
              rw [hsplit]
              split_ifs
              · simp only [List.length_cons, pow_succ]; omega
              · simp only [List.length_cons, pow_succ]; omega
          rw [hsplit, hsplit, hta, htb] at heq
          have hlt_a := hbound ta; rw [hta] at hlt_a
          have hlt_b := hbound tb; rw [htb] at hlt_b
          have hhd : ba = bb := by
            cases ba <;> cases bb
            · rfl
            · simp at heq; omega
            · simp at heq; omega
            · rfl
          subst hhd
          have htl : binNat ta = binNat tb := by omega
          rw [ih ta tb hta htb htl]
  exact hbit u.length u v rfl hlen.symm hnat

lemma binEval_mem_Icc_of_mem_cyl {w : List Bool} {ω : ℕ → Bool} (hω : ω ∈ cyl w) :
    binEval ω ∈ Icc (binPrefix w) (binPrefix w + (2 : ℝ) ^ (-(w.length : ℤ))) := by
  let f : ℕ → ℝ := fun n => if ω n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0
  have hsum_f : Summable f := summable_binEval ω
  have hsplit : binEval ω = (∑ i ∈ Finset.range w.length, f i) +
      ∑' n : ℕ, f (n + w.length) := by
    unfold binEval
    exact (hsum_f.sum_add_tsum_nat_add w.length).symm
  have hpref : ∑ i ∈ Finset.range w.length, f i = binPrefix w := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold binPrefix
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, hω i.1 i.2]
  have htail_ge : 0 ≤ ∑' n : ℕ, f (n + w.length) :=
    tsum_nonneg fun n => by dsimp [f]; split_ifs <;> positivity
  have htail_le : ∑' n : ℕ, f (n + w.length) ≤ (2 : ℝ) ^ (-(w.length : ℤ)) := by
    have hmaj : Summable (fun n : ℕ => (2 : ℝ) ^ (-((n + w.length + 1 : ℕ) : ℤ))) :=
      summable_two_zpow_neg_succ.comp_injective (add_left_injective w.length)
    have htsum_maj : ∑' n : ℕ, (2 : ℝ) ^ (-((n + w.length + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(w.length : ℤ)) := by
      have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n + w.length + 1 : ℕ) : ℤ))) =
          fun n : ℕ => (2 : ℝ) ^ (-(w.length : ℤ)) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        ext n
        rw [← zpow_add₀ (by norm_num)]
        congr 1; omega
      rw [hrew, tsum_mul_left, tsum_two_zpow_neg_succ, mul_one]
    rw [← htsum_maj]
    refine Summable.tsum_le_tsum (fun n => ?_) (hsum_f.comp_injective (add_left_injective w.length)) hmaj
    dsimp [f]
    split_ifs
    · exact le_rfl
    · positivity
  rw [hsplit, hpref]
  exact ⟨by linarith, by linarith⟩

lemma ediam_binEval_cyl_le (w : List Bool) :
    Metric.ediam (binEval '' cyl w) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ))) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
  rcases hx with ⟨ω₁, hω₁, rfl⟩
  rcases hy with ⟨ω₂, hω₂, rfl⟩
  have h1 := binEval_mem_Icc_of_mem_cyl hω₁
  have h2 := binEval_mem_Icc_of_mem_cyl hω₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma binEval_surj_Icc : ∀ x ∈ Icc (0 : ℝ) 1, ∃ ω : ℕ → Bool, binEval ω = x := by
  intro x hx
  by_cases hx1 : x = 1
  · refine ⟨fun _ => true, ?_⟩
    rw [hx1]
    simpa [binEval] using tsum_two_zpow_neg_succ
  · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    let ω : ℕ → Bool := fun n => decide (Nat.floor (x * (2 : ℝ) ^ (n + 1)) % 2 = 1)
    refine ⟨ω, ?_⟩
    have hpartial : ∀ k : ℕ,
        (∑ i ∈ Finset.range k, if ω i then (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0) =
          ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k
      induction k with
      | zero =>
        simp [Nat.floor_eq_zero.mpr hxlt]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        set a : ℕ := Nat.floor (x * (2 : ℝ) ^ k)
        set b : ℕ := Nat.floor (x * (2 : ℝ) ^ (k + 1))
        have hrel : b = 2 * a + b % 2 := by
          have ha_le : (a : ℝ) ≤ x * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg hx.1 (by positivity))
          have ha_lt : x * (2 : ℝ) ^ k < (a : ℝ) + 1 := Nat.lt_floor_add_one _
          have hb_le : (b : ℝ) ≤ x * (2 : ℝ) ^ (k + 1) :=
            Nat.floor_le (mul_nonneg hx.1 (by positivity))
          have hb_lt : x * (2 : ℝ) ^ (k + 1) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
          have hpow : x * (2 : ℝ) ^ (k + 1) = 2 * (x * (2 : ℝ) ^ k) := by
            rw [pow_succ]; ring
          have h2a_le : 2 * a ≤ b := by
            have : ((2 * a : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ (k + 1) := by
              push_cast; linarith
            exact Nat.le_floor this
          have hb_lt2 : b < 2 * a + 2 := by
            have : (b : ℝ) < ((2 * a + 2 : ℕ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          omega
        have hbit_val : (if ω k then (1 : ℝ) else 0) = ((b % 2 : ℕ) : ℝ) := by
          dsimp only [ω]
          have hmod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
          rcases hmod with h0 | h1
          · simp [b, h0]
          · simp [b, h1]
        have hterm : (if ω k then (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) else 0) =
            ((b % 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [← hbit_val]
          split_ifs <;> simp
        rw [hterm]
        conv_rhs => rw [hrel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul]
        congr 1
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
          calc (2 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
              = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by simp
            _ = (2 : ℝ) ^ ((1 : ℤ) + -((k + 1 : ℕ) : ℤ)) := (zpow_add₀ (by norm_num) _ _).symm
            _ = (2 : ℝ) ^ (-(k : ℤ)) := by congr 1; omega
        calc (a : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
            = (a : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by rw [h2pow]
          _ = 2 * (a : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by ring
    have htend1 : Tendsto (fun k : ℕ =>
        ∑ i ∈ Finset.range k, if ω i then (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0)
        atTop (𝓝 (binEval ω)) :=
      (summable_binEval ω).hasSum.tendsto_sum_nat
    have htend2 : Tendsto (fun k : ℕ =>
        ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
        atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow_lim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_lim ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hle : ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ k :=
        Nat.floor_le (mul_nonneg hx.1 (by positivity))
      have hlt : x * (2 : ℝ) ^ k < ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have hmul_inv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
        simp
      have hdiff_nn : 0 ≤ x - ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        have := mul_le_mul_of_nonneg_right hle hpos2.le
        rw [mul_assoc, hmul_inv, mul_one] at this
        linarith
      have hdiff_lt : x - ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) <
          (2 : ℝ) ^ (-(k : ℤ)) := by
        have := mul_lt_mul_of_pos_right hlt hpos2
        rw [mul_assoc, hmul_inv, mul_one, add_mul, one_mul] at this
        linarith
      have hbound : (2 : ℝ) ^ (-(k : ℤ)) < ε := by
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using h1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff_nn]
      exact hdiff_lt.trans hbound
    have htend1' : Tendsto (fun k : ℕ =>
        ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
        atTop (𝓝 (binEval ω)) := by
      have hfun : (fun k : ℕ =>
          ∑ i ∈ Finset.range k, if ω i then (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0) =
          fun k : ℕ => ((Nat.floor (x * (2 : ℝ) ^ k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) :=
        funext hpartial
      rwa [hfun] at htend1
    exact tendsto_nhds_unique htend1' htend2

/-- Cylinder weight for `s`-dimensional content on `ℕ → Bool`. -/
noncomputable def cylWeight (s : ℝ) : Option (List Bool) → ℝ≥0∞
  | none => 0
  | some w => ENNReal.ofReal ((2 : ℝ) ^ (-s * (w.length : ℝ)))

/-- Cylinder set for `Option (List Bool)`. -/
def cylOpt : Option (List Bool) → Set (ℕ → Bool)
  | none => ∅
  | some w => cyl w

/-- Dyadic cylinder `s`-content on `ℕ → Bool`. -/
noncomputable def cylContent (s : ℝ) (E : Set (ℕ → Bool)) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (List Bool)) (_ : E ⊆ ⋃ j, cylOpt (u j)), ∑' j, cylWeight s (u j)

lemma cylWeight_pos {s : ℝ} (w : List Bool) : 0 < cylWeight s (some w) :=
  ENNReal.ofReal_pos.mpr (by positivity)

lemma cylWeight_ne_top {s : ℝ} (w : List Bool) : cylWeight s (some w) ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma cylWeight_mono_prefix {s : ℝ} (hs : 0 < s) {u v : List Bool} (h : u <+: v) :
    cylWeight s (some v) ≤ cylWeight s (some u) := by
  unfold cylWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hlen : (u.length : ℝ) ≤ (v.length : ℝ) := Nat.cast_le.mpr h.length_le
  nlinarith

lemma cylContent_empty (s : ℝ) : cylContent s ∅ = 0 := by
  apply le_antisymm _ (by simp)
  have hcov : (∅ : Set (ℕ → Bool)) ⊆ ⋃ _j : ℕ, cylOpt none := by simp
  refine iInf₂_le_of_le (fun _ => none) hcov ?_
  simp [cylWeight]

lemma cylContent_mono {s : ℝ} {E F : Set (ℕ → Bool)} (h : E ⊆ F) :
    cylContent s E ≤ cylContent s F := by
  refine le_iInf₂ fun u hu => ?_
  exact iInf₂_le u (h.trans hu)

lemma cylContent_cyl_le (s : ℝ) (w : List Bool) :
    cylContent s (cyl w) ≤ cylWeight s (some w) := by
  let u : ℕ → Option (List Bool) := fun j => if j = 0 then some w else none
  have hcov : cyl w ⊆ ⋃ j, cylOpt (u j) := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨0, by simpa [u, cylOpt] using hω⟩
  refine iInf₂_le_of_le u hcov ?_
  have htsum : ∑' j : ℕ, cylWeight s (u j) = cylWeight s (some w) := by
    rw [tsum_eq_single 0]
    · simp [u]
    · intro j hj; simp [u, hj, cylWeight]
  exact htsum.le

lemma cylContent_le_one (s : ℝ) (E : Set (ℕ → Bool)) : cylContent s E ≤ 1 := by
  calc cylContent s E ≤ cylContent s (cyl []) := cylContent_mono (by rw [cyl_nil]; exact subset_univ E)
    _ ≤ cylWeight s (some []) := cylContent_cyl_le s []
    _ = 1 := by simp [cylWeight]

lemma cylContent_iUnion_le (s : ℝ) (E : ℕ → Set (ℕ → Bool)) :
    cylContent s (⋃ n, E n) ≤ ∑' n, cylContent s (E n) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ htop
  have hfin : ∀ n, cylContent s (E n) < ⊤ := fun n =>
    (cylContent_le_one s (E n)).trans_lt ENNReal.one_lt_top
  have hex : ∀ n : ℕ, ∃ u : ℕ → Option (List Bool),
      E n ⊆ ⋃ j, cylOpt (u j) ∧
        ∑' j, cylWeight s (u j) ≤ cylContent s (E n) + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      refine ENNReal.mul_pos (ENNReal.coe_pos.mpr hδ).ne' ?_
      exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
    have hlt : cylContent s (E n) < cylContent s (E n) + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      ENNReal.lt_add_right (hfin n).ne hpos.ne'
    unfold cylContent at hlt
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨u, hu⟩
    rw [iInf_lt_iff] at hu
    rcases hu with ⟨hu_cov, hsum⟩
    exact ⟨u, hu_cov, hsum.le⟩
  choose u hu_cov hu_sum using hex
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let v : ℕ → Option (List Bool) := fun k => u (e k).1 (e k).2
  have hv_cov : (⋃ n, E n) ⊆ ⋃ k, cylOpt (v k) := by
    intro ω hω
    rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp (hu_cov n hn) with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨e.symm (n, j), ?_⟩
    simpa [v] using hj
  have htsum_v : ∑' k, cylWeight s (v k) = ∑' n, ∑' j, cylWeight s (u n j) := by
    calc ∑' k, cylWeight s (v k)
        = ∑' p : ℕ × ℕ, cylWeight s (u p.1 p.2) := e.tsum_eq (fun p : ℕ × ℕ => cylWeight s (u p.1 p.2))
      _ = ∑' n, ∑' j, cylWeight s (u n j) :=
        ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => cylWeight s (u p.1 p.2))
  have hgeom : ∑' n : ℕ, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (δ : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_left]
    have hpow : (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) =
        fun n : ℕ => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
      ext n; rw [pow_succ']
    rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h12 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
      simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
    rw [h12, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  refine iInf₂_le_of_le v hv_cov ?_
  rw [htsum_v]
  calc ∑' n, ∑' j, cylWeight s (u n j)
      ≤ ∑' n, (cylContent s (E n) + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) :=
        ENNReal.tsum_le_tsum hu_sum
    _ = (∑' n, cylContent s (E n)) + ∑' n, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
        ENNReal.tsum_add
    _ = (∑' n, cylContent s (E n)) + (δ : ℝ≥0∞) := by rw [hgeom]

lemma cylContent_union_le (s : ℝ) (E F : Set (ℕ → Bool)) :
    cylContent s (E ∪ F) ≤ cylContent s E + cylContent s F := by
  let G : ℕ → Set (ℕ → Bool) := fun n => if n = 0 then E else if n = 1 then F else ∅
  have hU : E ∪ F = ⋃ n, G n := by
    ext ω
    constructor
    · rintro (h | h)
      · exact Set.mem_iUnion.mpr ⟨0, h⟩
      · exact Set.mem_iUnion.mpr ⟨1, h⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl hn
      · exact Or.inr hn
      · exact (Set.notMem_empty _ hn).elim
  rw [hU]
  refine (cylContent_iUnion_le s G).trans ?_
  have htsum : ∑' n, cylContent s (G n) = cylContent s E + cylContent s F := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [G]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [G, hn.1, hn.2, cylContent_empty]
  exact htsum.le

/-- Positive `s`-Hausdorff measure of `binEval '' E` implies positive cylinder `s`-content `cylContent s E`. -/
lemma cylContent_pos_of_hausdorffMeasure_pos {s : ℝ} (hs : 0 < s) {E : Set (ℕ → Bool)}
    (hpos : 0 < μH[s] (binEval '' E)) : 0 < cylContent s E := by
  by_contra h0
  have hzero : cylContent s E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hμ0 : μH[s] (binEval '' E) = 0 := by
    rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr => ?_
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    rw [zero_add]
    set η : ℝ≥0∞ := min (δ : ℝ≥0∞) (min 1 (r ^ s))
    have hη_pos : 0 < η := by
      refine lt_min (ENNReal.coe_pos.mpr hδ) (lt_min zero_lt_one ?_)
      exact ENNReal.rpow_pos_of_nonneg hr hs.le
    have hlt : cylContent s E < η := hzero ▸ hη_pos
    unfold cylContent at hlt
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨u, hu⟩
    rw [iInf_lt_iff] at hu
    rcases hu with ⟨hu_cov, hu_sum⟩
    let t : ℕ → Set ℝ := fun j => binEval '' cylOpt (u j)
    have ht_cov : binEval '' E ⊆ ⋃ j, t j := by
      rintro y ⟨ω, hω, rfl⟩
      rcases Set.mem_iUnion.mp (hu_cov hω) with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, ω, hj, rfl⟩
    have ht_diam : ∀ j, Metric.ediam (t j) ≤ r := by
      intro j
      cases hj : u j with
      | none =>
        simp [t, hj, cylOpt]
      | some w =>
        have hw_le : cylWeight s (some w) ≤ r ^ s := by
          calc cylWeight s (some w) = cylWeight s (u j) := by rw [hj]
            _ ≤ ∑' k, cylWeight s (u k) := ENNReal.le_tsum (f := fun k => cylWeight s (u k)) j
            _ ≤ η := hu_sum.le
            _ ≤ r ^ s := (min_le_right _ _).trans (min_le_right _ _)
        have hd_le : Metric.ediam (t j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ))) := by
          simpa [t, hj, cylOpt] using ediam_binEval_cyl_le w
        have hpow_eq : (ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ)))) ^ s = cylWeight s (some w) := by
          dsimp only [cylWeight]
          rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
          congr 1
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast; ring
        have hpow_le : (Metric.ediam (t j)) ^ s ≤ r ^ s := by
          calc (Metric.ediam (t j)) ^ s
              ≤ (ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ)))) ^ s :=
                ENNReal.rpow_le_rpow hd_le hs.le
            _ = cylWeight s (some w) := hpow_eq
            _ ≤ r ^ s := hw_le
        exact (ENNReal.rpow_le_rpow_iff hs).mp hpow_le
    refine iInf_le_of_le t (iInf_le_of_le ht_cov (iInf_le_of_le ht_diam ?_))
    calc ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ s
        ≤ ∑' j, cylWeight s (u j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          cases hj : u j with
          | none =>
            have hempty : t j = ∅ := by simp [t, hj, cylOpt]
            simp [hempty]
          | some w =>
            refine iSup_le fun _ => ?_
            have hd_le : Metric.ediam (t j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ))) := by
              simpa [t, hj, cylOpt] using ediam_binEval_cyl_le w
            have hpow_eq : (ENNReal.ofReal ((2 : ℝ) ^ (-(w.length : ℤ)))) ^ s =
                cylWeight s (some w) := by
              dsimp only [cylWeight]
              rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
              congr 1
              rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
              congr 1
              push_cast; ring
            exact (ENNReal.rpow_le_rpow hd_le hs.le).trans_eq hpow_eq
      _ ≤ η := hu_sum.le
      _ ≤ (δ : ℝ≥0∞) := min_le_left _ _
  exact hpos.ne' hμ0

/-- **Exact Dyadic Bellman Identity**: for EVERY set `E ⊆ ℕ → Bool` and word `v : List Bool`,
`cylContent s (E ∩ cyl v) = min (cylWeight s (some v)) (cylContent s (E ∩ cyl (v ++ [false])) + cylContent s (E ∩ cyl (v ++ [true])))`. -/
lemma cylContent_inter_cyl {s : ℝ} (hs : 0 < s) (E : Set (ℕ → Bool)) (v : List Bool) :
    cylContent s (E ∩ cyl v) =
      min (cylWeight s (some v))
        (cylContent s (E ∩ cyl (v ++ [false])) + cylContent s (E ∩ cyl (v ++ [true]))) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (cylContent_mono Set.inter_subset_right).trans (cylContent_cyl_le s v)
    · have hsplit : E ∩ cyl v = (E ∩ cyl (v ++ [false])) ∪ (E ∩ cyl (v ++ [true])) := by
        rw [cyl_split v, Set.inter_union_distrib_left]
      rw [hsplit]
      exact cylContent_union_le s _ _
  · refine le_iInf₂ fun u hu => ?_
    by_cases hanc : ∃ j : ℕ, ∃ w : List Bool, u j = some w ∧ w <+: v
    · rcases hanc with ⟨j, w, hj, hwv⟩
      calc min (cylWeight s (some v))
              (cylContent s (E ∩ cyl (v ++ [false])) + cylContent s (E ∩ cyl (v ++ [true])))
          ≤ cylWeight s (some v) := min_le_left _ _
        _ ≤ cylWeight s (some w) := cylWeight_mono_prefix hs hwv
        _ = cylWeight s (u j) := by rw [hj]
        _ ≤ ∑' k, cylWeight s (u k) := ENNReal.le_tsum (f := fun k => cylWeight s (u k)) j
    · push Not at hanc
      let u0 : ℕ → Option (List Bool) := fun j =>
        match u j with
        | none => none
        | some w => if v ++ [false] <+: w then some w else none
      let u1 : ℕ → Option (List Bool) := fun j =>
        match u j with
        | none => none
        | some w => if v ++ [true] <+: w then some w else none
      have hcov0 : E ∩ cyl (v ++ [false]) ⊆ ⋃ j, cylOpt (u0 j) := by
        rintro ω ⟨hωE, hω0⟩
        have hωv : ω ∈ cyl v := cyl_subset_of_prefix (List.prefix_append v [false]) hω0
        rcases Set.mem_iUnion.mp (hu ⟨hωE, hωv⟩) with ⟨j, hj⟩
        cases hxj : u j with
        | none => simp [hxj, cylOpt] at hj
        | some w =>
          have hωw : ω ∈ cyl w := by simpa [hxj, cylOpt] using hj
          rcases prefix_or_prefix_of_mem_cyl_inter hωw hωv with hwv | hvw
          · exact (hanc j w hxj hwv).elim
          · have hne : v ≠ w := fun heq => hanc j w hxj (heq ▸ List.prefix_refl v)
            rcases strict_prefix_child hvw hne with h0 | h1
            · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
              simpa [u0, hxj, h0, cylOpt] using hωw
            · exfalso
              have hω1 : ω ∈ cyl (v ++ [true]) := cyl_subset_of_prefix h1 hωw
              exact Set.disjoint_left.mp (cyl_disjoint_children v) hω0 hω1
      have hcov1 : E ∩ cyl (v ++ [true]) ⊆ ⋃ j, cylOpt (u1 j) := by
        rintro ω ⟨hωE, hω1⟩
        have hωv : ω ∈ cyl v := cyl_subset_of_prefix (List.prefix_append v [true]) hω1
        rcases Set.mem_iUnion.mp (hu ⟨hωE, hωv⟩) with ⟨j, hj⟩
        cases hxj : u j with
        | none => simp [hxj, cylOpt] at hj
        | some w =>
          have hωw : ω ∈ cyl w := by simpa [hxj, cylOpt] using hj
          rcases prefix_or_prefix_of_mem_cyl_inter hωw hωv with hwv | hvw
          · exact (hanc j w hxj hwv).elim
          · have hne : v ≠ w := fun heq => hanc j w hxj (heq ▸ List.prefix_refl v)
            rcases strict_prefix_child hvw hne with h0 | h1
            · exfalso
              have hω0 : ω ∈ cyl (v ++ [false]) := cyl_subset_of_prefix h0 hωw
              exact Set.disjoint_left.mp (cyl_disjoint_children v) hω0 hω1
            · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
              simpa [u1, hxj, h1, cylOpt] using hωw
      have hpt : ∀ j, cylWeight s (u0 j) + cylWeight s (u1 j) ≤ cylWeight s (u j) := by
        intro j
        cases hxj : u j with
        | none => simp [u0, u1, hxj, cylWeight]
        | some w =>
          dsimp only [u0, u1]
          rw [hxj]
          by_cases h0 : v ++ [false] <+: w
          · have hnot1 : ¬ (v ++ [true] <+: w) := by
              intro h1
              rcases h0 with ⟨t0, ht0⟩
              rcases h1 with ⟨t1, ht1⟩
              have heq := ht0.trans ht1.symm
              have hlen : v.length < (v ++ [false] ++ t0).length := by simp
              have hget := congrArg (fun l : List Bool => l[v.length]?) heq
              simp [List.append_assoc] at hget
            simp [h0, hnot1, cylWeight]
          · by_cases h1 : v ++ [true] <+: w
            · simp [h0, h1, cylWeight]
            · simp [h0, h1, cylWeight]
      calc min (cylWeight s (some v))
              (cylContent s (E ∩ cyl (v ++ [false])) + cylContent s (E ∩ cyl (v ++ [true])))
          ≤ cylContent s (E ∩ cyl (v ++ [false])) + cylContent s (E ∩ cyl (v ++ [true])) :=
            min_le_right _ _
        _ ≤ (∑' j, cylWeight s (u0 j)) + (∑' j, cylWeight s (u1 j)) :=
            add_le_add (iInf₂_le u0 hcov0) (iInf₂_le u1 hcov1)
        _ = ∑' j, (cylWeight s (u0 j) + cylWeight s (u1 j)) := ENNReal.tsum_add.symm
        _ ≤ ∑' j, cylWeight s (u j) := ENNReal.tsum_le_tsum hpt

/-- **Upward Continuity of Dyadic Cylinder Content** (Rogers Thm 47 / Davies 1956):
for any increasing sequence `E : ℕ → Set (ℕ → Bool)`,
`cylContent s (⋃ n, E n) = ⨆ n, cylContent s (E n)`. -/
theorem cylContent_iUnion_of_monotone {s : ℝ} (hs : 0 < s) {E : ℕ → Set (ℕ → Bool)}
    (hmono : Monotone E) :
    cylContent s (⋃ n, E n) = ⨆ n, cylContent s (E n) := by
  apply le_antisymm _ (iSup_le fun n => cylContent_mono (Set.subset_iUnion E n))
  let g : List Bool → ℝ≥0∞ := fun w => ⨆ n, cylContent s (E n ∩ cyl w)
  have hg_nil : g [] = ⨆ n, cylContent s (E n) := by
    simp [g, cyl_nil]
  have hg_bellman : ∀ v : List Bool,
      g v = min (cylWeight s (some v)) (g (v ++ [false]) + g (v ++ [true])) := by
    intro v
    apply le_antisymm
    · refine iSup_le fun n => ?_
      rw [cylContent_inter_cyl hs (E n) v]
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans
        (add_le_add (le_iSup (fun m => cylContent s (E m ∩ cyl (v ++ [false]))) n)
          (le_iSup (fun m => cylContent s (E m ∩ cyl (v ++ [true]))) n))
    · by_contra hlt
      push Not at hlt
      have h1 : g v < cylWeight s (some v) := lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : g v < g (v ++ [false]) + g (v ++ [true]) := lt_of_lt_of_le hlt (min_le_right _ _)
      have hlt_sup : g v < ⨆ n, (cylContent s (E n ∩ cyl (v ++ [false])) +
          cylContent s (E n ∩ cyl (v ++ [true]))) := by
        refine lt_of_lt_of_le h2 ?_
        rw [ENNReal.iSup_add]
        refine iSup_le fun n0 => ?_
        rw [ENNReal.add_iSup]
        refine iSup_le fun n1 => ?_
        have hle0 : cylContent s (E n0 ∩ cyl (v ++ [false])) ≤
            cylContent s (E (max n0 n1) ∩ cyl (v ++ [false])) :=
          cylContent_mono (Set.inter_subset_inter_left _ (hmono (le_max_left n0 n1)))
        have hle1 : cylContent s (E n1 ∩ cyl (v ++ [true])) ≤
            cylContent s (E (max n0 n1) ∩ cyl (v ++ [true])) :=
          cylContent_mono (Set.inter_subset_inter_left _ (hmono (le_max_right n0 n1)))
        exact (add_le_add hle0 hle1).trans
          (le_iSup (fun m => cylContent s (E m ∩ cyl (v ++ [false])) +
            cylContent s (E m ∩ cyl (v ++ [true]))) (max n0 n1))
      rcases lt_iSup_iff.mp hlt_sup with ⟨n, hn⟩
      have hgn : cylContent s (E n ∩ cyl v) ≤ g v :=
        le_iSup (fun m => cylContent s (E m ∩ cyl v)) n
      rw [cylContent_inter_cyl hs (E n) v] at hgn
      exact not_lt_of_ge hgn (lt_min h1 hn)
  -- For every `θ < 1`, prove `θ * cylContent s (⋃ n, E n) ≤ g []`.
  have hθ_bound : ∀ θ : ℝ≥0∞, θ < 1 → θ * cylContent s (⋃ n, E n) ≤ g [] := by
    intro θ hθ
    -- Heavy nodes `H = {v | θ * cylWeight s (some v) ≤ g v}` and minimal heavy nodes `Hmin`.
    let isHeavy : List Bool → Prop := fun v => θ * cylWeight s (some v) ≤ g v
    let isMinHeavy : List Bool → Prop := fun v =>
      isHeavy v ∧ ∀ u : List Bool, u <+: v → u ≠ v → ¬ isHeavy u
    have hnot_heavy_split : ∀ v : List Bool, ¬ isHeavy v →
        g v = g (v ++ [false]) + g (v ++ [true]) := by
      intro v hv
      have hlt : g v < cylWeight s (some v) := by
        have h1 : g v < θ * cylWeight s (some v) := not_le.mp hv
        have h2 : θ * cylWeight s (some v) < 1 * cylWeight s (some v) := by
          simpa [mul_comm] using ENNReal.mul_lt_mul_right (cylWeight_pos v).ne' (cylWeight_ne_top v) hθ
        simpa using h1.trans h2
      have hb := hg_bellman v
      by_cases hle : cylWeight s (some v) ≤ g (v ++ [false]) + g (v ++ [true])
      · rw [min_eq_left hle] at hb
        exact (hlt.ne hb).elim
      · rw [min_eq_right (le_of_not_ge hle)] at hb
        exact hb
    -- By induction on depth `M`, sum of `g v` over `Hmin` of length `≤ M` is `≤ g []`.
    let wordsOfLen : ℕ → Finset (List Bool) := fun m =>
      Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
    have hmem_wordsOfLen : ∀ m w, w ∈ wordsOfLen m ↔ w.length = m := by
      intro m w
      simp only [wordsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, rfl⟩; simp
      · intro hlen
        refine ⟨fun i => w[i.1]'(by omega), ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2; simp
    classical
    let hasPrefixH : List Bool → Prop := fun w => ∃ u, u <+: w ∧ isHeavy u
    let HminLe : ℕ → Finset (List Bool) := fun M =>
      ((Finset.range (M + 1)).biUnion wordsOfLen).filter isMinHeavy
    let OpenAt : ℕ → Finset (List Bool) := fun M =>
      (wordsOfLen M).filter (fun w => ¬ hasPrefixH w)
    have hdepth : ∀ M : ℕ,
        (∑ v ∈ HminLe M, g v) + (∑ u ∈ OpenAt M, g u) = g [] := by
      intro M
      induction M with
      | zero =>
        have hw0 : wordsOfLen 0 = {[]} := by
          ext w; simp [hmem_wordsOfLen]
        by_cases hnil : isHeavy []
        · have hmin : isMinHeavy [] := ⟨hnil, fun u hu hne =>
            (hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu.length_le))).elim⟩
          have hpref : hasPrefixH [] := ⟨[], List.prefix_refl [], hnil⟩
          have h1 : HminLe 0 = {[]} := by
            ext w
            simp only [HminLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨m, hm, hwm⟩, _⟩
              have hm0 : m = 0 := by omega
              subst hm0
              rw [hw0, Finset.mem_singleton] at hwm
              exact hwm
            · rintro rfl
              exact ⟨⟨0, Nat.zero_lt_one, by rw [hw0]; simp⟩, hmin⟩
          have h2 : OpenAt 0 = ∅ := by
            ext w
            simp only [OpenAt, hw0, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and, not_not]
            rintro rfl
            exact hpref
          rw [h1, h2]; simp
        · have hnotmin : ¬ isMinHeavy [] := fun h => hnil h.1
          have hnotpref : ¬ hasPrefixH [] := by
            rintro ⟨u, hu, hhu⟩
            have : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu.length_le)
            exact hnil (this ▸ hhu)
          have h1 : HminLe 0 = ∅ := by
            ext w
            simp only [HminLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨m, hm, hwm⟩, hwmin⟩
            have hm0 : m = 0 := by omega
            subst hm0
            rw [hw0, Finset.mem_singleton] at hwm
            subst hwm
            exact hnotmin hwmin
          have h2 : OpenAt 0 = {[]} := by
            ext w
            simp only [OpenAt, hw0, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hnotpref⟩⟩
          rw [h1, h2]; simp
      | succ M ih =>
        rw [← ih]
        -- Partition `HminLe (M + 1)` into `HminLe M` and minimal heavy words of length `M + 1`.
        have hdisj_H : Disjoint (HminLe M) ((wordsOfLen (M + 1)).filter isMinHeavy) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [HminLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hw1
          simp only [Finset.mem_filter] at hw2
          rcases hw1.1 with ⟨m, hm, hwm⟩
          rw [hmem_wordsOfLen] at hwm
          have hwm2 := (hmem_wordsOfLen (M + 1) w).mp hw2.1
          omega
        have hH_succ : HminLe (M + 1) = HminLe M ∪ (wordsOfLen (M + 1)).filter isMinHeavy := by
          ext w
          simp only [HminLe, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_range, Finset.range_add_one, Finset.mem_insert]
          constructor
          · rintro ⟨⟨m, hm | hm, hwm⟩, hmin⟩
            · right; exact ⟨hm ▸ hwm, hmin⟩
            · left; exact ⟨⟨m, hm, hwm⟩, hmin⟩
          · rintro (⟨⟨m, hm, hwm⟩, hmin⟩ | ⟨hwm, hmin⟩)
            · exact ⟨⟨m, Or.inr hm, hwm⟩, hmin⟩
            · exact ⟨⟨M + 1, Or.inl rfl, hwm⟩, hmin⟩
        rw [hH_succ, Finset.sum_union hdisj_H, add_assoc]
        congr 1
        -- Expand `∑ u ∈ OpenAt M, g u = ∑ u ∈ OpenAt M, (g (u ++ [false]) + g (u ++ [true]))`.
        have hexp : ∑ u ∈ OpenAt M, g u =
            ∑ u ∈ OpenAt M, (g (u ++ [false]) + g (u ++ [true])) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hnotp : ¬ hasPrefixH u := (Finset.mem_filter.mp hu).2
          have hnoth : ¬ isHeavy u := fun hh => hnotp ⟨u, List.prefix_refl u, hh⟩
          exact hnot_heavy_split u hnoth
        -- Show the children of `OpenAt M` are precisely the disjoint union of
        -- `(wordsOfLen (M + 1)).filter isMinHeavy` and `OpenAt (M + 1)`.
        let C0 : Finset (List Bool) := (OpenAt M).image (fun u => u ++ [false])
        let C1 : Finset (List Bool) := (OpenAt M).image (fun u => u ++ [true])
        have hC_disj : Disjoint C0 C1 := by
          rw [Finset.disjoint_left]
          intro w hw0 hw1
          rcases Finset.mem_image.mp hw0 with ⟨u0, _, rfl⟩
          rcases Finset.mem_image.mp hw1 with ⟨u1, _, hEq⟩
          have := congrArg List.getLast? hEq
          simp at this
        have hC_union : C0 ∪ C1 = ((wordsOfLen (M + 1)).filter isMinHeavy) ∪ OpenAt (M + 1) := by
          ext w
          simp only [C0, C1, OpenAt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            hmem_wordsOfLen]
          constructor
          · rintro (⟨u, ⟨hu_len, hu_notp⟩, rfl⟩ | ⟨u, ⟨hu_len, hu_notp⟩, rfl⟩)
            · have hlen : (u ++ [false]).length = M + 1 := by simp [hu_len]
              by_cases hh : isHeavy (u ++ [false])
              · left
                refine ⟨hlen, hh, fun p hp hne hhp => hu_notp ⟨p, ?_, hhp⟩⟩
                rcases hp with ⟨t, ht⟩
                cases t using List.reverseRecOn with
                | nil => exact (hne (by simpa using ht)).elim
                | append_singleton t' b =>
                  have ht' : p ++ t' = u := by
                    have := congrArg List.dropLast ht
                    simpa [List.append_assoc] using this
                  exact ⟨t', ht'⟩
              · right
                refine ⟨hlen, ?_⟩
                rintro ⟨p, hp, hhp⟩
                by_cases hne : p = u ++ [false]
                · exact hh (hne ▸ hhp)
                · rcases hp with ⟨t, ht⟩
                  cases t using List.reverseRecOn with
                  | nil => exact hne (by simpa using ht)
                  | append_singleton t' b =>
                    have ht' : p ++ t' = u := by
                      have := congrArg List.dropLast ht
                      simpa [List.append_assoc] using this
                    exact hu_notp ⟨p, ⟨t', ht'⟩, hhp⟩
            · have hlen : (u ++ [true]).length = M + 1 := by simp [hu_len]
              by_cases hh : isHeavy (u ++ [true])
              · left
                refine ⟨hlen, hh, fun p hp hne hhp => hu_notp ⟨p, ?_, hhp⟩⟩
                rcases hp with ⟨t, ht⟩
                cases t using List.reverseRecOn with
                | nil => exact (hne (by simpa using ht)).elim
                | append_singleton t' b =>
                  have ht' : p ++ t' = u := by
                    have := congrArg List.dropLast ht
                    simpa [List.append_assoc] using this
                  exact ⟨t', ht'⟩
              · right
                refine ⟨hlen, ?_⟩
                rintro ⟨p, hp, hhp⟩
                by_cases hne : p = u ++ [true]
                · exact hh (hne ▸ hhp)
                · rcases hp with ⟨t, ht⟩
                  cases t using List.reverseRecOn with
                  | nil => exact hne (by simpa using ht)
                  | append_singleton t' b =>
                    have ht' : p ++ t' = u := by
                      have := congrArg List.dropLast ht
                      simpa [List.append_assoc] using this
                    exact hu_notp ⟨p, ⟨t', ht'⟩, hhp⟩
          · rintro (⟨hw_len, hw_min⟩ | ⟨hw_len, hw_notp⟩)
            · cases w using List.reverseRecOn with
              | nil => simp at hw_len
              | append_singleton u b =>
                have hu_len : u.length = M := by simpa using hw_len
                have hu_notp : ¬ hasPrefixH u := by
                  rintro ⟨p, hp, hhp⟩
                  have hpw : p <+: u ++ [b] := hp.trans (List.prefix_append u [b])
                  have hne : p ≠ u ++ [b] := by
                    intro heq
                    have := hp.length_le
                    rw [heq] at this; simp at this
                  exact hw_min.2 p hpw hne hhp
                cases b
                · left; exact ⟨u, ⟨hu_len, hu_notp⟩, rfl⟩
                · right; exact ⟨u, ⟨hu_len, hu_notp⟩, rfl⟩
            · cases w using List.reverseRecOn with
              | nil => simp at hw_len
              | append_singleton u b =>
                have hu_len : u.length = M := by simpa using hw_len
                have hu_notp : ¬ hasPrefixH u := by
                  rintro ⟨p, hp, hhp⟩
                  exact hw_notp ⟨p, hp.trans (List.prefix_append u [b]), hhp⟩
                cases b
                · left; exact ⟨u, ⟨hu_len, hu_notp⟩, rfl⟩
                · right; exact ⟨u, ⟨hu_len, hu_notp⟩, rfl⟩
        have hRH_disj : Disjoint ((wordsOfLen (M + 1)).filter isMinHeavy) (OpenAt (M + 1)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hh : isHeavy w := (Finset.mem_filter.mp hw1).2.1
          have hnp : ¬ hasPrefixH w := (Finset.mem_filter.mp hw2).2
          exact hnp ⟨w, List.prefix_refl w, hh⟩
        have hsum_C : ∑ w ∈ C0 ∪ C1, g w =
            ∑ u ∈ OpenAt M, (g (u ++ [false]) + g (u ++ [true])) := by
          rw [Finset.sum_union hC_disj, Finset.sum_image (fun a _ b _ h => by simpa using h),
            Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.sum_add_distrib]
        rw [← Finset.sum_union hRH_disj, ← hC_union, hsum_C, ← hexp]
    -- Therefore `θ * ∑'_{v : {v // isMinHeavy v}} cylWeight s (some v.1) ≤ g []`.
    have htsum_Hmin :
        θ * (∑' v : {v : List Bool // isMinHeavy v}, cylWeight s (some v.1)) ≤ g [] := by
      rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun F => ?_
      set M : ℕ := F.sup (fun v => v.1.length)
      have hsub : F.image Subtype.val ⊆ HminLe M := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hvF, rfl⟩
        simp only [HminLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        refine ⟨⟨v.1.length, Nat.lt_succ_of_le (Finset.le_sup (f := fun x : {x : List Bool // isMinHeavy x} => x.1.length) hvF),
          (hmem_wordsOfLen _ _).mpr rfl⟩, v.2⟩
      calc ∑ v ∈ F, θ * cylWeight s (some v.1)
          ≤ ∑ v ∈ F, g v.1 := Finset.sum_le_sum fun v _ => v.2.1
        _ = ∑ w ∈ F.image Subtype.val, g w :=
            (Finset.sum_image (fun a _ b _ h => Subtype.ext h)).symm
        _ ≤ ∑ w ∈ HminLe M, g w := Finset.sum_le_sum_of_subset hsub
        _ ≤ (∑ w ∈ HminLe M, g w) + (∑ u ∈ OpenAt M, g u) := le_self_add
        _ = g [] := hdepth M
    -- Now let `U_H := ⋃ v : {v // isMinHeavy v}, cyl v.1` and `S := U_Hᶜ`.
    let U_H : Set (ℕ → Bool) := ⋃ v : {v : List Bool // isMinHeavy v}, cyl v.1
    let S : Set (ℕ → Bool) := U_Hᶜ
    -- Every `E n ∩ S` satisfies `cylContent s (E n ∩ S ∩ cyl w) ≤ θ * cylWeight s (some w)`.
    have hFn_zero : ∀ n : ℕ, cylContent s (E n ∩ S) = 0 := by
      intro n
      have hlocal : ∀ w : List Bool, cylContent s ((E n ∩ S) ∩ cyl w) ≤ θ * cylWeight s (some w) := by
        intro w
        by_cases hempty : (E n ∩ S) ∩ cyl w = ∅
        · rw [hempty, cylContent_empty]; exact bot_le
        · have hnotH : ¬ isHeavy w := by
            intro hhw
            -- Every heavy word has a shortest heavy prefix, which is in `Hmin`.
            have hex_min : ∃ u, u <+: w ∧ isMinHeavy u := by
              have hP : ∃ k ≤ w.length, isHeavy (w.take k) := ⟨w.length, le_rfl, by simpa using hhw⟩
              let k0 := Nat.find hP
              have hk0 : k0 ≤ w.length ∧ isHeavy (w.take k0) := Nat.find_spec hP
              refine ⟨w.take k0, List.take_prefix k0 w, hk0.2, fun p hp hne hhp => ?_⟩
              have hplen : p.length < k0 := by
                have hle := hp.length_le
                have hlen_tk : (w.take k0).length = k0 := by simp [hk0.1]
                have hne_len : p.length ≠ k0 := by
                  intro heq
                  apply hne
                  rcases hp with ⟨t, ht⟩
                  have ht0 : t.length = 0 := by
                    have h1 := congrArg List.length ht
                    rw [List.length_append, hlen_tk, heq] at h1
                    omega
                  rw [List.eq_nil_of_length_eq_zero ht0] at ht
                  simpa using ht
                omega
              have hp_eq : p = w.take p.length := by
                have hp_w : p <+: w := hp.trans (List.take_prefix k0 w)
                rcases hp_w with ⟨t, ht⟩
                rw [← ht, List.take_left]
              exact Nat.find_min hP hplen ⟨by omega, hp_eq ▸ hhp⟩
            rcases hex_min with ⟨u, huw, humin⟩
            obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr hempty
            have hωS : ω ∈ S := hω.1.2
            have hωu : ω ∈ cyl u := cyl_subset_of_prefix huw hω.2
            exact hωS (Set.mem_iUnion.mpr ⟨⟨u, humin⟩, hωu⟩)
          have hlt : g w < θ * cylWeight s (some w) := not_le.mp hnotH
          calc cylContent s ((E n ∩ S) ∩ cyl w)
              ≤ cylContent s (E n ∩ cyl w) :=
                cylContent_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
            _ ≤ g w := le_iSup (fun m => cylContent s (E m ∩ cyl w)) n
            _ ≤ θ * cylWeight s (some w) := hlt.le
      -- Self-improvement: `cylContent s (E n ∩ S) ≤ θ * cylContent s (E n ∩ S)`.
      have hself : cylContent s (E n ∩ S) ≤ θ * cylContent s (E n ∩ S) := by
        have hstep : ∀ u : ℕ → Option (List Bool),
            E n ∩ S ⊆ ⋃ j, cylOpt (u j) →
              cylContent s (E n ∩ S) ≤ θ * ∑' j, cylWeight s (u j) := by
          intro u hu
          have hdecomp : E n ∩ S ⊆ ⋃ j, ((E n ∩ S) ∩ cylOpt (u j)) := by
            intro ω hω
            rcases Set.mem_iUnion.mp (hu hω) with ⟨j, hj⟩
            exact Set.mem_iUnion.mpr ⟨j, hω, hj⟩
          calc cylContent s (E n ∩ S)
              ≤ cylContent s (⋃ j, ((E n ∩ S) ∩ cylOpt (u j))) := cylContent_mono hdecomp
            _ ≤ ∑' j, cylContent s ((E n ∩ S) ∩ cylOpt (u j)) := cylContent_iUnion_le s _
            _ ≤ ∑' j, θ * cylWeight s (u j) := by
                refine ENNReal.tsum_le_tsum fun j => ?_
                cases hj : u j with
                | none => simp [cylOpt, cylWeight, cylContent_empty]
                | some w => exact hlocal w
            _ = θ * ∑' j, cylWeight s (u j) := ENNReal.tsum_mul_left
        by_cases hθ0 : θ = 0
        · rw [hθ0, zero_mul]
          have := hstep (fun j => if j = 0 then some [] else none) (by
            intro ω _; exact Set.mem_iUnion.mpr ⟨0, by simp [cylOpt, cyl_nil]⟩)
          simpa [hθ0] using this
        · have hθ_top : θ ≠ ⊤ := (hθ.trans ENNReal.one_lt_top).ne
          unfold cylContent
          conv_rhs => rw [ENNReal.mul_iInf (fun h => (hθ_top h).elim)]
          refine le_iInf fun u => ?_
          by_cases hu : E n ∩ S ⊆ ⋃ j, cylOpt (u j)
          · rw [iInf_pos hu]
            exact hstep u hu
          · rw [iInf_neg hu, ENNReal.mul_top hθ0]
            exact le_top
      by_contra hne0
      have hfin : cylContent s (E n ∩ S) ≠ ⊤ :=
        ((cylContent_le_one s _).trans_lt ENNReal.one_lt_top).ne
      have hlt : θ * cylContent s (E n ∩ S) < 1 * cylContent s (E n ∩ S) := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hne0 hfin hθ
      rw [one_mul] at hlt
      exact not_lt_of_ge hself hlt
    have hES_zero : cylContent s ((⋃ n, E n) ∩ S) = 0 := by
      have heq : (⋃ n, E n) ∩ S = ⋃ n, (E n ∩ S) := Set.iUnion_inter _ _
      rw [heq]
      apply le_antisymm _ (by simp)
      calc cylContent s (⋃ n, E n ∩ S)
          ≤ ∑' n, cylContent s (E n ∩ S) := cylContent_iUnion_le s _
        _ = 0 := by simp [hFn_zero]
    -- Bound `cylContent s U_H ≤ ∑'_{v : Hmin} cylWeight s (some v.1)`.
    have hUH_le : cylContent s U_H ≤
        ∑' v : {v : List Bool // isMinHeavy v}, cylWeight s (some v.1) := by
      by_cases hne : Nonempty {v : List Bool // isMinHeavy v}
      · obtain ⟨ι, hι⟩ := exists_injective_nat {v : List Bool // isMinHeavy v}
        let u : ℕ → Option (List Bool) := fun j =>
          if h : ∃ v, ι v = j then some (Classical.choose h).1 else none
        have hu_cov : U_H ⊆ ⋃ j, cylOpt (u j) := by
          intro ω hω
          rcases Set.mem_iUnion.mp hω with ⟨v, hv⟩
          refine Set.mem_iUnion.mpr ⟨ι v, ?_⟩
          have hu_eq : u (ι v) = some v.1 := by
            dsimp only [u]
            split_ifs with h1
            · congr 1
              exact congrArg Subtype.val (hι (Classical.choose_spec h1))
            · exact (h1 ⟨v, rfl⟩).elim
          rw [hu_eq]
          exact hv
        refine iInf₂_le_of_le u hu_cov ?_
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun F => ?_
        let p : ℕ → Prop := fun j => ∃ v, ι v = j
        let G : Finset ℕ := F.filter p
        let pick : ∀ j : {j // j ∈ G}, {v : List Bool // isMinHeavy v} := fun j =>
          Classical.choose (show p j.1 from (Finset.mem_filter.mp j.2).2)
        let F' : Finset {v : List Bool // isMinHeavy v} := G.attach.image pick
        have hsum_le : ∑ j ∈ F, cylWeight s (u j) ≤ ∑ v ∈ F', cylWeight s (some v.1) := by
          have hsplit_F : ∑ j ∈ F, cylWeight s (u j) = ∑ j ∈ G, cylWeight s (u j) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjF hjG => ?_
            have hno : ¬ p j := fun h => hjG (Finset.mem_filter.mpr ⟨hjF, h⟩)
            dsimp only [u]
            split_ifs with h1
            · exact (hno h1).elim
            · rfl
          rw [hsplit_F]
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach G]
            refine Finset.sum_le_sum fun j _ => ?_
            have hjh : p j.1 := (Finset.mem_filter.mp j.2).2
            dsimp only [u, pick]
            split_ifs with h1
            · exact le_rfl
            · exact (h1 hjh).elim
          · intro a _ b _ hab
            have ha : ι (pick a) = a.1 := Classical.choose_spec (show p a.1 from (Finset.mem_filter.mp a.2).2)
            have hb : ι (pick b) = b.1 := Classical.choose_spec (show p b.1 from (Finset.mem_filter.mp b.2).2)
            exact Subtype.ext (ha.symm.trans ((congrArg ι hab).trans hb))
        exact hsum_le.trans (ENNReal.sum_le_tsum F')
      · have hUH_empty : U_H = ∅ := by
          ext ω; simp only [U_H, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          intro v; exact (hne ⟨v⟩).elim
        rw [hUH_empty, cylContent_empty]; exact bot_le
    have hsplit : (⋃ n, E n) ⊆ U_H ∪ ((⋃ n, E n) ∩ S) := by
      intro ω hω
      by_cases h : ω ∈ U_H
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    calc θ * cylContent s (⋃ n, E n)
        ≤ θ * (cylContent s U_H + cylContent s ((⋃ n, E n) ∩ S)) :=
          mul_le_mul_right ((cylContent_mono hsplit).trans (cylContent_union_le s _ _)) θ
      _ = θ * cylContent s U_H := by rw [hES_zero, add_zero]
      _ ≤ θ * ∑' v : {v : List Bool // isMinHeavy v}, cylWeight s (some v.1) :=
          mul_le_mul_right hUH_le θ
      _ ≤ g [] := htsum_Hmin
  -- Let `θ → 1⁻` to conclude `cylContent s (⋃ n, E n) ≤ g [] = ⨆ n, cylContent s (E n)`.
  rw [← hg_nil]
  by_contra hlt
  push Not at hlt
  have hfin : cylContent s (⋃ n, E n) ≠ ⊤ :=
    ((cylContent_le_one s _).trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < cylContent s (⋃ n, E n) := lt_of_le_of_lt bot_le hlt
  have hreal_lt : (g []).toReal < (cylContent s (⋃ n, E n)).toReal :=
    ENNReal.toReal_strict_mono hfin hlt
  have hpos_r : 0 < (cylContent s (⋃ n, E n)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  set θr : ℝ := ((g []).toReal / (cylContent s (⋃ n, E n)).toReal + 1) / 2
  have hθr_lt1 : θr < 1 := by
    have : (g []).toReal / (cylContent s (⋃ n, E n)).toReal < 1 :=
      (div_lt_one hpos_r).mpr hreal_lt
    dsimp only [θr]; linarith
  have hθr_gt : (g []).toReal / (cylContent s (⋃ n, E n)).toReal < θr := by
    have : (g []).toReal / (cylContent s (⋃ n, E n)).toReal < 1 :=
      (div_lt_one hpos_r).mpr hreal_lt
    dsimp only [θr]; linarith
  have hθr_nn : 0 ≤ θr := by
    have : 0 ≤ (g []).toReal / (cylContent s (⋃ n, E n)).toReal :=
      div_nonneg ENNReal.toReal_nonneg hpos_r.le
    dsimp only [θr]; linarith
  have hθ_lt : ENNReal.ofReal θr < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hθr_lt1
  have hb := hθ_bound (ENNReal.ofReal θr) hθ_lt
  have hg_fin : g [] ≠ ⊤ :=
    ne_of_lt ((lt_of_lt_of_le hlt (cylContent_le_one s _)).trans ENNReal.one_lt_top)
  have hbr := ENNReal.toReal_mono hg_fin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθr_nn] at hbr
  have hmul : (g []).toReal < θr * (cylContent s (⋃ n, E n)).toReal := by
    rwa [div_lt_iff₀ hpos_r] at hθr_gt
  linarith

/-- **Downward Continuity on Decreasing Compact Sets** in `ℕ → Bool`. -/
lemma cylContent_iInter_of_antitone_isCompact {s : ℝ} {K : ℕ → Set (ℕ → Bool)}
    (hcomp : ∀ n, IsCompact (K n)) (hanti : Antitone K) :
    ⨅ n, cylContent s (K n) ≤ cylContent s (⋂ n, K n) := by
  refine le_iInf₂ fun u hu => ?_
  have hK_comp : IsCompact (⋂ n, K n) :=
    (isClosed_iInter fun n => (hcomp n).isClosed).isCompact
  have hopen : ∀ j, IsOpen (cylOpt (u j)) := by
    intro j
    cases u j with
    | none => simp [cylOpt]
    | some w => exact cyl_isOpen w
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun j => cylOpt (u j)) hopen hu
  set U : Set (ℕ → Bool) := ⋃ j ∈ F, cylOpt (u j)
  have hU_open : IsOpen U := isOpen_biUnion fun j _ => hopen j
  have hex_k : ∃ k : ℕ, K k ⊆ U := by
    by_contra hall
    push Not at hall
    have hnonempty : ∀ n, (K n \ U).Nonempty := by
      intro n
      rcases Set.not_subset.mp (hall n) with ⟨ω, hωK, hωU⟩
      exact ⟨ω, hωK, hωU⟩
    have hcomp_diff : ∀ n, IsCompact (K n \ U) := fun n => (hcomp n).diff hU_open
    have hclosed_diff : ∀ n, IsClosed (K n \ U) := fun n => (hcomp_diff n).isClosed
    have hanti_diff : ∀ n, K (n + 1) \ U ⊆ K n \ U := fun n =>
      Set.sdiff_subset_sdiff_left (hanti (Nat.le_succ n))
    obtain ⟨ω, hω⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K n \ U) hanti_diff hnonempty (hcomp_diff 0) hclosed_diff
    have hωK : ω ∈ ⋂ n, K n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hω n).1
    have hωU : ω ∈ U := hF hωK
    exact (Set.mem_iInter.mp hω 0).2 hωU
  rcases hex_k with ⟨k, hk⟩
  let uF : ℕ → Option (List Bool) := fun j => if j ∈ F then u j else none
  have huF_cov : K k ⊆ ⋃ j, cylOpt (uF j) := by
    intro ω hω
    rcases Set.mem_iUnion₂.mp (hk hω) with ⟨j, hjF, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, by simpa [uF, hjF] using hj⟩
  calc ⨅ n, cylContent s (K n)
      ≤ cylContent s (K k) := iInf_le _ k
    _ ≤ ∑' j, cylWeight s (uF j) := iInf₂_le uF huF_cov
    _ ≤ ∑' j, cylWeight s (u j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hjF : j ∈ F
        · simp [uF, hjF]
        · simp [uF, hjF, cylWeight]

/-- **Choquet Capacitability for Analytic Sets in `ℕ → Bool`**:
every analytic set `A ⊆ ℕ → Bool` with `cylContent s A > 0` contains a compact subset `K ⊆ A`
with `cylContent s K > 0`. -/
theorem exists_isCompact_subset_cylContent_pos {s : ℝ} (hs : 0 < s)
    {A : Set (ℕ → Bool)} (hA : AnalyticSet A) (hpos : 0 < cylContent s A) :
    ∃ K ⊆ A, IsCompact K ∧ 0 < cylContent s K := by
  have hAne : A ≠ ∅ := by
    intro h0; rw [h0, cylContent_empty] at hpos; exact lt_irrefl 0 hpos
  rw [AnalyticSet] at hA
  rcases hA with h0 | ⟨f, hf_cont, hf_range⟩
  · exact (hAne h0).elim
  -- Pick `c` with `0 < c < cylContent s A`.
  have hA_fin : cylContent s A ≠ ⊤ :=
    ((cylContent_le_one s A).trans_lt ENNReal.one_lt_top).ne
  set c : ℝ≥0∞ := cylContent s A / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact ENNReal.div_pos hpos.ne' (by norm_num)
  have hc_lt : c < cylContent s A := by
    have hr_pos : 0 < (cylContent s A).toReal := ENNReal.toReal_pos hpos.ne' hA_fin
    have hlt_r : (cylContent s A).toReal / 2 < (cylContent s A).toReal := by linarith
    have hc_fin : c ≠ ⊤ := ENNReal.div_ne_top hA_fin (by norm_num)
    rw [← ENNReal.ofReal_toReal hc_fin, ← ENNReal.ofReal_toReal hA_fin]
    apply ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr
    dsimp only [c]
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    exact hlt_r
  -- Inductively choose bounds `b : ℕ → ℕ` keeping `c < cylContent s (f '' {α | ∀ i < k, α i ≤ b i})`.
  let P : (k : ℕ) → (Fin k → ℕ) → Set (ℕ → ℕ) := fun k v =>
    {α : ℕ → ℕ | ∀ i : Fin k, α i.1 ≤ v i}
  have hstep : ∀ (k : ℕ) (v : Fin k → ℕ),
      c < cylContent s (f '' P k v) →
      ∃ m : ℕ, c < cylContent s (f '' P (k + 1) (Fin.snoc v m)) := by
    intro k v hv
    let E : ℕ → Set (ℕ → Bool) := fun m => f '' P (k + 1) (Fin.snoc v m)
    have hmono : Monotone E := by
      intro m₁ m₂ hm
      refine Set.image_mono fun α hα i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hlast := hα (Fin.last k)
        rw [Fin.snoc_last] at hlast ⊢
        exact hlast.trans hm
      · have := hα j.castSucc
        simpa [Fin.snoc_castSucc] using this
    have hunion : ⋃ m, E m = f '' P k v := by
      ext y
      simp only [E, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨m, α, hα, rfl⟩
        refine ⟨α, fun j => ?_, rfl⟩
        have := hα j.castSucc
        simpa [Fin.snoc_castSucc] using this
      · rintro ⟨α, hα, rfl⟩
        refine ⟨α k, α, fun i => ?_, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simpa [Fin.snoc_castSucc] using hα j
    rw [← hunion, cylContent_iUnion_of_monotone hs hmono] at hv
    exact lt_iSup_iff.mp hv
  -- Build a sequence of finite-length tuples `(v_k, hv_k)` by `Nat.rec`.
  let step : ∀ k, {v : Fin k → ℕ // c < cylContent s (f '' P k v)} →
      {v : Fin (k + 1) → ℕ // c < cylContent s (f '' P (k + 1) v)} :=
    fun k x =>
      let m := Classical.choose (hstep k x.1 x.2)
      ⟨Fin.snoc x.1 m, Classical.choose_spec (hstep k x.1 x.2)⟩
  have hbase : c < cylContent s (f '' P 0 Fin.elim0) := by
    have hP0 : P 0 Fin.elim0 = Set.univ := by
      ext α; simp [P]
    rw [hP0, Set.image_univ, hf_range]
    exact hc_lt
  let seq : ∀ k : ℕ, {v : Fin k → ℕ // c < cylContent s (f '' P k v)} :=
    Nat.rec ⟨Fin.elim0, hbase⟩ step
  have hcompat : ∀ (k : ℕ) (i : Fin k), (seq (k + 1)).1 i.castSucc = (seq k).1 i := by
    intro k i
    simp [seq, step, Fin.snoc_castSucc]
  let b : ℕ → ℕ := fun i => (seq (i + 1)).1 (Fin.last i)
  have hb_eq : ∀ (k : ℕ) (i : Fin k), (seq k).1 i = b i.1 := by
    intro k
    induction k with
    | zero => intro i; exact i.elim0
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · rw [hcompat k j, ih j]
        rfl
  let Q : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (b i)
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun i => (Set.finite_le_nat (b i)).isCompact
  let K : Set (ℕ → Bool) := f '' Q
  have hK_comp : IsCompact K := hQ_comp.image hf_cont
  have hK_sub : K ⊆ A := by
    rw [← hf_range]
    exact Set.image_subset_range f Q
  -- Define decreasing compact sets `K_k := closure (f '' P k (seq k).1)` and show `⋂ k, K_k ⊆ K`.
  let Kk : ℕ → Set (ℕ → Bool) := fun k => closure (f '' P k (seq k).1)
  have hKk_comp : ∀ k, IsCompact (Kk k) := fun k => isClosed_closure.isCompact
  have hKk_anti : Antitone Kk := by
    intro k₁ k₂ hk
    refine closure_mono (Set.image_mono fun α hα i => ?_)
    have hi : i.1 < k₂ := lt_of_lt_of_le i.2 hk
    have := hα ⟨i.1, hi⟩
    rw [hb_eq k₂ ⟨i.1, hi⟩] at this
    rw [hb_eq k₁ i]
    exact this
  have hInter_sub : (⋂ k, Kk k) ⊆ K := by
    intro y hy
    -- For each `k`, pick `α k ∈ P k (seq k).1` with `f (α k)` in the `k`-th cylinder of `y`.
    have hex_α : ∀ k : ℕ, ∃ α ∈ P k (seq k).1,
        ∀ i < k, f α i = y i := by
      intro k
      let w : List Bool := List.ofFn (fun i : Fin k => y i.1)
      have hyw : y ∈ cyl w := by
        intro i hi; simp [w]
      have hmem_cl : y ∈ closure (f '' P k (seq k).1) := Set.mem_iInter.mp hy k
      rcases mem_closure_iff.mp hmem_cl (cyl w) (cyl_isOpen w) hyw with ⟨z, hzw, ⟨α, hα, rfl⟩⟩
      refine ⟨α, hα, fun i hi => ?_⟩
      have hi' : i < w.length := by simpa [w] using hi
      have h1 := hzw i hi'
      simpa [w] using h1
    choose α hα_mem hα_agree using hex_α
    -- Bound each coordinate `i`: for all `k > i`, `α k i ≤ b i`, so `α k` lies in a compact box `R`.
    let M : ℕ → ℕ := fun i => max (b i) ((Finset.range (i + 1)).sup (fun k => α k i))
    let R : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (M i)
    have hR_comp : IsCompact R := isCompact_univ_pi fun i => (Set.finite_le_nat (M i)).isCompact
    have hα_in_R : ∀ k, α k ∈ R := by
      intro k i _
      by_cases hki : i < k
      · have h1 := hα_mem k ⟨i, hki⟩
        rw [hb_eq k ⟨i, hki⟩] at h1
        exact h1.trans (le_max_left _ _)
      · have hk_le : k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
        exact (Finset.le_sup (f := fun j => α j i) hk_le).trans (le_max_right _ _)
    obtain ⟨α₀, hα₀R, hclus⟩ := hR_comp.exists_clusterPt (f := Filter.map α atTop)
      (by
        rw [Filter.le_principal_iff, Filter.mem_map]
        exact Filter.Eventually.of_forall hα_in_R)
    have hα₀Q : α₀ ∈ Q := by
      intro i _
      have hcl : MapClusterPt (α₀ i) atTop (fun k => α k i) :=
        (continuous_apply i).continuousAt.mapClusterPt hclus
      have hev : ∀ᶠ k in atTop, α k i ∈ Set.Iic (b i) := by
        rw [Filter.eventually_atTop]
        refine ⟨i + 1, fun k hk => ?_⟩
        have hki : i < k := by omega
        have h1 := hα_mem k ⟨i, hki⟩
        rwa [hb_eq k ⟨i, hki⟩] at h1
      exact (isClosed_discrete (Set.Iic (b i))).mem_of_mapClusterPt hcl hev
    have hf_clus : MapClusterPt (f α₀) atTop (fun k => f (α k)) :=
      hf_cont.continuousAt.mapClusterPt hclus
    have hf_tend : Tendsto (fun k => f (α k)) atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
      exact ⟨i + 1, fun k hk => hα_agree k i (by omega)⟩
    have hfy : f α₀ = y := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hne
      have hmemU : U ∈ 𝓝 (f α₀) ⊓ Filter.map (fun k => f (α k)) atTop :=
        Filter.mem_inf_of_left (hUo.mem_nhds h1)
      have hmemV : V ∈ 𝓝 (f α₀) ⊓ Filter.map (fun k => f (α k)) atTop :=
        Filter.mem_inf_of_right (hf_tend (hVo.mem_nhds h2))
      have hempty : (∅ : Set (ℕ → Bool)) ∈ 𝓝 (f α₀) ⊓ Filter.map (fun k => f (α k)) atTop := by
        rw [← hdisj.inter_eq]
        exact Filter.inter_mem hmemU hmemV
      exact hf_clus.ne (Filter.empty_mem_iff_bot.mp hempty)
    exact ⟨α₀, hα₀Q, hfy⟩
  have hK_pos : 0 < cylContent s K := by
    have hlb : c ≤ ⨅ k, cylContent s (Kk k) := by
      refine le_iInf fun k => ?_
      exact (seq k).2.le.trans (cylContent_mono subset_closure)
    exact lt_of_lt_of_le hc_pos (hlb.trans ((cylContent_iInter_of_antitone_isCompact hKk_comp hKk_anti).trans
      (cylContent_mono hInter_sub)))
  exact ⟨K, hK_sub, hK_comp, hK_pos⟩

/- ### Section 4b: Compact Frostman Measure via Proportional Tree Splitting -/

/-- Proportional tree mass defined by recursion on the reversed word `w.reverse`. -/
noncomputable def cylMassRev (g : List Bool → ℝ≥0∞) : List Bool → ℝ≥0∞
  | [] => g []
  | b :: r =>
    let w := r.reverse
    let s0 := g (w ++ [false])
    let s1 := g (w ++ [true])
    if s0 + s1 = 0 then 0 else cylMassRev g r * g (w ++ [b]) / (s0 + s1)

/-- Proportional tree mass on binary words `w : List Bool`. -/
noncomputable def cylMass (g : List Bool → ℝ≥0∞) (w : List Bool) : ℝ≥0∞ :=
  cylMassRev g w.reverse

lemma cylMass_nil (g : List Bool → ℝ≥0∞) : cylMass g [] = g [] := rfl

lemma cylMass_append_singleton (g : List Bool → ℝ≥0∞) (w : List Bool) (b : Bool) :
    cylMass g (w ++ [b]) =
      if g (w ++ [false]) + g (w ++ [true]) = 0 then 0
      else cylMass g w * g (w ++ [b]) / (g (w ++ [false]) + g (w ++ [true])) := by
  simp [cylMass, cylMassRev]

lemma cylMass_le_g {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true])) :
    ∀ w : List Bool, cylMass g w ≤ g w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [cylMass_nil]
  | append_singleton w b ih =>
    rw [cylMass_append_singleton]
    set s0 := g (w ++ [false])
    set s1 := g (w ++ [true])
    split_ifs with h0
    · exact bot_le
    · have htop : s0 + s1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩
      have hle : cylMass g w ≤ s0 + s1 := ih.trans (hsub w)
      calc cylMass g w * g (w ++ [b]) / (s0 + s1)
          ≤ (s0 + s1) * g (w ++ [b]) / (s0 + s1) :=
            ENNReal.div_le_div_right (mul_le_mul_left hle _) _
        _ = g (w ++ [b]) := by
            rw [mul_comm (s0 + s1), ENNReal.mul_div_cancel_right h0 htop]

lemma cylMass_add_children {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (w : List Bool) :
    cylMass g (w ++ [false]) + cylMass g (w ++ [true]) = cylMass g w := by
  rw [cylMass_append_singleton, cylMass_append_singleton]
  set s0 := g (w ++ [false])
  set s1 := g (w ++ [true])
  split_ifs with h0
  · have hmw0 : cylMass g w = 0 := by
      have hle : cylMass g w ≤ 0 := (cylMass_le_g hfin hsub w).trans ((hsub w).trans_eq h0)
      exact nonpos_iff_eq_zero.mp hle
    simp [hmw0]
  · have htop : s0 + s1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩
    rw [← ENNReal.add_div, ← mul_add, ENNReal.mul_div_cancel_right h0 htop]

/-- All extensions of `v` of additional length `d`. -/
def wordsOfLenFrom (v : List Bool) : ℕ → Finset (List Bool)
  | 0 => {v}
  | d + 1 => wordsOfLenFrom (v ++ [false]) d ∪ wordsOfLenFrom (v ++ [true]) d

lemma mem_wordsOfLenFrom_iff (v : List Bool) (d : ℕ) (z : List Bool) :
    z ∈ wordsOfLenFrom v d ↔ v <+: z ∧ z.length = v.length + d := by
  induction d generalizing v with
  | zero =>
    simp only [wordsOfLenFrom, Finset.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨List.prefix_refl _, rfl⟩
    · rintro ⟨⟨t, rfl⟩, hlen⟩
      rw [List.length_append] at hlen
      have ht : t.length = 0 := by omega
      rw [List.eq_nil_of_length_eq_zero ht, List.append_nil]
  | succ d ih =>
    simp only [wordsOfLenFrom, Finset.mem_union, ih]
    constructor
    · rintro (⟨h0, hl0⟩ | ⟨h1, hl1⟩)
      · exact ⟨(List.prefix_append v [false]).trans h0, by simp at hl0; omega⟩
      · exact ⟨(List.prefix_append v [true]).trans h1, by simp at hl1; omega⟩
    · rintro ⟨hvz, hlen⟩
      have hne : v ≠ z := by
        intro heq; subst heq; omega
      rcases strict_prefix_child hvz hne with h0 | h1
      · left; exact ⟨h0, by simp; omega⟩
      · right; exact ⟨h1, by simp; omega⟩

lemma wordsOfLenFrom_disjoint (v : List Bool) (d : ℕ) :
    Disjoint (wordsOfLenFrom (v ++ [false]) d) (wordsOfLenFrom (v ++ [true]) d) := by
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  have h0 : v ++ [false] <+: z := ((mem_wordsOfLenFrom_iff _ _ _).mp hz0).1
  have h1 : v ++ [true] <+: z := ((mem_wordsOfLenFrom_iff _ _ _).mp hz1).1
  rcases h0 with ⟨t0, ht0⟩
  rcases h1 with ⟨t1, ht1⟩
  have heq := ht0.trans ht1.symm
  have hget := congrArg (fun l : List Bool => l[v.length]?) heq
  simp [List.append_assoc] at hget

lemma sum_cylMass_wordsOfLenFrom {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (v : List Bool) (d : ℕ) :
    ∑ z ∈ wordsOfLenFrom v d, cylMass g z = cylMass g v := by
  induction d generalizing v with
  | zero => simp [wordsOfLenFrom]
  | succ d ih =>
    rw [wordsOfLenFrom, Finset.sum_union (wordsOfLenFrom_disjoint v d), ih, ih]
    exact cylMass_add_children hfin hsub v

/-- Splitting a cylinder `cyl w` along a descendant `v` (`w <+: v`) into `cyl v` plus a
finite list of sibling cylinders disjoint from `cyl v` whose `cylMass` sums exactly to `cylMass g w`. -/
lemma cylMass_prefix_decomp {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    {w v : List Bool} (h : w <+: v) :
    ∃ L : List (List Bool),
      (cyl w \ cyl v ⊆ ⋃ u ∈ L, cyl u) ∧
      cylMass g v + (L.map (cylMass g)).sum = cylMass g w := by
  rcases h with ⟨t, rfl⟩
  induction t generalizing w with
  | nil =>
    refine ⟨[], ?_, by simp⟩
    simp
  | cons b t ih =>
    have heq_v : w ++ (b :: t) = (w ++ [b]) ++ t := by simp [List.append_assoc]
    obtain ⟨L, hcov, hsum⟩ := ih (w := w ++ [b])
    let sib : List Bool := w ++ [!b]
    refine ⟨sib :: L, ?_, ?_⟩
    · intro ω ⟨hωw, hωnv⟩
      have hsplit := cyl_split w
      have hmem : ω ∈ cyl (w ++ [b]) ∨ ω ∈ cyl sib := by
        rw [hsplit] at hωw
        cases b
        · simpa [sib] using hωw
        · simpa [sib] using hωw.symm
      rcases hmem with hwb | hsib
      · have hnv' : ω ∉ cyl ((w ++ [b]) ++ t) := by rwa [← heq_v]
        rcases Set.mem_iUnion₂.mp (hcov ⟨hwb, hnv'⟩) with ⟨u, huL, hωu⟩
        exact Set.mem_iUnion₂.mpr ⟨u, List.mem_cons_of_mem sib huL, hωu⟩
      · exact Set.mem_iUnion₂.mpr ⟨sib, List.mem_cons_self, hsib⟩
    · rw [heq_v]
      simp only [List.map_cons, List.sum_cons]
      have hcomm : cylMass g ((w ++ [b]) ++ t) + (cylMass g sib + (L.map (cylMass g)).sum) =
          cylMass g sib + (cylMass g ((w ++ [b]) ++ t) + (L.map (cylMass g)).sum) := by
        ac_rfl
      rw [hcomm, hsum]
      cases b
      · simpa [sib, add_comm] using cylMass_add_children hfin hsub w
      · simpa [sib] using cylMass_add_children hfin hsub w

/-- Cylinder mass option wrapper. -/
noncomputable def cylMassOpt (g : List Bool → ℝ≥0∞) : Option (List Bool) → ℝ≥0∞
  | none => 0
  | some w => cylMass g w

/-- Outer measure on Cantor space `ℕ → Bool` induced by proportional cylinder masses `cylMass g`. -/
noncomputable def cylOuterMeasure {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true])) :
    OuterMeasure (ℕ → Bool) where
  measureOf E :=
    ⨅ (u : ℕ → Option (List Bool)) (_ : E ⊆ ⋃ j, cylOpt (u j)), ∑' j, cylMassOpt g (u j)
  empty := by
    apply le_antisymm _ (by simp)
    refine iInf₂_le_of_le (fun _ => none) (by simp) ?_
    simp [cylMassOpt]
  mono := fun {_ _} hEF => le_iInf₂ fun u hu => iInf₂_le u (hEF.trans hu)
  iUnion_nat := fun E _ => by
    have hle_root : ∀ A : Set (ℕ → Bool),
        (⨅ (u : ℕ → Option (List Bool)) (_ : A ⊆ ⋃ j, cylOpt (u j)), ∑' j, cylMassOpt g (u j)) ≤
        cylMass g [] := by
      intro A
      let u0 : ℕ → Option (List Bool) := fun j => if j = 0 then some [] else none
      have hcov : A ⊆ ⋃ j, cylOpt (u0 j) := by
        intro ω _; exact Set.mem_iUnion.mpr ⟨0, by simp [u0, cylOpt, cyl_nil]⟩
      refine iInf₂_le_of_le u0 hcov ?_
      rw [tsum_eq_single 0]
      · simp [u0, cylMassOpt]
      · intro j hj; simp [u0, hj, cylMassOpt]
    have hroot_fin : cylMass g [] < ⊤ :=
      lt_of_le_of_lt (cylMass_le_g hfin hsub []) (lt_top_iff_ne_top.mpr (hfin []))
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    have hex : ∀ n : ℕ, ∃ u : ℕ → Option (List Bool),
        E n ⊆ ⋃ j, cylOpt (u j) ∧
          ∑' j, cylMassOpt g (u j) ≤
            (⨅ (v : ℕ → Option (List Bool)) (_ : E n ⊆ ⋃ j, cylOpt (v j)),
              ∑' j, cylMassOpt g (v j)) + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      intro n
      have hpos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
        ENNReal.mul_pos (ENNReal.coe_pos.mpr hδ).ne'
          (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
      have hfin_n : (⨅ (v : ℕ → Option (List Bool)) (_ : E n ⊆ ⋃ j, cylOpt (v j)),
          ∑' j, cylMassOpt g (v j)) ≠ ⊤ :=
        ((hle_root (E n)).trans_lt hroot_fin).ne
      have hlt := ENNReal.lt_add_right hfin_n hpos.ne'
      rw [iInf_lt_iff] at hlt
      rcases hlt with ⟨u, hu⟩
      rw [iInf_lt_iff] at hu
      rcases hu with ⟨hu_cov, hu_sum⟩
      exact ⟨u, hu_cov, hu_sum.le⟩
    choose u hu_cov hu_sum using hex
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let v : ℕ → Option (List Bool) := fun k => u (e k).1 (e k).2
    have hv_cov : (⋃ n, E n) ⊆ ⋃ k, cylOpt (v k) := by
      intro ω hω
      rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp (hu_cov n hn) with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨e.symm (n, j), ?_⟩
      simpa [v] using hj
    have htsum_v : ∑' k, cylMassOpt g (v k) = ∑' n, ∑' j, cylMassOpt g (u n j) := by
      calc ∑' k, cylMassOpt g (v k)
          = ∑' p : ℕ × ℕ, cylMassOpt g (u p.1 p.2) :=
            e.tsum_eq (fun p : ℕ × ℕ => cylMassOpt g (u p.1 p.2))
        _ = ∑' n, ∑' j, cylMassOpt g (u n j) :=
            ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => cylMassOpt g (u p.1 p.2))
    have hgeom : ∑' n : ℕ, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (δ : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_left]
      have hpow : (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) =
          fun n : ℕ => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
        ext n; rw [pow_succ']
      rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have h12 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
        simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
      rw [h12, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    refine iInf₂_le_of_le v hv_cov ?_
    rw [htsum_v]
    calc ∑' n, ∑' j, cylMassOpt g (u n j)
        ≤ ∑' n, ((⨅ (w : ℕ → Option (List Bool)) (_ : E n ⊆ ⋃ j, cylOpt (w j)),
            ∑' j, cylMassOpt g (w j)) + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) :=
          ENNReal.tsum_le_tsum hu_sum
      _ = (∑' n, ⨅ (w : ℕ → Option (List Bool)) (_ : E n ⊆ ⋃ j, cylOpt (w j)),
            ∑' j, cylMassOpt g (w j)) + ∑' n, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
          ENNReal.tsum_add
      _ = (∑' n, ⨅ (w : ℕ → Option (List Bool)) (_ : E n ⊆ ⋃ j, cylOpt (w j)),
            ∑' j, cylMassOpt g (w j)) + (δ : ℝ≥0∞) := by rw [hgeom]

lemma cylOuterMeasure_cylOpt_le {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (x : Option (List Bool)) :
    cylOuterMeasure hfin hsub (cylOpt x) ≤ cylMassOpt g x := by
  let u : ℕ → Option (List Bool) := fun j => if j = 0 then x else none
  have hcov : cylOpt x ⊆ ⋃ j, cylOpt (u j) := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨0, by simpa [u] using hω⟩
  change (⨅ (u : ℕ → Option (List Bool)) (_ : cylOpt x ⊆ ⋃ j, cylOpt (u j)),
    ∑' j, cylMassOpt g (u j)) ≤ cylMassOpt g x
  refine iInf₂_le_of_le u hcov ?_
  rw [tsum_eq_single 0]
  · simp [u]
  · intro j hj; simp [u, hj, cylMassOpt]

lemma cylOuterMeasure_biUnion_list_le {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (L : List (Option (List Bool))) :
    cylOuterMeasure hfin hsub (⋃ x ∈ L, cylOpt x) ≤ (L.map (cylMassOpt g)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hunion : (⋃ x ∈ a :: tl, cylOpt x) = cylOpt a ∪ (⋃ x ∈ tl, cylOpt x) := by
      ext ω; simp
    rw [hunion, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add (cylOuterMeasure_cylOpt_le hfin hsub a) ih)

lemma cylOuterMeasure_isCaratheodory_cyl {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (v : List Bool) :
    (cylOuterMeasure hfin hsub).IsCaratheodory (cyl v) := by
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  change cylOuterMeasure hfin hsub (T ∩ cyl v) + cylOuterMeasure hfin hsub (T \ cyl v) ≤
    ⨅ (u : ℕ → Option (List Bool)) (_ : T ⊆ ⋃ j, cylOpt (u j)), ∑' j, cylMassOpt g (u j)
  refine le_iInf₂ fun u hu => ?_
  -- For each `j`, split `cylOpt (u j)` into a finite list covering `∩ cyl v` and ` \ cyl v`.
  have hpiece : ∀ j : ℕ, ∃ (A B : List (Option (List Bool))),
      (cylOpt (u j) ∩ cyl v ⊆ ⋃ x ∈ A, cylOpt x) ∧
      (cylOpt (u j) \ cyl v ⊆ ⋃ x ∈ B, cylOpt x) ∧
      (A.map (cylMassOpt g)).sum + (B.map (cylMassOpt g)).sum ≤ cylMassOpt g (u j) := by
    intro j
    cases hj : u j with
    | none =>
      exact ⟨[], [], by simp [cylOpt], by simp [cylOpt], by simp [cylMassOpt]⟩
    | some w =>
      by_cases hvw : v <+: w
      · refine ⟨[some w], [], ?_, ?_, by simp [cylMassOpt]⟩
        · intro ω hω; exact Set.mem_iUnion₂.mpr ⟨some w, List.mem_cons_self, hω.1⟩
        · intro ω ⟨hωw, hωnv⟩
          exact (hωnv (cyl_subset_of_prefix hvw hωw)).elim
      · by_cases hwv : w <+: v
        · obtain ⟨L, hLcov, hLsum⟩ := cylMass_prefix_decomp hfin hsub hwv
          refine ⟨[some v], L.map some, ?_, ?_, ?_⟩
          · intro ω hω; exact Set.mem_iUnion₂.mpr ⟨some v, List.mem_cons_self, hω.2⟩
          · intro ω hω
            rcases Set.mem_iUnion₂.mp (hLcov hω) with ⟨z, hzL, hωz⟩
            exact Set.mem_iUnion₂.mpr ⟨some z, List.mem_map_of_mem hzL, hωz⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.map_map]
            have hmap : (L.map (cylMassOpt g ∘ some)).sum = (L.map (cylMass g)).sum := rfl
            rw [hmap]
            exact hLsum.le
        · refine ⟨[], [some w], ?_, ?_, by simp [cylMassOpt]⟩
          · intro ω ⟨hωw, hωv⟩
            rcases prefix_or_prefix_of_mem_cyl_inter hωw hωv with h1 | h2
            · exact (hwv h1).elim
            · exact (hvw h2).elim
          · intro ω hω; exact Set.mem_iUnion₂.mpr ⟨some w, List.mem_cons_self, hω.1⟩
  choose A B hAcov hBcov hABsum using hpiece
  have hTA : T ∩ cyl v ⊆ ⋃ j, ⋃ x ∈ A j, cylOpt x := by
    intro ω ⟨hωT, hωv⟩
    rcases Set.mem_iUnion.mp (hu hωT) with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hAcov j ⟨hj, hωv⟩⟩
  have hTB : T \ cyl v ⊆ ⋃ j, ⋃ x ∈ B j, cylOpt x := by
    intro ω ⟨hωT, hωnv⟩
    rcases Set.mem_iUnion.mp (hu hωT) with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hBcov j ⟨hj, hωnv⟩⟩
  have hmA : cylOuterMeasure hfin hsub (T ∩ cyl v) ≤ ∑' j, ((A j).map (cylMassOpt g)).sum := by
    calc cylOuterMeasure hfin hsub (T ∩ cyl v)
        ≤ cylOuterMeasure hfin hsub (⋃ j, ⋃ x ∈ A j, cylOpt x) :=
          (cylOuterMeasure hfin hsub).mono hTA
      _ ≤ ∑' j, cylOuterMeasure hfin hsub (⋃ x ∈ A j, cylOpt x) := measure_iUnion_le _
      _ ≤ ∑' j, ((A j).map (cylMassOpt g)).sum :=
          ENNReal.tsum_le_tsum fun j => cylOuterMeasure_biUnion_list_le hfin hsub (A j)
  have hmB : cylOuterMeasure hfin hsub (T \ cyl v) ≤ ∑' j, ((B j).map (cylMassOpt g)).sum := by
    calc cylOuterMeasure hfin hsub (T \ cyl v)
        ≤ cylOuterMeasure hfin hsub (⋃ j, ⋃ x ∈ B j, cylOpt x) :=
          (cylOuterMeasure hfin hsub).mono hTB
      _ ≤ ∑' j, cylOuterMeasure hfin hsub (⋃ x ∈ B j, cylOpt x) := measure_iUnion_le _
      _ ≤ ∑' j, ((B j).map (cylMassOpt g)).sum :=
          ENNReal.tsum_le_tsum fun j => cylOuterMeasure_biUnion_list_le hfin hsub (B j)
  calc cylOuterMeasure hfin hsub (T ∩ cyl v) + cylOuterMeasure hfin hsub (T \ cyl v)
      ≤ (∑' j, ((A j).map (cylMassOpt g)).sum) + (∑' j, ((B j).map (cylMassOpt g)).sum) :=
        add_le_add hmA hmB
    _ = ∑' j, (((A j).map (cylMassOpt g)).sum + ((B j).map (cylMassOpt g)).sum) :=
        ENNReal.tsum_add.symm
    _ ≤ ∑' j, cylMassOpt g (u j) := ENNReal.tsum_le_tsum hABsum

lemma cylOuterMeasure_borel_le_caratheodory {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true])) :
    (inferInstance : MeasurableSpace (ℕ → Bool)) ≤ (cylOuterMeasure hfin hsub).caratheodory := by
  rw [BorelSpace.measurable_eq (α := ℕ → Bool)]
  refine MeasurableSpace.generateFrom_le fun U hU => ?_
  rw [isOpen_eq_iUnion_cyl hU]
  exact MeasurableSet.iUnion fun w => cylOuterMeasure_isCaratheodory_cyl hfin hsub w.1

lemma cylOuterMeasure_cyl_eq {g : List Bool → ℝ≥0∞}
    (hfin : ∀ w, g w ≠ ⊤)
    (hsub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]))
    (v : List Bool) :
    cylOuterMeasure hfin hsub (cyl v) = cylMass g v := by
  apply le_antisymm (cylOuterMeasure_cylOpt_le hfin hsub (some v))
  change cylMass g v ≤
    ⨅ (u : ℕ → Option (List Bool)) (_ : cyl v ⊆ ⋃ j, cylOpt (u j)), ∑' j, cylMassOpt g (u j)
  refine le_iInf₂ fun u hu => ?_
  have hopen : ∀ j, IsOpen (cylOpt (u j)) := by
    intro j
    cases u j with
    | none => simp [cylOpt]
    | some w => exact cyl_isOpen w
  obtain ⟨F, hF⟩ := (cyl_isCompact v).elim_finite_subcover (fun j => cylOpt (u j)) hopen hu
  set M : ℕ := max v.length (F.sup fun j => match u j with | none => 0 | some w => w.length)
  have hvM : v.length ≤ M := le_max_left _ _
  let piece : ℕ → Finset (List Bool) := fun j =>
    match u j with
    | none => ∅
    | some w => wordsOfLenFrom w (M - w.length)
  have hsub_words : wordsOfLenFrom v (M - v.length) ⊆ F.biUnion piece := by
    intro z hz
    rcases (mem_wordsOfLenFrom_iff v (M - v.length) z).mp hz with ⟨hvz, hzlen⟩
    have hzM : z.length = M := by omega
    let ωz : ℕ → Bool := fun i => z.getD i false
    have hωz_z : ωz ∈ cyl z := by
      intro i hi
      simp [ωz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hωz_v : ωz ∈ cyl v := cyl_subset_of_prefix hvz hωz_z
    rcases Set.mem_iUnion₂.mp (hF hωz_v) with ⟨j, hjF, hj⟩
    refine Finset.mem_biUnion.mpr ⟨j, hjF, ?_⟩
    cases hxj : u j with
    | none => simp [hxj, cylOpt] at hj
    | some w =>
      have hωz_w : ωz ∈ cyl w := by simpa [hxj, cylOpt] using hj
      have hwM : w.length ≤ M := by
        have h1 : (match u j with | none => 0 | some x => x.length) ≤
            F.sup (fun k => match u k with | none => 0 | some x => x.length) :=
          Finset.le_sup (f := fun k => match u k with | none => 0 | some x => x.length) hjF
        rw [hxj] at h1
        exact h1.trans (le_max_right _ _)
      have hwz : w <+: z := by
        rcases prefix_or_prefix_of_mem_cyl_inter hωz_w hωz_z with h1 | h2
        · exact h1
        · have hlen_eq : w.length = z.length := le_antisymm (hzM ▸ hwM) h2.length_le
          rcases h2 with ⟨t, ht⟩
          have ht0 : t = [] := by
            have := congrArg List.length ht; simp [hlen_eq] at this; exact this
          rw [ht0, List.append_nil] at ht
          exact ht ▸ List.prefix_refl z
      dsimp only [piece]
      rw [hxj, mem_wordsOfLenFrom_iff]
      exact ⟨hwz, by omega⟩
  have hsum_piece : ∀ j ∈ F, ∑ z ∈ piece j, cylMass g z = cylMassOpt g (u j) := by
    intro j _
    dsimp only [piece]
    cases hxj : u j with
    | none => simp [cylMassOpt]
    | some w =>
      simpa [cylMassOpt] using sum_cylMass_wordsOfLenFrom hfin hsub w (M - w.length)
  have hsum_biUnion_le : ∀ S : Finset ℕ, ∑ z ∈ S.biUnion piece, cylMass g z ≤
      ∑ j ∈ S, ∑ z ∈ piece j, cylMass g z := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ z ∈ piece a ∪ s.biUnion piece, cylMass g z ≤
          (∑ z ∈ piece a, cylMass g z) + ∑ z ∈ s.biUnion piece, cylMass g z := by
        have h := Finset.sum_union_inter (s₁ := piece a) (s₂ := s.biUnion piece) (f := cylMass g)
        exact le_self_add.trans_eq h
      exact hunion.trans (add_le_add_right ih _)
  calc cylMass g v
      = ∑ z ∈ wordsOfLenFrom v (M - v.length), cylMass g z :=
        (sum_cylMass_wordsOfLenFrom hfin hsub v (M - v.length)).symm
    _ ≤ ∑ z ∈ F.biUnion piece, cylMass g z := Finset.sum_le_sum_of_subset hsub_words
    _ ≤ ∑ j ∈ F, ∑ z ∈ piece j, cylMass g z := hsum_biUnion_le F
    _ = ∑ j ∈ F, cylMassOpt g (u j) := Finset.sum_congr rfl hsum_piece
    _ ≤ ∑' j, cylMassOpt g (u j) := ENNReal.sum_le_tsum F

/-- **Compact Frostman Measure from Positive Cylinder Content**:
given a compact `K ⊆ ℕ → Bool` with `0 < cylContent s K`, produces a compact `K' = binEval '' K ⊆ ℝ`,
a Borel probability measure `μ` supported on `K'`, and `C > 0` such that
`μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)` for all `x ∈ ℝ` and `r > 0`. -/
theorem exists_compact_frostman_of_cylContent_pos {s : ℝ} (hs : 0 < s)
    {K : Set (ℕ → Bool)} (hK : IsCompact K) (hpos : 0 < cylContent s K) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ (binEval '' K)ᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ r : ℝ, 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  let g : List Bool → ℝ≥0∞ := fun w => cylContent s (K ∩ cyl w)
  have hg_fin : ∀ w, g w ≠ ⊤ := fun w =>
    ((cylContent_le_one s _).trans_lt ENNReal.one_lt_top).ne
  have hg_sub : ∀ w, g w ≤ g (w ++ [false]) + g (w ++ [true]) := fun w => by
    dsimp only [g]
    rw [cylContent_inter_cyl hs K w]
    exact min_le_right _ _
  let m : OuterMeasure (ℕ → Bool) := cylOuterMeasure hg_fin hg_sub
  have hle_car : (inferInstance : MeasurableSpace (ℕ → Bool)) ≤ m.caratheodory :=
    cylOuterMeasure_borel_le_caratheodory hg_fin hg_sub
  let μ₀ : Measure (ℕ → Bool) := m.toMeasure hle_car
  have hμ₀_cyl : ∀ w : List Bool, μ₀ (cyl w) = cylMass g w := fun w => by
    dsimp only [μ₀]
    rw [toMeasure_apply m hle_car (cyl_isOpen w).measurableSet]
    exact cylOuterMeasure_cyl_eq hg_fin hg_sub w
  have hg_nil : g [] = cylContent s K := by simp [g, cyl_nil]
  have hμ₀_univ : μ₀ Set.univ = cylContent s K := by
    rw [← cyl_nil, hμ₀_cyl [], cylMass_nil, hg_nil]
  have hμ₀_compl : μ₀ Kᶜ = 0 := by
    rw [isOpen_eq_iUnion_cyl hK.isClosed.isOpen_compl]
    apply le_antisymm _ (by simp)
    refine (measure_iUnion_le _).trans ?_
    have hzero_each : ∀ w : {w : List Bool // cyl w ⊆ Kᶜ}, μ₀ (cyl w.1) = 0 := by
      intro w
      rw [hμ₀_cyl w.1]
      have hdisj : K ∩ cyl w.1 = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact w.2 h2 h1
      have hgw0 : g w.1 = 0 := by dsimp only [g]; rw [hdisj, cylContent_empty]
      exact nonpos_iff_eq_zero.mp ((cylMass_le_g hg_fin hg_sub w.1).trans_eq hgw0)
    simp [hzero_each]
  have hK_fin : cylContent s K ≠ ⊤ := ((cylContent_le_one s K).trans_lt ENNReal.one_lt_top).ne
  let μ₁ : Measure (ℕ → Bool) := (cylContent s K)⁻¹ • μ₀
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    constructor
    simp [μ₁, hμ₀_univ, ENNReal.inv_mul_cancel hpos.ne' hK_fin]
  have hμ₁_compl : μ₁ Kᶜ = 0 := by
    simp [μ₁, hμ₀_compl]
  let μ : Measure ℝ := μ₁.map binEval
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [Measure.map_apply binEval_continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have hμ_compl : μ (binEval '' K)ᶜ = 0 := by
    have hmeas : MeasurableSet (binEval '' K)ᶜ :=
      (hK.image binEval_continuous).isClosed.measurableSet.compl
    rw [Measure.map_apply binEval_continuous.measurable hmeas]
    refine measure_mono_null ?_ hμ₁_compl
    intro ω hω hωK
    exact hω ⟨ω, hωK, rfl⟩
  set C : ℝ := 5 * (2 : ℝ) ^ s / (cylContent s K).toReal
  have hK_toReal_pos : 0 < (cylContent s K).toReal := ENNReal.toReal_pos hpos.ne' hK_fin
  have hK_toReal_le1 : (cylContent s K).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (cylContent_le_one s K)
  have hC_pos : 0 < C := div_pos (by positivity) hK_toReal_pos
  have hC_ge1 : 1 ≤ C := by
    have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
    rw [le_div_iff₀ hK_toReal_pos]
    nlinarith
  refine ⟨μ, hμ_prob, hμ_compl, C, hC_pos, fun x r hr => ?_⟩
  by_cases hr1 : 1 ≤ r
  · have h1le : (1 : ℝ) ≤ C * r ^ s := by
      have hrs : (1 : ℝ) ≤ r ^ s := Real.one_le_rpow hr1 hs.le
      nlinarith
    calc μ (Metric.closedBall x r)
        ≤ μ Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C * r ^ s) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h1le
  · push Not at hr1
    have h1div_gt1 : 1 < 1 / r := (one_lt_div hr).mpr hr1
    have hlog_pos : 0 < Real.log (1 / r) / Real.log 2 :=
      div_pos (Real.log_pos h1div_gt1) (Real.log_pos (by norm_num))
    set k : ℕ := Nat.floor (Real.log (1 / r) / Real.log 2)
    have hk_le : (k : ℝ) ≤ Real.log (1 / r) / Real.log 2 := Nat.floor_le hlog_pos.le
    have hk_gt : Real.log (1 / r) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    -- Deduce `2^k ≤ 1/r < 2^(k+1)`, i.e. `r ≤ 2^(-k) < 2*r`.
    have h2k_le : (2 : ℝ) ^ k ≤ 1 / r := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (1 / r) := (le_div_iff₀ hlog2_pos).mp hk_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos (by norm_num),
        Real.rpow_natCast] at h2
      exact h2
    have h1div_lt : 1 / r < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log (1 / r) < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hk_gt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos (by norm_num)] at h2
      have h3 : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1)]; push_cast; rfl
      rwa [h3] at h2
    have h2negk_lt : (2 : ℝ) ^ (-(k : ℤ)) < 2 * r := by
      have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul : 1 < (2 : ℝ) ^ (k + 1) * r := by
        rwa [div_lt_iff₀ hr] at h1div_lt
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ hpos2k (by positivity)]
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [hpow] at hmul
      rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have hr_mul_2k : r * (2 : ℝ) ^ k ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2k_le hr.le
      rw [mul_one_div_cancel hr.ne'] at this
      exact this
    -- Cover `binEval ⁻¹' closedBall x r` by at most 5 cylinders of length `k`.
    let m0 : ℤ := Int.floor ((x - r) * (2 : ℝ) ^ k) - 1
    let wordsK : Finset (List Bool) :=
      Finset.univ.image (fun f : Fin k → Bool => List.ofFn f)
    let S : Finset (List Bool) :=
      wordsK.filter fun w => m0 ≤ (binNat w : ℤ) ∧ (binNat w : ℤ) ≤ m0 + 4
    have hScard : S.card ≤ 5 := by
      have hinj : Set.InjOn (fun w : List Bool => (binNat w : ℤ)) (S : Set (List Bool)) := by
        intro u hu v hv heq
        have hu_len : u.length = k := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨f, _, rfl⟩; simp
        have hv_len : v.length = k := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨f, _, rfl⟩; simp
        exact binNat_injective_of_length_eq (hu_len.trans hv_len.symm) (Int.ofNat.inj heq)
      have himg_sub : S.image (fun w => (binNat w : ℤ)) ⊆ Finset.Icc m0 (m0 + 4) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hwS, rfl⟩
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hwS).2
      calc S.card = (S.image (fun w => (binNat w : ℤ))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc m0 (m0 + 4)).card := Finset.card_le_card himg_sub
        _ = 5 := by rw [Int.card_Icc]; omega
    have hcov : binEval ⁻¹' Metric.closedBall x r ⊆ ⋃ w ∈ S, cyl w := by
      intro ω hω
      rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, abs_le] at hω
      let w : List Bool := List.ofFn (fun i : Fin k => ω i.1)
      have hw_len : w.length = k := by simp [w]
      have hωw : ω ∈ cyl w := by intro i hi; simp [w]
      have hIcc := binEval_mem_Icc_of_mem_cyl hωw
      rw [binPrefix_eq_binNat, hw_len] at hIcc
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hinv2k : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ k = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ h2k_pos.ne']
      have hlow : (binNat w : ℝ) ≤ binEval ω * (2 : ℝ) ^ k := by
        have := mul_le_mul_of_nonneg_right hIcc.1 h2k_pos.le
        rwa [mul_assoc, hinv2k, mul_one] at this
      have hhigh : binEval ω * (2 : ℝ) ^ k ≤ (binNat w : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_right hIcc.2 h2k_pos.le
        rwa [add_mul, mul_assoc, hinv2k, mul_one] at this
      have hm0_le : (m0 : ℝ) ≤ (x - r) * (2 : ℝ) ^ k - 1 := by
        dsimp only [m0]; push_cast
        linarith [Int.floor_le ((x - r) * (2 : ℝ) ^ k)]
      have hm0_gt : (x - r) * (2 : ℝ) ^ k - 2 < (m0 : ℝ) := by
        dsimp only [m0]; push_cast
        linarith [Int.lt_floor_add_one ((x - r) * (2 : ℝ) ^ k)]
      have hbx_ge : x - r ≤ binEval ω := by linarith [hω.1]
      have hbx_le : binEval ω ≤ x + r := by linarith [hω.2]
      have hlow_m0 : (m0 : ℝ) ≤ (binNat w : ℝ) := by
        have h1 : (x - r) * (2 : ℝ) ^ k ≤ binEval ω * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hbx_ge h2k_pos.le
        linarith
      have hhigh_m0 : (binNat w : ℝ) < (m0 : ℝ) + 5 := by
        have h1 : binEval ω * (2 : ℝ) ^ k ≤ (x + r) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hbx_le h2k_pos.le
        have h2 : (x + r) * (2 : ℝ) ^ k = (x - r) * (2 : ℝ) ^ k + 2 * (r * (2 : ℝ) ^ k) := by ring
        linarith
      have hm0_int_le : m0 ≤ (binNat w : ℤ) := by exact_mod_cast hlow_m0
      have hm0_int_hi : (binNat w : ℤ) ≤ m0 + 4 := by
        have hlt5 : (binNat w : ℤ) < m0 + 5 := by exact_mod_cast hhigh_m0
        omega
      refine Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨?_, hm0_int_le, hm0_int_hi⟩, hωw⟩
      exact Finset.mem_image.mpr ⟨fun i : Fin k => ω i.1, Finset.mem_univ _, rfl⟩
    have hball_meas : μ (Metric.closedBall x r) = μ₁ (binEval ⁻¹' Metric.closedBall x r) :=
      Measure.map_apply binEval_continuous.measurable Metric.isClosed_closedBall.measurableSet
    rw [hball_meas]
    have hterm_le : ∀ w ∈ S, μ₁ (cyl w) ≤ (cylContent s K)⁻¹ * ENNReal.ofReal ((2 * r) ^ s) := by
      intro w hwS
      have hw_len : w.length = k := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hwS).1 with ⟨f, _, rfl⟩; simp
      have hμ₁_w : μ₁ (cyl w) ≤ (cylContent s K)⁻¹ * cylWeight s (some w) := by
        simp only [μ₁, Measure.smul_apply, smul_eq_mul, hμ₀_cyl w]
        refine mul_le_mul_right ?_ _
        exact (cylMass_le_g hg_fin hg_sub w).trans
          ((cylContent_mono Set.inter_subset_right).trans (cylContent_cyl_le s w))
      refine hμ₁_w.trans (mul_le_mul_right ?_ _)
      dsimp only [cylWeight]
      rw [hw_len]
      apply ENNReal.ofReal_le_ofReal
      have hrew : (2 : ℝ) ^ (-s * (k : ℝ)) = ((2 : ℝ) ^ (-(k : ℤ))) ^ s := by
        rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity) h2negk_lt.le hs.le
    calc μ₁ (binEval ⁻¹' Metric.closedBall x r)
        ≤ μ₁ (⋃ w ∈ S, cyl w) := measure_mono hcov
      _ ≤ ∑ w ∈ S, μ₁ (cyl w) := measure_biUnion_finset_le S cyl
      _ ≤ ∑ _w ∈ S, ((cylContent s K)⁻¹ * ENNReal.ofReal ((2 * r) ^ s)) :=
          Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ≥0∞) * ((cylContent s K)⁻¹ * ENNReal.ofReal ((2 * r) ^ s)) := by
          simp
      _ ≤ (5 : ℝ≥0∞) * ((cylContent s K)⁻¹ * ENNReal.ofReal ((2 * r) ^ s)) :=
          mul_le_mul_left (Nat.cast_le.mpr hScard) _
      _ = ENNReal.ofReal (C * r ^ s) := by
          have h1 : (cylContent s K)⁻¹ = ENNReal.ofReal ((cylContent s K).toReal)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hK_toReal_pos, ENNReal.ofReal_toReal hK_fin]
          rw [h1, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hr.le]
          dsimp only [C]
          field_simp [hK_toReal_pos.ne']

/- ## Section 5: Edgar–Miller (2003) — Main Unconditional Theorem -/

/-- **Edgar–Miller (2003), Theorem**: every analytic subring `R` of `ℝ` is either all of `ℝ`
(`R = ⊤`) or has Hausdorff dimension `0` (`dimH (R : Set ℝ) = 0`).

This completely and unconditionally proves `Erdos1154.erdos_1154.variants.analytic_ring`. -/
theorem erdos_1154_analytic_ring {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ)) :
    R = ⊤ ∨ dimH (R : Set ℝ) = 0 := by
  by_cases h0 : dimH (R : Set ℝ) = 0
  · exact Or.inr h0
  · left
    -- Step 1: Pick `s > 0` strictly below `dimH (R : Set ℝ) ≤ 1`, so `μH[s] R = ⊤ > 0`.
    have hdim_pos : 0 < dimH (R : Set ℝ) := pos_iff_ne_zero.mpr h0
    have hdim_le1 : dimH (R : Set ℝ) ≤ 1 := by
      calc dimH (R : Set ℝ) ≤ dimH (Set.univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = 1 := Real.dimH_univ
    have hdim_fin : dimH (R : Set ℝ) ≠ ⊤ := (hdim_le1.trans_lt ENNReal.one_lt_top).ne
    set s : ℝ := (dimH (R : Set ℝ)).toReal / 2
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact half_pos (ENNReal.toReal_pos h0 hdim_fin)
    have hs_lt_dim : ENNReal.ofReal s < dimH (R : Set ℝ) := by
      have hd_pos : 0 < (dimH (R : Set ℝ)).toReal := ENNReal.toReal_pos h0 hdim_fin
      rw [← ENNReal.ofReal_toReal hdim_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by dsimp only [s]; linarith)
    have hμH_R : 0 < μH[s] (R : Set ℝ) := by
      let snn : ℝ≥0 := Real.toNNReal s
      have hsnn_coe : (snn : ℝ) = s := Real.coe_toNNReal s hs_pos.le
      have hsnn_lt : (snn : ℝ≥0∞) < dimH (R : Set ℝ) := by
        rwa [ENNReal.ofReal] at hs_lt_dim
      have htop : μH[(snn : ℝ)] (R : Set ℝ) = ⊤ := hausdorffMeasure_of_lt_dimH hsnn_lt
      rw [hsnn_coe] at htop
      rw [htop]
      exact ENNReal.zero_lt_top
    -- Step 2: Restrict to a unit interval `[m, m + 1]` and translate into `A := R ∩ [0, 1]`.
    have hR_cov : (R : Set ℝ) = ⋃ m : ℤ, ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro hx
        refine ⟨Int.floor x, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
      · rintro ⟨m, hx, _⟩; exact hx
    have hex_m : ∃ m : ℤ, 0 < μH[s] ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1)) := by
      by_contra hall
      push Not at hall
      have hzero : ∀ m : ℤ, μH[s] ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1)) = 0 := fun m =>
        nonpos_iff_eq_zero.mp (hall m)
      have hR0 : μH[s] (R : Set ℝ) = 0 := by
        rw [hR_cov]
        exact nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans (by simp [hzero]))
      exact hμH_R.ne' hR0
    rcases hex_m with ⟨m, hm_pos⟩
    let A : Set ℝ := (R : Set ℝ) ∩ Icc (0 : ℝ) 1
    have hA_μH : 0 < μH[s] A := by
      let T : ℝ → ℝ := fun x => x - (m : ℝ)
      have hT_iso : Isometry T := Isometry.of_dist_eq fun x y => by simp [T, Real.dist_eq]
      have hT_sub : T '' ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1)) ⊆ A := by
        rintro _ ⟨x, ⟨hxR, hx1, hx2⟩, rfl⟩
        have hmR : (m : ℝ) ∈ R := intCast_mem R m
        refine ⟨R.sub_mem hxR hmR, ?_, ?_⟩
        · dsimp only [T]; linarith
        · dsimp only [T]; linarith
      have himg : μH[s] (T '' ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1))) =
          μH[s] ((R : Set ℝ) ∩ Icc (m : ℝ) ((m : ℝ) + 1)) :=
        hT_iso.hausdorffMeasure_image (Or.inl hs_pos.le) _
      exact lt_of_lt_of_le (himg ▸ hm_pos) (measure_mono hT_sub)
    -- Step 3: Pull `A` back along `binEval` to an analytic set `Ã ⊆ ℕ → Bool` with `cylContent s Ã > 0`.
    have hA_analytic : AnalyticSet A := by
      have hA_eq : A = ⋂ b : Bool, if b then (R : Set ℝ) else Icc (0 : ℝ) 1 := by
        ext x; simp [A, Bool.forall_bool, and_comm]
      rw [hA_eq]
      refine AnalyticSet.iInter fun b => ?_
      cases b
      · exact isClosed_Icc.analyticSet
      · exact hR
    let Apre : Set (ℕ → Bool) := binEval ⁻¹' A
    have hApre_analytic : AnalyticSet Apre := by
      have hAne : A ≠ ∅ := by
        intro h; rw [h, measure_empty] at hA_μH; exact lt_irrefl 0 hA_μH
      rw [AnalyticSet] at hA_analytic
      rcases hA_analytic with h0 | ⟨f, hf_cont, hf_range⟩
      · exact (hAne h0).elim
      · let toBool : (ℕ → ℕ) → (ℕ → Bool) := fun α n => decide (α n = 1)
        have htoBool_cont : Continuous toBool := by
          refine continuous_pi fun n => ?_
          exact (continuous_of_discreteTopology (f := fun k : ℕ => decide (k = 1))).comp
            (continuous_apply n)
        let Γ : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | binEval (toBool p.1) = f p.2}
        have hΓ_closed : IsClosed Γ :=
          isClosed_eq ((binEval_continuous.comp htoBool_cont).comp continuous_fst)
            (hf_cont.comp continuous_snd)
        have hΓ_an : AnalyticSet Γ := hΓ_closed.analyticSet
        have hproj : (toBool ∘ Prod.fst) '' Γ = Apre := by
          ext ω
          simp only [Set.mem_image, Function.comp_apply, Prod.exists, Γ, Set.mem_ofPred_eq,
            Apre, Set.mem_preimage]
          constructor
          · rintro ⟨β, α, heq, rfl⟩
            rw [heq, ← hf_range]
            exact Set.mem_range_self α
          · intro hω
            rw [← hf_range] at hω
            rcases hω with ⟨α, hα⟩
            let β : ℕ → ℕ := fun n => if ω n then 1 else 0
            have hβ : toBool β = ω := by
              funext n
              dsimp only [toBool, β]
              by_cases h : ω n = true <;> simp [h]
            exact ⟨β, α, by rw [hβ, hα], hβ⟩
        rw [← hproj]
        exact hΓ_an.image_of_continuous (htoBool_cont.comp continuous_fst)
    have hbin_img : binEval '' Apre = A := by
      ext y
      simp only [Set.mem_image, Apre, Set.mem_preimage]
      constructor
      · rintro ⟨ω, hω, rfl⟩; exact hω
      · intro hy
        obtain ⟨ω, hω⟩ := binEval_surj_Icc y hy.2
        exact ⟨ω, hω.symm ▸ hy, hω⟩
    have hApre_pos : 0 < cylContent s Apre :=
      cylContent_pos_of_hausdorffMeasure_pos hs_pos (hbin_img.symm ▸ hA_μH)
    -- Step 4: Choquet capacitability + Frostman measure on compact `K' ⊆ A ⊆ R`.
    obtain ⟨K, hK_sub, hK_comp, hK_pos⟩ :=
      exists_isCompact_subset_cylContent_pos hs_pos hApre_analytic hApre_pos
    obtain ⟨μ, hμ_prob, hμ_compl, C, hC_pos, hfrost⟩ :=
      exists_compact_frostman_of_cylContent_pos hs_pos hK_comp hK_pos
    let K' : Set ℝ := binEval '' K
    have hK'_comp : IsCompact K' := hK_comp.image binEval_continuous
    have hK'_sub : K' ⊆ (R : Set ℝ) := by
      rintro _ ⟨ω, hωK, rfl⟩
      exact (hK_sub hωK).1
    -- Step 5: Gaussian Marstrand projection yields `a : Fin n → ℝ` with `volume (π_a(K'^n)) > 0`.
    obtain ⟨n, a, hvol_pos⟩ :=
      exists_linear_proj_pos_volume_of_frostman hK'_comp hμ_compl hs_pos hC_pos hfrost
    -- Step 6: Steinhaus theorem shows the additive subgroup `∑ a_i R` is all of `ℝ`.
    let G : AddSubgroup ℝ :=
      { carrier := {y : ℝ | ∃ r : Fin n → R, ∑ i : Fin n, a i * (r i : ℝ) = y}
        zero_mem' := ⟨fun _ => 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨r1, rfl⟩ ⟨r2, rfl⟩
          refine ⟨fun i => r1 i + r2 i, ?_⟩
          simp [mul_add, Finset.sum_add_distrib]
        neg_mem' := by
          rintro _ ⟨r1, rfl⟩
          refine ⟨fun i => -r1 i, ?_⟩
          simp [Finset.sum_neg_distrib] }
    let E : Set ℝ := (fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) '' (Set.univ.pi fun _ => K')
    have hE_comp : IsCompact E := by
      refine (isCompact_univ_pi fun _ => hK'_comp).image ?_
      exact continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i)
    have hE_sub : E ⊆ (G : Set ℝ) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun i => ⟨x i, hK'_sub (hx i trivial)⟩, rfl⟩
    have hG_top : G = ⊤ :=
      addSubgroup_eq_top_of_compact_pos_volume hE_comp hE_sub hvol_pos
    -- Step 7: Artin–Schreier collapse (`subring_eq_top_of_linear_surj`) concludes `R = ⊤`.
    have hsurj : Function.Surjective (fun r : Fin n → R => ∑ i : Fin n, a i * (r i : ℝ)) := by
      intro y
      have hy : y ∈ G := by rw [hG_top]; trivial
      exact hy
    exact subring_eq_top_of_linear_surj hsurj

end Erdos1154Partial
