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

public import Green84UltraflatMod.KatzBound
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Positivity

/-!
# Bose–Chowla Construction for Modular Ultraflat Sets

Constructs subsets $A_q \subset \mathbb{Z}/q\mathbb{Z}$ for $q = p^3 - 1$ ($p \ge 3$ prime)
as discrete logarithms of the affine line $\mathbb{F}_p + \alpha \subset \mathbb{F}_{p^3}^\times$
and applies `Green84Proof.katz_char_sum_bound` to establish
`Green84.ultraflat_mod_proof`.
-/

@[expose] public section

open Filter
open scoped ExponentialSum Finset Topology

namespace Green84

section
open scoped Classical

private lemma transport_card_and_fourier {q1 q2 : ℕ} (h : q1 = q2) (B : Finset (ZMod q1)) :
    #(h ▸ B) = #B ∧ ∀ r : ZMod q2, r ≠ 0 → ∃ r' : ZMod q1, r' ≠ 0 ∧ fourierMod (h ▸ B) r = fourierMod B r' := by
  subst h
  exact ⟨rfl, fun r hr => ⟨r, hr, rfl⟩⟩

/-- For every prime `p ≥ 3`, there exists a subset `A ⊆ ZMod (p^3 - 1)` of cardinality `p`
    whose nontrivial Fourier coefficients all have norm at most `2 * √p`. -/
private lemma exists_ultraflat_subset_for_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ A : Finset (ZMod (p ^ 3 - 1)),
      A.card = p ∧
      ∀ r : ZMod (p ^ 3 - 1), r ≠ 0 → ‖fourierMod A r‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p 3) := Fintype.ofFinite _
  set q := p ^ 3 - 1 with hq_def
  have hq_ge : 26 ≤ q := by
    have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    omega
  have : NeZero q := ⟨by omega⟩
  have hK_card : Fintype.card (GaloisField p 3) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 3 (by norm_num)
  have hKu_card : Fintype.card (GaloisField p 3)ˣ = q := by
    rw [Fintype.card_units, hK_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 3)ˣ)
  have hord : orderOf g = q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu_card]
  have hgq : g ^ q = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  -- Discrete log equivalence `gPow : ZMod q ≃ (GaloisField p 3)ˣ`.
  let gPowFun : ZMod q → (GaloisField p 3)ˣ := fun k => g ^ k.val
  have hgPow_inj : Function.Injective gPowFun := by
    intro a b hab
    have hlt_le : ∀ u v : ZMod q, u.val ≤ v.val → g ^ u.val = g ^ v.val → u = v := by
      intro u v huv heq
      have hpow : g ^ (v.val - u.val) = 1 := by
        have h1 : g ^ u.val * g ^ (v.val - u.val) = g ^ u.val * 1 := by
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' huv]; exact heq.symm
        exact mul_left_cancel h1
      have hdvd : q ∣ v.val - u.val := by
        have h1 : orderOf g ∣ v.val - u.val := orderOf_dvd_of_pow_eq_one hpow
        rwa [hord] at h1
      have hzero : v.val - u.val = 0 := by
        rcases hdvd with ⟨c, hc⟩
        have hv : v.val < q := v.val_lt
        rcases Nat.eq_zero_or_pos c with rfl | hc_pos
        · simpa using hc
        · have : q ≤ q * c := Nat.le_mul_of_pos_right q hc_pos
          omega
      have hval_eq : u.val = v.val := by omega
      exact (ZMod.val_injective q) hval_eq
    rcases le_total a.val b.val with h | h
    · exact hlt_le a b h hab
    · exact (hlt_le b a h hab.symm).symm
  have hcard_eq : Fintype.card (ZMod q) = Fintype.card (GaloisField p 3)ˣ := by
    rw [ZMod.card, hKu_card]
  let gPow : ZMod q ≃ (GaloisField p 3)ˣ :=
    Equiv.ofBijective gPowFun ((Fintype.bijective_iff_injective_and_card gPowFun).mpr ⟨hgPow_inj, hcard_eq⟩)
  have hgPow_add : ∀ a b : ZMod q, gPow (a + b) = gPow a * gPow b := by
    intro a b
    change g ^ (a + b).val = g ^ a.val * g ^ b.val
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) q
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hgq, one_pow, one_mul]
  let dlog : (GaloisField p 3)ˣ → ZMod q := gPow.symm
  have hdlog_mul : ∀ u v : (GaloisField p 3)ˣ, dlog (u * v) = dlog u + dlog v := by
    intro u v
    apply gPow.injective
    rw [Equiv.apply_symm_apply, hgPow_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hdlog_one : dlog 1 = 0 := by
    apply gPow.injective
    rw [Equiv.apply_symm_apply]
    symm
    change g ^ (0 : ZMod q).val = 1
    simp
  have hdlog_g : dlog g = 1 := by
    apply gPow.injective
    rw [Equiv.apply_symm_apply]
    symm
    change g ^ (1 : ZMod q).val = g
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one q, pow_one]
  -- Every `algebraMap (ZMod p) (GaloisField p 3) x + g` is nonzero!
  let α : GaloisField p 3 := (g : GaloisField p 3)
  have hα_ne : α ≠ 0 := g.ne_zero
  have hx_add_ne : ∀ x : ZMod p, algebraMap (ZMod p) (GaloisField p 3) x + α ≠ 0 := by
    intro x h0
    have h1 : Green84Proof.basisEquivGF3 p g hord (0, 1, x) =
        Green84Proof.basisEquivGF3 p g hord (0, 0, 0) := by
      simp only [Green84Proof.basisEquivGF3_apply, map_zero, zero_mul, zero_add, map_one, one_mul]
      simpa only [add_comm, α] using h0
    have h2 := (Green84Proof.basisEquivGF3 p g hord).injective h1
    have h3 : (1 : ZMod p) = 0 := congrArg (fun t => t.2.1) h2
    exact one_ne_zero h3
  let emb : ZMod p → ZMod q := fun x =>
    dlog (Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) x + α) (hx_add_ne x))
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h1 : Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) x + α) (hx_add_ne x) =
        Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) y + α) (hx_add_ne y) :=
      gPow.symm.injective hxy
    have h2 : algebraMap (ZMod p) (GaloisField p 3) x + α =
        algebraMap (ZMod p) (GaloisField p 3) y + α := congrArg Units.val h1
    exact (algebraMap (ZMod p) (GaloisField p 3)).injective (add_right_cancel h2)
  refine ⟨Finset.univ.image emb, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, ZMod.card]
  · intro r hr
    let χ : GaloisField p 3 → ℂ := fun z =>
      if hz : z = 0 then 0 else e (((dlog (Units.mk0 z hz) * r).val : ℝ) / q)
    have hχ0 : χ 0 = 0 := by simp [χ]
    have hχ1 : χ 1 = 1 := by
      simp only [χ, one_ne_zero, ↓reduceDIte]
      have hu : Units.mk0 (1 : GaloisField p 3) one_ne_zero = 1 := by ext; rfl
      rw [hu, hdlog_one, zero_mul, ZMod.val_zero, Nat.cast_zero, zero_div]
      exact Green84Proof.additiveChar_zero
    have hχ_mul : ∀ a b, χ (a * b) = χ a * χ b := by
      intro a b
      by_cases ha : a = 0
      · subst ha; simp [hχ0]
      · by_cases hb : b = 0
        · subst hb; simp [hχ0]
        · have hab : a * b ≠ 0 := mul_ne_zero ha hb
          simp only [χ, ha, hb, hab, ↓reduceDIte]
          have hu : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := by ext; rfl
          rw [hu, hdlog_mul, add_mul]
          exact Green84Proof.additiveChar_zmod_add _ _
    have hχ_norm : ∀ z : GaloisField p 3, z ≠ 0 → ‖χ z‖ = 1 := by
      intro z hz
      simp only [χ, hz, ↓reduceDIte]
      exact Green84Proof.norm_additiveChar _
    have hχ_nt : ∃ a : GaloisField p 3, a ≠ 0 ∧ χ a ≠ 1 := by
      refine ⟨α, hα_ne, ?_⟩
      simp only [χ, hα_ne, ↓reduceDIte]
      have hu : Units.mk0 α hα_ne = g := by ext; rfl
      rw [hu, hdlog_g, one_mul]
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr ((ZMod.val_eq_zero r).mp h0))
      have hr_lt : r.val < q := r.val_lt
      have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      apply Green84Proof.additiveChar_ne_one_of_pos_lt_one
      · exact div_pos (Nat.cast_pos.mpr hr_pos) hq_rpos
      · rw [div_lt_one hq_rpos]; exact_mod_cast hr_lt
    have hf_eq : fourierMod (Finset.univ.image emb) r =
        ∑ x : ZMod p, χ (algebraMap (ZMod p) (GaloisField p 3) x + α) := by
      dsimp only [fourierMod]
      rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [χ, hx_add_ne x, ↓reduceDIte, emb]
    rw [hf_eq]
    exact Green84Proof.katz_char_sum_bound p g hord χ hχ0 hχ1 hχ_mul hχ_norm hχ_nt

/--
[Gr24]: "I am not sure if it known whether or not there exists, for infinitely many $q$, a subset
$A \subset \mathbb{Z}/q\mathbb{Z}$ of size $\sim q^{1/3}$, all of whose nontrivial Fourier
coefficients have size $O(q^{1/6})$."

We read $\sim$ as asymptotic equality, $|A_q| / q^{1/3} \to 1$ as $q \to \infty$ in an infinite set
$Q$, and the $O(q^{1/6})$ bound as uniform in $q \in Q$. [Gr24] notes that $O(q^{1/6} \log q)$
follows easily from a random construction.
-/
theorem ultraflat_mod_proof :
    ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
  let Q : Set ℕ := {q : ℕ | ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1}
  have hQ_inf : Q.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 3 + 1)
    have hp3 : 3 ≤ p := by omega
    have hgt : N < p ^ 3 - 1 := by
      have hpN : N + 1 ≤ p := by omega
      have hp3_eq : p ^ 3 = p * p * p := by ring
      have hlt : p + 1 < p ^ 3 := by nlinarith
      omega
    exact ⟨p ^ 3 - 1, ⟨p, hp_prime, hp3, rfl⟩, hgt⟩
  -- For each `q ∈ Q`, choose `A q` from `exists_ultraflat_subset_for_prime`.
  let A : (q : ℕ) → Finset (ZMod q) := fun q =>
    if hq : q ∈ Q then
      let p := hq.choose
      have hp : p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 := hq.choose_spec
      hp.2.2.symm ▸ (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose
    else ∅
  have hA_props : ∀ q (hq : q ∈ Q),
      let p := hq.choose
      p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 ∧
      #(A q) = p ∧
      ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ 2 * Real.sqrt (p : ℝ) := by
    intro q hq
    set p := hq.choose
    have hp : p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 := hq.choose_spec
    have hex := (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose_spec
    have htr := transport_card_and_fourier hp.2.2.symm (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose
    have hAq : A q = hp.2.2.symm ▸ (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose := by
      simp only [A, hq, ↓reduceDIte]
    refine ⟨hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
    · rw [hAq, htr.1, hex.1]
    · intro r hr
      rw [hAq]
      rcases htr.2 r hr with ⟨r', hr', heq⟩
      rw [heq]
      exact hex.2 r' hr'
  refine ⟨Q, hQ_inf, 3, A, ?_, ?_⟩
  · -- Prove `Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ (1 / 3)) (atTop ⊓ Filter.principal Q) (𝓝 1)`.
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / ε) + 1, fun q hq_ge hq => ?_⟩
    rcases hA_props q hq with ⟨_, hp3, hq_eq, hcard, _⟩
    set p := hq.choose
    have hq_ge26 : 26 ≤ q := by
      have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                  _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      omega
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq_rpos _
    set x : ℝ := (p : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3)
    have hx_cube : x ^ 3 = 1 + 1 / (q : ℝ) := by
      dsimp only [x]
      rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul hq_rpos.le]
      norm_num
      have hp3_eq : (p : ℝ) ^ 3 = (q : ℝ) + 1 := by
        have : p ^ 3 = q + 1 := by omega
        exact_mod_cast this
      rw [hp3_eq, add_div, div_self hq_rpos.ne', one_div]
    have hx_ge1 : 1 ≤ x := by
      have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg p) hqr_pos.le
      have h1 : (1 : ℝ) ^ 3 ≤ x ^ 3 := by rw [one_pow, hx_cube]; linarith [div_pos one_pos hq_rpos]
      exact (pow_le_pow_iff_left₀ (by norm_num) hx_nn (by norm_num : 3 ≠ 0)).mp h1
    have hsub_le : x - 1 ≤ 1 / (q : ℝ) := by
      have hfac : (x - 1) * (x ^ 2 + x + 1) = 1 / (q : ℝ) := by
        have : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
        rw [this, hx_cube]; ring
      have hge1 : 1 ≤ x ^ 2 + x + 1 := by nlinarith
      nlinarith
    rw [Real.dist_eq, hcard, abs_of_nonneg (by linarith : 0 ≤ x - 1)]
    have hceil : 1 / ε < (q : ℝ) := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
      linarith
    have hinv : 1 / (q : ℝ) < ε := by
      rw [div_lt_iff₀ hq_rpos]
      have hmul := (div_lt_iff₀ hε).mp hceil
      linarith
    linarith
  · -- Prove `∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ 3 * q ^ (1 / 6)`.
    intro q hq r hr
    rcases hA_props q hq with ⟨_, hp3, hq_eq, _, hbound⟩
    set p := hq.choose
    refine le_trans (hbound r hr) ?_
    have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ge26 : 26 ≤ q := by
      have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                  _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      omega
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLHS_nn : 0 ≤ 2 * Real.sqrt (p : ℝ) := by positivity
    have hRHS_nn : 0 ≤ 3 * (q : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    rw [← pow_le_pow_iff_left₀ hLHS_nn hRHS_nn (by norm_num : 6 ≠ 0)]
    have hL6 : (2 * Real.sqrt (p : ℝ)) ^ 6 = 64 * (p : ℝ) ^ 3 := by
      have hsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_rpos.le
      calc (2 * Real.sqrt (p : ℝ)) ^ 6 = 64 * ((Real.sqrt (p : ℝ)) ^ 2) ^ 3 := by ring
        _ = 64 * (p : ℝ) ^ 3 := by rw [hsq]
    have hR6 : (3 * (q : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 729 * (q : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 6,
        ← Real.rpow_mul hq_rpos.le]
      norm_num
    rw [hL6, hR6]
    have hp3_eq : (p : ℝ) ^ 3 = (q : ℝ) + 1 := by
      have : p ^ 3 = q + 1 := by omega
      exact_mod_cast this
    have hq_r26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    linarith


end

end Green84
