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

public import Green55.Sec2Hermitian

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/- ### Section 3: Near-Equality Stability (Appendix A)

We establish Wrigley's Appendix A stability theorem directly in reflected coordinates:
if a 1-bounded function `f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ` (for an odd prime `p ≠ 2`) has directional
cube average `cubeAvg f` close to `1`, then `f` is close in `L²` to a structured test phase
`u x * v y * w (x - y) * ZMod.stdAddChar (B x y)`.
We also prove the coset-product restriction (Corollary A.4) for any subspace `H ≤ 𝔽ₚⁿ`. -/
section NearEqualityStability

open scoped BigOperators Matrix ComplexOrder

/- #### Character and Phase Helpers -/

lemma norm_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : (2 * ↑Real.pi * Complex.I * ↑a.val / ↑p : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [h1, mul_inv_cancel₀ hne])

lemma stdAddChar_injective {p : ℕ} [NeZero p] :
    Function.Injective (ZMod.stdAddChar (N := p)) := by
  intro a b hab
  have hsub : ZMod.stdAddChar (a - b) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hab]
    have hne : ZMod.stdAddChar b ≠ 0 := by
      intro h0; have := norm_stdAddChar b; rw [h0, norm_zero] at this; norm_num at this
    exact mul_inv_cancel₀ hne
  have h0 := (ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (a - b) |>.mp hsub
  exact sub_eq_zero.mp h0

lemma exists_stdAddChar_of_pow_eq_one {p : ℕ} [NeZero p] {z : ℂ} (hz : z ^ p = 1) :
    ∃! a : ZMod p, ZMod.stdAddChar a = z := by
  have hp : p ≠ 0 := NeZero.ne p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hnorm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ p < 1 ^ p := pow_lt_pow_left₀ hlt (norm_nonneg z) hp
      rw [one_pow] at this; linarith
    · have : 1 ^ p < ‖z‖ ^ p := pow_lt_pow_left₀ hgt zero_le_one hp
      rw [one_pow] at this; linarith
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hnorm] using this
  have hexp_p : Complex.exp (((p : ℂ) * (z.arg : ℂ)) * Complex.I) = 1 := by
    rw [mul_assoc, Complex.exp_nat_mul, hexp, hz]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_p
  have harg : (z.arg : ℂ) * Complex.I = 2 * ↑Real.pi * Complex.I * ↑k / ↑p := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    apply mul_left_cancel₀ hpC
    calc (p : ℂ) * ((z.arg : ℂ) * Complex.I)
        = ((p : ℂ) * (z.arg : ℂ)) * Complex.I := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
      _ = (p : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑p) := by field_simp
  refine ⟨(k : ZMod p), ?_, fun a ha => stdAddChar_injective (ha.trans ?_.symm)⟩
  · dsimp only; rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]
  · rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]

/-- Elementary chord-to-arc bound on the unit circle: `|z.arg| ≤ 2 * ‖1 - z‖` whenever `‖z‖ = 1`. -/
lemma abs_arg_le_two_mul_norm_one_sub {z : ℂ} (hz : ‖z‖ = 1) :
    |z.arg| ≤ 2 * ‖1 - z‖ := by
  set θ := z.arg
  have hexp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz, θ] using this.symm
  have hθ_le : |θ| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hchord : ‖1 - z‖ = 2 * |Real.sin (θ / 2)| := by
    have hsq : ‖1 - z‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hexp, Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).re = 1 - Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).im = -Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith
    have h0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    have h1 : 0 ≤ 2 * |Real.sin (θ / 2)| := mul_nonneg (by norm_num) (abs_nonneg _)
    nlinarith
  have hsin_lb : (2 / Real.pi) * (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ |θ| / 2 := by positivity
    have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
    have hml := Real.mul_le_sin h1 h2
    have habs_sin : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      have hθ_bd := abs_le.mp hθ_le
      have hpi_pos := Real.pi_pos
      rcases le_total 0 θ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_nonpos hneg, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
        have hle0 : Real.sin (θ / 2) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θ / 2)) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        rw [abs_of_nonpos hle0]
    rw [habs_sin]
    exact hml
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h3 : (2 / Real.pi) * |θ| ≤ ‖1 - z‖ := by
    rw [hchord]
    have : (2 / Real.pi) * |θ| = 2 * ((2 / Real.pi) * (|θ| / 2)) := by ring
    linarith
  have h4 : |θ| ≤ (Real.pi / 2) * ‖1 - z‖ := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : Real.pi / 2 * (2 / Real.pi * |θ|) = |θ| := by field_simp
    linarith
  have h5 : (Real.pi / 2) * ‖1 - z‖ ≤ 2 * ‖1 - z‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

lemma norm_one_sub_exp_mul_I_le (x : ℝ) :
    ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ≤ |x| := by
  have hchord : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ = 2 * |Real.sin (x / 2)| := by
    have hsq : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
      rw [Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).re = 1 - Real.cos x := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).im = -Real.sin x := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
        have := Real.sin_two_mul (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rwa [h2] at this
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    nlinarith [norm_nonneg (1 - Complex.exp ((x : ℂ) * Complex.I)), abs_nonneg (Real.sin (x / 2))]
  rw [hchord]
  have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith

/- #### Lemma A.2: Correcting an Approximate Scalar 2-Cocycle -/

/-- Multiplicative 2-cocycle defect $(\partial F)(a,b,c) = F(b,c) F(a, b+c) \overline{F(a+b,c) F(a,b)}$. -/
def cocycleDefect {G : Type*} [AddCommGroup G] (F : G → G → ℂ) (a b c : G) : ℂ :=
  F b c * F a (b + c) * star (F (a + b) c) * star (F a b)

/-- Normalized Hilbert–Schmidt squared norm $N^{-1} \|A\|_F^2$ on `Matrix G G ℂ`. -/
noncomputable def nFrobSq {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * frobSq A

/-- Normalized Hilbert–Schmidt norm $\sqrt{N^{-1} \|A\|_F^2}$ on `Matrix G G ℂ`. -/
noncomputable def nFrobNorm {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  Real.sqrt (nFrobSq A)

lemma nFrobSq_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobSq A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobSq_nonneg A)

lemma nFrobNorm_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobNorm A :=
  Real.sqrt_nonneg _

lemma nFrobNorm_sq {G : Type*} [Fintype G] (A : Matrix G G ℂ) :
    nFrobNorm A ^ 2 = nFrobSq A :=
  Real.sq_sqrt (nFrobSq_nonneg A)

lemma nFrobNorm_add_le {G : Type*} [Fintype G] (A B : Matrix G G ℂ) :
    nFrobNorm (A + B) ≤ nFrobNorm A + nFrobNorm B := by
  unfold nFrobNorm nFrobSq
  have h := frobNorm_add_le A B
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

lemma nFrobNorm_sub_le {G : Type*} [Fintype G] (A B C : Matrix G G ℂ) :
    nFrobNorm (A - C) ≤ nFrobNorm (A - B) + nFrobNorm (B - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]; exact nFrobNorm_add_le _ _

lemma nFrobSq_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobSq (c • A) = ‖c‖ ^ 2 * nFrobSq A := by
  unfold nFrobSq frobSq
  have h : ∑ i : G, ∑ j : G, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : G, ∑ j : G, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_pow]
  rw [h]; ring

lemma nFrobNorm_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobNorm (c • A) = ‖c‖ * nFrobNorm A := by
  unfold nFrobNorm
  rw [nFrobSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma nFrobSq_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobSq ((U : Matrix G G ℂ) * A) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_left]

lemma nFrobSq_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobSq (A * (U : Matrix G G ℂ)) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_right]

lemma nFrobNorm_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobNorm ((U : Matrix G G ℂ) * A) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_left]

lemma nFrobNorm_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobNorm (A * (U : Matrix G G ℂ)) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_right]

lemma nFrobSq_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobSq (U : Matrix G G ℂ) = 1 := by
  unfold nFrobSq
  rw [frobSq_eq_trace_re, show (U : Matrix G G ℂ)ᴴ * (U : Matrix G G ℂ) = 1 from Unitary.coe_star_mul_self U]
  simp [Matrix.trace, Fintype.card_ne_zero]

lemma nFrobNorm_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobNorm (U : Matrix G G ℂ) = 1 := by
  unfold nFrobNorm; rw [nFrobSq_unitary, Real.sqrt_one]

/-- Optimal unit-modulus phase minimizing `‖A - ζ • B‖_nHS` for unitaries `A, B`. -/
noncomputable def optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℂ :=
  let t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  if t = 0 then 1 else star (t / (‖t‖ : ℂ))

lemma norm_optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ‖optPhase A B‖ = 1 := by
  unfold optPhase
  dsimp only
  split_ifs with ht
  · simp
  · rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ht)]

/-- Projective normalized Hilbert–Schmidt distance `d(A, B) = min_{ζ ∈ T} ‖A - ζ B‖_nHS`. -/
noncomputable def projDist {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℝ :=
  nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ))

lemma projDist_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : 0 ≤ projDist A B :=
  nFrobNorm_nonneg _

lemma projDist_le_nFrobNorm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    projDist A B ≤ nFrobNorm ((A : Matrix G G ℂ) - ζ • (B : Matrix G G ℂ)) := by
  unfold projDist nFrobNorm
  apply Real.sqrt_le_sqrt
  unfold nFrobSq
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [frobSq_sub_expand, frobSq_sub_expand]
  have hsmul1 : frobSq (optPhase A B • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [norm_optPhase]
  have hsmul2 : frobSq (ζ • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hζ]
  rw [hsmul1, hsmul2]
  have htr : ∀ c : ℂ, ((A : Matrix G G ℂ)ᴴ * (c • (B : Matrix G G ℂ))).trace.re =
      (c * ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace).re := by
    intro c; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, htr]
  set t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  have hmax : (ζ * t).re ≤ (optPhase A B * t).re := by
    have hopt : (optPhase A B * t).re = ‖t‖ := by
      unfold optPhase; dsimp only
      split_ifs with ht
      · have ht' : t = 0 := ht
        simp [ht']
      · have hmul : star (t / (‖t‖ : ℂ)) * t = (‖t‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            mul_comm (starRingEnd ℂ t), ← Complex.star_def, mul_star_self_eq_norm_sq,
            Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))]
        rw [hmul, Complex.ofReal_re]
    rw [hopt]
    calc (ζ * t).re ≤ ‖ζ * t‖ := Complex.re_le_norm _
      _ = ‖ζ‖ * ‖t‖ := norm_mul _ _
      _ = ‖t‖ := by rw [hζ, one_mul]
  linarith

lemma projDist_symm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : projDist A B = projDist B A := by
  have hle : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist X Y ≤ projDist Y X := by
    intro X Y
    have hstar : ‖star (optPhase Y X)‖ = 1 := by rw [norm_star, norm_optPhase]
    calc projDist X Y
        ≤ nFrobNorm ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm X Y hstar
      _ = nFrobNorm ((-(optPhase Y X)) • ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ))) := by
          rw [nFrobNorm_smul, norm_neg, norm_optPhase, one_mul]
      _ = nFrobNorm ((Y : Matrix G G ℂ) - optPhase Y X • (X : Matrix G G ℂ)) := by
          congr 1
          rw [smul_sub, smul_smul, neg_mul, mul_star_self_eq_norm_sq, norm_optPhase]
          simp [sub_eq_add_neg, add_comm]
  exact le_antisymm (hle A B) (hle B A)

lemma projDist_triangle {G : Type*} [Fintype G] [DecidableEq G]
    (A B C : Matrix.unitaryGroup G ℂ) : projDist A C ≤ projDist A B + projDist B C := by
  have hnorm : ‖optPhase A B * optPhase B C‖ = 1 := by
    rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
  calc projDist A C
      ≤ nFrobNorm ((A : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        projDist_le_nFrobNorm A C hnorm
    _ ≤ nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ)) +
        nFrobNorm (optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        nFrobNorm_sub_le _ _ _
    _ = projDist A B + projDist B C := by
        congr 1
        have heq : optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ) =
            optPhase A B • ((B : Matrix G G ℂ) - optPhase B C • (C : Matrix G G ℂ)) := by
          rw [smul_sub, smul_smul]
        rw [heq, nFrobNorm_smul, norm_optPhase, one_mul]; rfl

lemma projDist_mul_left {G : Type*} [Fintype G] [DecidableEq G]
    (U A B : Matrix.unitaryGroup G ℂ) : projDist (U * A) (U * B) = projDist A B := by
  have h1 : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist (U * X) (U * Y) ≤ projDist X Y := by
    intro X Y
    calc projDist (U * X) (U * Y)
        ≤ nFrobNorm (((U * X : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((U * Y : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm ((U : Matrix G G ℂ) * ((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ))) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
      _ = projDist X Y := nFrobNorm_mul_unitary_left U _
  refine le_antisymm (h1 A B) ?_
  calc projDist A B = projDist (star U * (U * A)) (star U * (U * B)) := by
        simp [← mul_assoc]
    _ ≤ projDist (U * A) (U * B) := by
        calc projDist (star U * (U * A)) (star U * (U * B))
            ≤ nFrobNorm (((star U * (U * A) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                optPhase (U * A) (U * B) • ((star U * (U * B) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
              projDist_le_nFrobNorm _ _ (norm_optPhase _ _)
          _ = nFrobNorm (((star U : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) *
                (((U * A : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                  optPhase (U * A) (U * B) • ((U * B : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ))) := by
              congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
          _ = projDist (U * A) (U * B) := nFrobNorm_mul_unitary_left (star U) _

lemma projDist_mul_right {G : Type*} [Fintype G] [DecidableEq G]
    (A B U : Matrix.unitaryGroup G ℂ) : projDist (A * U) (B * U) = projDist A B := by
  have hle : ∀ X Y W : Matrix.unitaryGroup G ℂ, projDist (X * W) (Y * W) ≤ projDist X Y := by
    intro X Y W
    calc projDist (X * W) (Y * W)
        ≤ nFrobNorm (((X * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((Y * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm (((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ)) * (W : Matrix G G ℂ)) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.sub_mul, Matrix.smul_mul]
      _ = projDist X Y := nFrobNorm_mul_unitary_right _ W
  exact le_antisymm (hle A B U) (by simpa [mul_assoc] using hle (A * U) (B * U) (star U))

/-- Weighted translation matrix `(U_a v)(x) = F(x, a) v(x + a)`. -/
def weightedShiftMat {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : G → G → ℂ) (a : G) : Matrix G G ℂ :=
  Matrix.of fun x y => if y = x + a then F x a else 0

lemma weightedShiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) :
    weightedShiftMat F a ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    weightedShiftMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x + a)]
  · simp only [↓reduceIte, add_right_cancel_iff]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, mul_star_self_eq_norm_sq, hF]; simp
    · simp [hxy]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Weighted translation unitary in `Matrix.unitaryGroup G ℂ`. -/
def weightedShiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) : Matrix.unitaryGroup G ℂ :=
  ⟨weightedShiftMat F a, weightedShiftMat_mem_unitary hF a⟩

lemma nFrobSq_weightedShift_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a b : G) :
    nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) =
    ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
  unfold nFrobSq frobSq ravg
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmul : ∀ y : G, (weightedShiftMat F a * weightedShiftMat F b) x y =
      if y = x + a + b then F x a * F (x + a) b else 0 := by
    intro y
    simp only [Matrix.mul_apply, weightedShiftMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + a)]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (x + (a + b))]
  · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, ↓reduceIte]
    have hunit : ‖F x a * F (x + a) b‖ = 1 := by rw [norm_mul, hF, hF, mul_one]
    have hfactor : F x a * F (x + a) b - F a b * F x (a + b) =
        (F x a * F (x + a) b) * (1 - cocycleDefect F x a b) := by
      unfold cocycleDefect
      have h1 : F x a * star (F x a) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      have h2 : F (x + a) b * star (F (x + a) b) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      calc F x a * F (x + a) b - F a b * F x (a + b)
          = F x a * F (x + a) b - F a b * F x (a + b) * (F x a * star (F x a)) *
              (F (x + a) b * star (F (x + a) b)) := by rw [h1, h2, mul_one, mul_one]
        _ = (F x a * F (x + a) b) *
              (1 - F a b * F x (a + b) * star (F (x + a) b) * star (F x a)) := by ring
    rw [hfactor, norm_mul, hunit, one_mul]
  · intro y _ hy
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, ite_eq_right hy, mul_zero, sub_zero, norm_zero]
    norm_num
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ravg_congr {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x = g x) :
    ravg f = ravg g := by
  congr 1; funext x; exact h x

lemma avg_congr {α : Type*} [Fintype α] {f g : α → ℂ} (h : ∀ x, f x = g x) :
    avg f = avg g := by
  congr 1; funext x; exact h x

lemma ravg_zero {α : Type*} [Fintype α] : ravg (fun _ : α => (0 : ℝ)) = 0 := by
  simp [ravg]

lemma ravg_neg {α : Type*} [Fintype α] (f : α → ℝ) :
    ravg (fun x => -f x) = -ravg f := by
  simp [ravg, Finset.sum_neg_distrib]

lemma ravg_add_left {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (a + x)) = ravg f := by
  simpa [add_comm] using ravg_add_right a f

lemma exists_le_ravg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, f x ≤ ravg f :=
  exists_of_ravg_le le_rfl

/-- L² triangle inequality for finite averages:
`(ravg (fun x => (f x + g x)^2))^(1/2) ≤ (ravg (f^2))^(1/2) + (ravg (g^2))^(1/2)`. -/
lemma ravg_add_sq_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} {A B : ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ravg (fun x => f x ^ 2) ≤ A ^ 2) (hgB : ravg (fun x => g x ^ 2) ≤ B ^ 2) :
    ravg (fun x => (f x + g x) ^ 2) ≤ (A + B) ^ 2 := by
  have hcross : ravg (fun x => f x * g x) ≤ A * B := by
    have hcs := ravg_cauchy_schwarz f g
    have hprod : ravg (fun x => f x ^ 2) * ravg (fun x => g x ^ 2) ≤ (A * B) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hfA hgB (ravg_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hnn : 0 ≤ ravg (fun x => f x * g x) := ravg_nonneg fun x => mul_nonneg (hf x) (hg x)
    nlinarith [mul_nonneg hA hB]
  have hexp : ravg (fun x => (f x + g x) ^ 2) =
      ravg (fun x => f x ^ 2) + 2 * ravg (fun x => f x * g x) + ravg (fun x => g x ^ 2) := by
    have h1 : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by
      ext x; ring
    rw [h1, ravg_add, ravg_add, ravg_const_mul]; ring
  rw [hexp]; nlinarith

/-- Lemma A.2 (Cocycle correction): if `F : G → G → ℂ` is a phase with mean-square
cocycle defect `≤ q²` where `0 ≤ q ≤ 1/64`, there exists an exact phase cocycle `F0`
with `E_{a,b} |F(a,b) - F0(a,b)|² ≤ (64 q)²`. -/
lemma cocycle_correction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (F : G → G → ℂ) (hF : ∀ a b, ‖F a b‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 64)
    (hdef : ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2) :
    ∃ F0 : G → G → ℂ, (∀ a b, ‖F0 a b‖ = 1) ∧
      (∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) ∧
      ravg (fun a : G => ravg (fun b : G => ‖F a b - F0 a b‖ ^ 2)) ≤ (64 * q) ^ 2 := by
  let U : G → Matrix.unitaryGroup G ℂ := weightedShiftU hF
  have hUq : ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2)) ≤ q ^ 2 := by
    calc ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2))
        ≤ ravg (fun a : G => ravg (fun b : G =>
            nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)))) := by
          refine ravg_mono fun a => ravg_mono fun b => ?_
          rw [← nFrobNorm_sq]
          have hle : projDist (U a * U b) (U (a + b)) ≤
              nFrobNorm (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) :=
            projDist_le_nFrobNorm (U a * U b) (U (a + b)) (hF a b)
          nlinarith [projDist_nonneg (U a * U b) (U (a + b)), nFrobNorm_nonneg
            (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b))]
      _ = ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) := by
          simp_rw [nFrobSq_weightedShift_mul hF]
      _ ≤ q ^ 2 := hdef
  -- Translated quotients `L a t = U (a + t) * (U t)⁻¹`.
  let L : G → G → Matrix.unitaryGroup G ℂ := fun a t => U (a + t) * star (U t)
  have hL_pair : ∀ a : G,
      ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2)) ≤ (2 * q) ^ 2 := by
    intro a
    have htri : ∀ s t : G, projDist (L a s) (L a t) ≤
        projDist (U (a + s) * U (t - s)) (U (a + t)) + projDist (U s * U (t - s)) (U t) := by
      intro s t
      have h1 : projDist (L a s) (L a t) = projDist (U (a + s) * U (t - s) * star (U t))
          (U (a + t) * star (U t)) ∨ True := Or.inr trivial
      -- Insert `U (t - s)` on the right of both factors inside `L a s = U (a + s) * star (U s)`.
      let M : Matrix.unitaryGroup G ℂ := U (a + s) * U (t - s) * star (U t)
      calc projDist (L a s) (L a t)
          ≤ projDist (L a s) M + projDist M (L a t) := projDist_triangle _ _ _
        _ = projDist (U s * U (t - s)) (U t) + projDist (U (a + s) * U (t - s)) (U (a + t)) := by
            congr 1
            · -- `projDist (U (a+s) * star (U s)) (U (a+s) * U (t-s) * star (U t))`
              have hA : M = U (a + s) * (U (t - s) * star (U t)) := by simp [M, mul_assoc]
              rw [hA, show L a s = U (a + s) * star (U s) from rfl, projDist_mul_left]
              rw [← projDist_mul_right (star (U s)) (U (t - s) * star (U t)) (U t)]
              rw [mul_assoc, Unitary.star_mul_self, mul_one]
              rw [← projDist_mul_left (U s) (star (U s) * U t) (U (t - s))]
              rw [← mul_assoc, Unitary.mul_star_self, one_mul, projDist_symm]
            · -- `projDist (U (a+s) * U (t-s) * star (U t)) (U (a+t) * star (U t))`
              exact projDist_mul_right _ _ (star (U t))
        _ = _ := add_comm _ _
    have hsq_le : ravg (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) +
            projDist (U p.1 * U (p.2 - p.1)) (U p.2)) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := htri p.1 p.2
      nlinarith [projDist_nonneg (L a p.1) (L a p.2),
        projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)),
        projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2)]
    rw [← ravg_prod (f := fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2)]
    refine hsq_le.trans ?_
    have hterm1 : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (a + p.1, p.2 - p.1)
          invFun := fun p => (p.1 - a, p.2 + (p.1 - a))
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : (a + s) + (t - s) = a + t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hterm2 : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1, p.2 - p.1)
          invFun := fun p => (p.1, p.2 + p.1)
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : s + (t - s) = t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hadd_sq := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)))
      (fun p : G × G => projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2))
      hq0 hq0 hterm1 hterm2
    linarith [show (q + q) ^ 2 = (2 * q) ^ 2 by ring]
  -- Choose `s_a` for each `a` with `E_t d(L_a(s_a), L_a(t))^2 ≤ (2q)^2`.
  have hs_ex : ∀ a : G, ∃ s : G, ravg (fun t : G => projDist (L a s) (L a t) ^ 2) ≤ (2 * q) ^ 2 := by
    intro a
    obtain ⟨s, hs⟩ := exists_le_ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2))
    exact ⟨s, hs.trans (hL_pair a)⟩
  choose s_a hs_a using hs_ex
  -- Align `L a (s_a)` with `U a` via a scalar unitary `optPhase`.
  let V : G → Matrix.unitaryGroup G ℂ := fun a =>
    ⟨optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_comm (star _), mul_star_self_eq_norm_sq, norm_optPhase]
      have hL1 : (L a (s_a a) : Matrix G G ℂ) * (L a (s_a a) : Matrix G G ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self (L a (s_a a))
      rw [hL1]; simp⟩
  have hVU_dist : ∀ a : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) =
      projDist (U a) (L a (s_a a)) := by
    intro a
    have hneg : (V a : Matrix G G ℂ) - (U a : Matrix G G ℂ) =
        (-1 : ℂ) • ((U a : Matrix G G ℂ) - optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ)) := by
      simp [V]
    rw [hneg, nFrobNorm_smul, norm_neg, norm_one, one_mul]; rfl
  have hVL_dist : ∀ a t : G, projDist (V a) (L a t) = projDist (L a (s_a a)) (L a t) := by
    intro a t
    have h1 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (V a) X ≤ projDist (L a (s_a a)) X := by
      intro X
      have hnorm : ‖optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X‖ = 1 := by
        rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (V a) X
          ≤ nFrobNorm ((V a : Matrix G G ℂ) -
              (optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm (V a) X hnorm
        _ = nFrobNorm (optPhase (U a) (L a (s_a a)) •
              ((L a (s_a a) : Matrix G G ℂ) - optPhase (L a (s_a a)) X • (X : Matrix G G ℂ))) := by
            congr 1; simp [V, smul_sub, smul_smul]
        _ = projDist (L a (s_a a)) X := by rw [nFrobNorm_smul, norm_optPhase, one_mul]; rfl
    have h2 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (L a (s_a a)) X ≤ projDist (V a) X := by
      intro X
      have hnorm : ‖star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X‖ = 1 := by
        rw [norm_mul, norm_star, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (L a (s_a a)) X
          ≤ nFrobNorm ((L a (s_a a) : Matrix G G ℂ) -
              (star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm _ _ hnorm
        _ = nFrobNorm (star (optPhase (U a) (L a (s_a a))) •
              ((V a : Matrix G G ℂ) - optPhase (V a) X • (X : Matrix G G ℂ))) := by
            congr 1
            have hc : star (optPhase (U a) (L a (s_a a))) * optPhase (U a) (L a (s_a a)) = 1 := by
              rw [mul_comm, mul_star_self_eq_norm_sq, norm_optPhase]; simp
            have hV : (V a : Matrix G G ℂ) = optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ) := rfl
            rw [hV, smul_sub, smul_smul, smul_smul, hc, one_smul]
        _ = projDist (V a) X := by rw [nFrobNorm_smul, norm_star, norm_optPhase, one_mul]; rfl
    exact le_antisymm (h1 (L a t)) (h2 (L a t))
  have hVU_sq : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) ≤
      (3 * q) ^ 2 := by
    have hpt : ∀ a t : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ≤
        projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
      intro a t
      rw [hVU_dist a, projDist_symm]
      calc projDist (L a (s_a a)) (U a)
          ≤ projDist (L a (s_a a)) (L a t) + projDist (L a t) (U a) := projDist_triangle _ _ _
        _ = projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
            congr 1
            rw [← projDist_mul_right (L a t) (U a) (U t), show L a t * U t = U (a + t) by
              simp [L, mul_assoc], projDist_symm]
    have havg : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) =
        ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) := by
      rw [ravg_prod]
      exact ravg_congr fun a => (ravg_const _).symm
    rw [havg]
    have hle : ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (L p.1 (s_a p.1)) (L p.1 p.2) + projDist (U p.1 * U p.2) (U (p.1 + p.2))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
        projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2),
        projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2))]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => projDist (L p.1 (s_a p.1)) (L p.1 p.2) ^ 2) ≤ (2 * q) ^ 2 := by
      rw [ravg_prod]
      calc ravg (fun a : G => ravg (fun t : G => projDist (L a (s_a a)) (L a t) ^ 2))
          ≤ ravg (fun _ : G => (2 * q) ^ 2) := ravg_mono hs_a
        _ = (2 * q) ^ 2 := ravg_const _
    have h2 : ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]; exact hUq
    have hsum := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2))
      (fun p : G × G => projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2)))
      (by linarith) hq0 h1 h2
    linarith [show (2 * q + q) ^ 2 = (3 * q) ^ 2 by ring]
  -- Exact identity `L a (b + t) * L b t = L (a + b) t` gives uniform bound `d(V a * V b, V (a+b)) ≤ 6q`.
  have hVV_unif : ∀ a b : G, projDist (V a * V b) (V (a + b)) ≤ 6 * q := by
    intro a b
    have hpt : ∀ t : G, projDist (V a * V b) (V (a + b)) ≤
        projDist (L a (s_a a)) (L a (b + t)) + projDist (L b (s_a b)) (L b t) +
        projDist (L (a + b) (s_a (a + b))) (L (a + b) t) := by
      intro t
      have hLid : L a (b + t) * L b t = L (a + b) t := by
        simp only [L, mul_assoc]
        have hmid : star (U (b + t)) * (U (b + t) * star (U t)) = star (U t) := by
          rw [← mul_assoc, Unitary.star_mul_self, one_mul]
        rw [hmid, add_assoc]
      calc projDist (V a * V b) (V (a + b))
          ≤ projDist (V a * V b) (L a (b + t) * V b) + projDist (L a (b + t) * V b) (V (a + b)) :=
            projDist_triangle _ _ _
        _ ≤ projDist (V a * V b) (L a (b + t) * V b) +
            (projDist (L a (b + t) * V b) (L a (b + t) * L b t) +
              projDist (L a (b + t) * L b t) (V (a + b))) := by
            linarith [projDist_triangle (L a (b + t) * V b) (L a (b + t) * L b t) (V (a + b))]
        _ = projDist (L a (s_a a)) (L a (b + t)) +
            (projDist (L b (s_a b)) (L b t) + projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
            rw [projDist_mul_right, hVL_dist, projDist_mul_left, hVL_dist, hLid,
              projDist_symm (L (a + b) t) (V (a + b)), hVL_dist]
        _ = _ := by ring
    have havg : projDist (V a * V b) (V (a + b)) ≤
        ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) +
        ravg (fun t : G => projDist (L b (s_a b)) (L b t)) +
        ravg (fun t : G => projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
      rw [← ravg_const (α := G) (projDist (V a * V b) (V (a + b))), ← ravg_add, ← ravg_add]
      exact ravg_mono hpt
    have hmean : ∀ c : G, ravg (fun t : G => projDist (L c (s_a c)) (L c t)) ≤ 2 * q := by
      intro c
      have hcs := ravg_sq_le_ravg_sq (fun t : G => projDist (L c (s_a c)) (L c t))
      have hnn : 0 ≤ ravg (fun t : G => projDist (L c (s_a c)) (L c t)) :=
        ravg_nonneg fun t => projDist_nonneg _ _
      nlinarith [hs_a c]
    have hshift : ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) =
        ravg (fun t : G => projDist (L a (s_a a)) (L a t)) :=
      ravg_add_left b (fun t => projDist (L a (s_a a)) (L a t))
    linarith [havg, hshift, hmean a, hmean b, hmean (a + b)]
  -- Set `lam a b = optPhase (V a * V b) (V (a + b))`.
  let lam : G → G → ℂ := fun a b => optPhase (V a * V b) (V (a + b))
  have hlam_norm : ∀ a b, ‖lam a b‖ = 1 := fun a b => norm_optPhase _ _
  have hVV_lam : ∀ a b : G,
      nFrobNorm (((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
        lam a b • (V (a + b) : Matrix G G ℂ)) ≤ 6 * q :=
    fun a b => hVV_unif a b
  -- Bound `‖lam - F‖_2 ≤ 16 q`.
  have hlam_F : ravg (fun a : G => ravg (fun b : G => ‖lam a b - F a b‖ ^ 2)) ≤ (16 * q) ^ 2 := by
    have hpt : ∀ a b : G, ‖lam a b - F a b‖ ≤
        (nFrobNorm ((V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) - lam a b • (V (a + b) : Matrix G G ℂ)) +
         nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ))) +
        (nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) +
         (nFrobNorm ((U a : Matrix G G ℂ) * (U b : Matrix G G ℂ) - F a b • (U (a + b) : Matrix G G ℂ)) +
          nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)))) := by
      intro a b
      have hnorm_eq : ‖lam a b - F a b‖ =
          nFrobNorm (lam a b • (V (a + b) : Matrix G G ℂ) - F a b • (V (a + b) : Matrix G G ℂ)) := by
        rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
      rw [hnorm_eq]
      let M0 := lam a b • (V (a + b) : Matrix G G ℂ)
      let M1 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M2 := (U a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M3 := (U a : Matrix G G ℂ) * (U b : Matrix G G ℂ)
      let M4 := F a b • (U (a + b) : Matrix G G ℂ)
      let M5 := F a b • (V (a + b) : Matrix G G ℂ)
      have h01 : nFrobNorm (M0 - M1) = nFrobNorm (M1 - M0) := by
        have : M0 - M1 = (-1 : ℂ) • (M1 - M0) := by simp [M0, M1]
        rw [this, nFrobNorm_smul]; simp
      have h12 : nFrobNorm (M1 - M2) = nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) := by
        have : M1 - M2 = ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) * (V b : Matrix G G ℂ) := by
          simp [M1, M2, Matrix.sub_mul]
        rw [this, nFrobNorm_mul_unitary_right]
      have h23 : nFrobNorm (M2 - M3) = nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
        have : M2 - M3 = (U a : Matrix G G ℂ) * ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
          simp [M2, M3, Matrix.mul_sub]
        rw [this, nFrobNorm_mul_unitary_left]
      have h45 : nFrobNorm (M4 - M5) = nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
        have : M4 - M5 = (-F a b) • ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
          simp only [M4, M5]; rw [neg_smul, smul_sub, neg_sub]
        rw [this, nFrobNorm_smul, norm_neg, hF, one_mul]
      have t1 := nFrobNorm_sub_le M0 M1 M5
      have t2 := nFrobNorm_sub_le M1 M2 M5
      have t3 := nFrobNorm_sub_le M2 M3 M5
      have t4 := nFrobNorm_sub_le M3 M4 M5
      linarith
    rw [← ravg_prod (f := fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2)]
    let d1 : G × G → ℝ := fun p =>
      nFrobNorm ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))
    let d2 : G × G → ℝ := fun p => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ))
    let d3 : G × G → ℝ := fun p => nFrobNorm ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ))
    let d4 : G × G → ℝ := fun p =>
      nFrobNorm ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ))
    let d5 : G × G → ℝ := fun p => nFrobNorm ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))
    have hle_pt : ravg (fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => ((d1 p + d2 p) + (d3 p + (d4 p + d5 p))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      have hnn : 0 ≤ (d1 p + d2 p) + (d3 p + (d4 p + d5 p)) := by
        dsimp only [d1, d2, d3, d4, d5]
        linarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))]
      nlinarith [norm_nonneg (lam p.1 p.2 - F p.1 p.2)]
    have hd1 : ravg (fun p : G × G => d1 p ^ 2) ≤ (6 * q) ^ 2 := by
      calc ravg (fun p : G × G => d1 p ^ 2)
          ≤ ravg (fun _ : G × G => (6 * q) ^ 2) := ravg_mono fun p => by
            have h := hVV_lam p.1 p.2
            rw [Submonoid.coe_mul] at h
            nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))]
        _ = (6 * q) ^ 2 := ravg_const _
    have hd2 : ravg (fun p : G × G => d2 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have : (fun a : G => ravg (fun _ : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2)) =
          (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) := by
        ext a; exact ravg_const _
      rw [this]; exact hVU_sq
    have hd3 : ravg (fun p : G × G => d3 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]; dsimp only [d3]; rw [ravg_const]; exact hVU_sq
    have hd4 : ravg (fun p : G × G => d4 p ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, d4 (a, b) ^ 2 = ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
        intro a b
        dsimp only [d4]; rw [nFrobNorm_sq]; exact nFrobSq_weightedShift_mul hF a b
      simp_rw [this]; exact hdef
    have hd5 : ravg (fun p : G × G => d5 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have hsh : ∀ a : G, ravg (fun b : G => d5 (a, b) ^ 2) =
          ravg (fun c : G => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2) :=
        fun a => ravg_add_left a (fun c => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2)
      simp_rw [hsh, ravg_const]; exact hVU_sq
    have h45 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) hq0 (by linarith) hd4 hd5
    have h345 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _)
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)) (by linarith) (by linarith) hd3 h45
    have h12 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) (by linarith) (by linarith) hd1 hd2
    have hall := ravg_add_sq_le
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _))
      (fun p => add_nonneg (nFrobNorm_nonneg _) (add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)))
      (by linarith) (by linarith) h12 h345
    refine hle_pt.trans ?_
    linarith [show (6 * q + 3 * q + (3 * q + (q + 3 * q))) ^ 2 = (16 * q) ^ 2 by ring]
  -- Pointwise cocycle defect bound: `‖1 - cocycleDefect lam a b c‖ ≤ 24 q`.
  have hdef_lam : ∀ a b c : G, ‖1 - cocycleDefect lam a b c‖ ≤ 24 * q := by
    intro a b c
    have hdiff_norm : ‖1 - cocycleDefect lam a b c‖ =
        ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ := by
      have h1 : ‖lam a b * lam (a + b) c‖ = 1 := by rw [norm_mul, hlam_norm, hlam_norm, mul_one]
      have hfac : lam a b * lam (a + b) c - lam b c * lam a (b + c) =
          (lam a b * lam (a + b) c) * (1 - cocycleDefect lam a b c) := by
        unfold cocycleDefect
        have ha : lam a b * star (lam a b) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        have hb : lam (a + b) c * star (lam (a + b) c) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        calc lam a b * lam (a + b) c - lam b c * lam a (b + c)
            = lam a b * lam (a + b) c - lam b c * lam a (b + c) *
                (lam a b * star (lam a b)) * (lam (a + b) c * star (lam (a + b) c)) := by
              rw [ha, hb, mul_one, mul_one]
          _ = (lam a b * lam (a + b) c) *
                (1 - lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b)) := by ring
      rw [hfac, norm_mul, h1, one_mul]
    rw [hdiff_norm]
    have heq_nF : ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ =
        nFrobNorm ((lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ) -
          (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)) := by
      rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
    rw [heq_nF]
    let W0 := (lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ)
    let W1 := lam a b • ((V (a + b) : Matrix G G ℂ) * (V c : Matrix G G ℂ))
    let W2 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) * (V c : Matrix G G ℂ)
    let W3 := lam b c • ((V a : Matrix G G ℂ) * (V (b + c) : Matrix G G ℂ))
    let W4 := (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)
    have h01 : nFrobNorm (W0 - W1) ≤ 6 * q := by
      have : W0 - W1 = (-lam a b) • (((V (a + b) * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam (a + b) c • (V ((a + b) + c) : Matrix G G ℂ)) := by
        dsimp only [W0, W1]
        conv_rhs => rw [Submonoid.coe_mul, neg_smul, smul_sub, neg_sub, smul_smul]
      rw [this, nFrobNorm_smul, norm_neg, hlam_norm, one_mul]
      exact hVV_lam (a + b) c
    have h12 : nFrobNorm (W1 - W2) ≤ 6 * q := by
      have : W1 - W2 = (-1 : ℂ) • ((((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a b • (V (a + b) : Matrix G G ℂ)) * (V c : Matrix G G ℂ)) := by
        dsimp only [W1, W2]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (a + b) : Matrix G G ℂ) = Vab
        simp [Matrix.sub_mul]
      rw [this, nFrobNorm_smul, norm_neg, norm_one, one_mul, nFrobNorm_mul_unitary_right]
      exact hVV_lam a b
    have h23 : nFrobNorm (W2 - W3) ≤ 6 * q := by
      have : W2 - W3 = (V a : Matrix G G ℂ) * (((V b * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam b c • (V (b + c) : Matrix G G ℂ)) := by
        dsimp only [W2, W3]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (b + c) : Matrix G G ℂ) = Vbc
        simp [Matrix.mul_sub, Matrix.mul_assoc]
      rw [this, nFrobNorm_mul_unitary_left]
      exact hVV_lam b c
    have h34 : nFrobNorm (W3 - W4) ≤ 6 * q := by
      have : W3 - W4 = lam b c • (((V a * V (b + c) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a (b + c) • (V (a + (b + c)) : Matrix G G ℂ)) := by
        simp [W3, W4, smul_sub, smul_smul, add_assoc]
      rw [this, nFrobNorm_smul, hlam_norm, one_mul]
      exact hVV_lam a (b + c)
    linarith [nFrobNorm_sub_le W0 W1 W4, nFrobNorm_sub_le W1 W2 W4, nFrobNorm_sub_le W2 W3 W4]
  -- Kill the small scalar cocycle defect via `Complex.arg` and averaging.
  let r : G → G → G → ℝ := fun a b c => (cocycleDefect lam a b c).arg
  have hdef_norm : ∀ a b c, ‖cocycleDefect lam a b c‖ = 1 := by
    intro a b c
    simp [cocycleDefect, hlam_norm]
  have hr_bd : ∀ a b c, |r a b c| ≤ 48 * q := by
    intro a b c
    calc |r a b c| ≤ 2 * ‖1 - cocycleDefect lam a b c‖ :=
          abs_arg_le_two_mul_norm_one_sub (hdef_norm a b c)
      _ ≤ 2 * (24 * q) := mul_le_mul_of_nonneg_left (hdef_lam a b c) (by norm_num)
      _ = 48 * q := by ring
  have hR_zero : ∀ a b c t : G,
      r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c = 0 := by
    intro a b c t
    set R := r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c
    have hexp_r : ∀ x y z : G, Complex.exp ((r x y z : ℂ) * Complex.I) = cocycleDefect lam x y z := by
      intro x y z
      have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam x y z)
      simpa [r, hdef_norm x y z] using this
    have hR_exp : Complex.exp ((R : ℂ) * Complex.I) = 1 := by
      have h1 : (R : ℂ) * Complex.I =
          (r b c t : ℂ) * Complex.I + -((r (a + b) c t : ℂ) * Complex.I) +
          (r a (b + c) t : ℂ) * Complex.I + -((r a b (c + t) : ℂ) * Complex.I) +
          (r a b c : ℂ) * Complex.I := by
        dsimp only [R]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_neg, Complex.exp_neg, hexp_r, hexp_r, hexp_r, hexp_r, hexp_r]
      have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = star z := by
        intro z hz
        have hmul : z * star z = 1 := by rw [mul_star_self_eq_norm_sq, hz]; simp
        have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
        exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
      rw [hinv _ (hdef_norm _ _ _), hinv _ (hdef_norm _ _ _)]
      have hss : ∀ x y : G, lam x y * star (lam x y) = 1 := by
        intro x y; rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
      simp only [cocycleDefect, star_mul', star_star, add_assoc]
      calc lam c t * lam b (c + t) * star (lam (b + c) t) * star (lam b c) *
            (star (lam c t) * star (lam (a + b) (c + t)) * lam (a + (b + c)) t * lam (a + b) c) *
            (lam (b + c) t * lam a (b + (c + t)) * star (lam (a + (b + c)) t) * star (lam a (b + c))) *
            (star (lam b (c + t)) * star (lam a (b + (c + t))) * lam (a + b) (c + t) * lam a b) *
            (lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b))
          = (lam c t * star (lam c t)) * (lam b (c + t) * star (lam b (c + t))) *
            (lam (b + c) t * star (lam (b + c) t)) * (lam b c * star (lam b c)) *
            (lam (a + (b + c)) t * star (lam (a + (b + c)) t)) *
            (lam (a + b) (c + t) * star (lam (a + b) (c + t))) *
            (lam a (b + (c + t)) * star (lam a (b + (c + t)))) *
            (lam a (b + c) * star (lam a (b + c))) *
            (lam a b * star (lam a b)) *
            (lam (a + b) c * star (lam (a + b) c)) := by ring
        _ = 1 := by simp only [hss, mul_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hR_exp
    have hRk : R = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simpa using him
    have hR_small : |R| < 2 * Real.pi := by
      have h1 : |R| ≤ |r b c t| + |r (a + b) c t| + |r a (b + c) t| + |r a b (c + t)| + |r a b c| := by
        dsimp only [R]
        have t1 := abs_add_le (r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t)) (r a b c)
        have t2 := abs_sub (r b c t - r (a + b) c t + r a (b + c) t) (r a b (c + t))
        have t3 := abs_add_le (r b c t - r (a + b) c t) (r a (b + c) t)
        have t4 := abs_sub (r b c t) (r (a + b) c t)
        linarith
      have h2 : |R| ≤ 240 * q := by linarith [hr_bd b c t, hr_bd (a + b) c t, hr_bd a (b + c) t, hr_bd a b (c + t), hr_bd a b c]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
        exact_mod_cast this
      rw [hRk, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hR_small
      nlinarith [Real.pi_pos]
    rw [hRk, hk0]; simp
  -- Define `w a b = - E_t r a b t` and `F0 a b = lam a b * exp (- w a b * I)`.
  let w : G → G → ℝ := fun a b => - ravg (fun t : G => r a b t)
  have hw_bd : ∀ a b : G, |w a b| ≤ 48 * q := by
    intro a b
    dsimp only [w]
    rw [abs_neg]
    calc |ravg (fun t : G => r a b t)|
        ≤ ravg (fun t : G => |r a b t|) := by
          rw [abs_le]
          exact ⟨by rw [← ravg_neg]; exact ravg_mono fun t => neg_abs_le _,
                 ravg_mono fun t => le_abs_self _⟩
      _ ≤ ravg (fun _ : G => 48 * q) := ravg_mono fun t => hr_bd a b t
      _ = 48 * q := ravg_const _
  have hw_cobdry : ∀ a b c : G, r a b c = w b c - w (a + b) c + w a (b + c) - w a b := by
    intro a b c
    have havg := ravg_congr (α := G) (fun t => hR_zero a b c t)
    have hshift : ravg (fun t : G => r a b (c + t)) = ravg (fun t : G => r a b t) :=
      ravg_add_left c (fun t => r a b t)
    simp only [ravg_add, ravg_sub, ravg_const] at havg
    dsimp only [w]
    linarith [havg, hshift]
  let F0 : G → G → ℂ := fun a b => lam a b * Complex.exp (-(w a b : ℂ) * Complex.I)
  refine ⟨F0, ?_, ?_, ?_⟩
  · intro a b
    simp only [F0, norm_mul, hlam_norm, one_mul]
    have : -(w a b : ℂ) * Complex.I = (((-w a b : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · intro a b c
    have hdef1 : cocycleDefect F0 a b c = 1 := by
      have hstar_exp : ∀ x : ℝ, star (Complex.exp (-(x : ℂ) * Complex.I)) = Complex.exp ((x : ℂ) * Complex.I) := by
        intro x
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp
      have hexp_r : Complex.exp ((r a b c : ℂ) * Complex.I) = cocycleDefect lam a b c := by
        have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam a b c)
        simpa [r, hdef_norm a b c] using this
      simp only [cocycleDefect, F0, star_mul', hstar_exp]
      have hrearr : lam b c * Complex.exp (-(w b c : ℂ) * Complex.I) *
          (lam a (b + c) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I)) *
          (star (lam (a + b) c) * Complex.exp ((w (a + b) c : ℂ) * Complex.I)) *
          (star (lam a b) * Complex.exp ((w a b : ℂ) * Complex.I)) =
          cocycleDefect lam a b c *
          Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) := by
        unfold cocycleDefect
        have hex : Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(w b c : ℂ) * Complex.I) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I) *
            Complex.exp ((w (a + b) c : ℂ) * Complex.I) * Complex.exp ((w a b : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hex]; ring
      rw [hrearr, ← hw_cobdry a b c, ← hexp_r, ← Complex.exp_add]
      have : (r a b c : ℂ) * Complex.I + -(r a b c : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hunit : ∀ x y, F0 x y * star (F0 x y) = 1 := by
      intro x y
      have hn : ‖F0 x y‖ = 1 := by
        simp only [F0, norm_mul, hlam_norm, one_mul]
        have : -(w x y : ℂ) * Complex.I = (((-w x y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [mul_star_self_eq_norm_sq, hn]; simp
    calc F0 a b * F0 (a + b) c
        = F0 a b * F0 (a + b) c * 1 := (mul_one _).symm
      _ = F0 a b * F0 (a + b) c * cocycleDefect F0 a b c := by rw [hdef1]
      _ = F0 b c * F0 a (b + c) * (F0 (a + b) c * star (F0 (a + b) c)) *
          (F0 a b * star (F0 a b)) := by unfold cocycleDefect; ring
      _ = F0 b c * F0 a (b + c) := by rw [hunit, hunit, mul_one, mul_one]
  · -- Bound `E_{a,b} ‖F a b - F0 a b‖^2 ≤ (16q + 48q)^2 = (64q)^2`.
    have hpt : ∀ a b : G, ‖F a b - F0 a b‖ ≤ ‖F a b - lam a b‖ + ‖lam a b - F0 a b‖ := by
      intro a b
      have : F a b - F0 a b = (F a b - lam a b) + (lam a b - F0 a b) := by ring
      rw [this]; exact norm_add_le _ _
    have hlam_F0 : ∀ a b : G, ‖lam a b - F0 a b‖ ≤ 48 * q := by
      intro a b
      have hfac : lam a b - F0 a b = lam a b * (1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)) := by
        simp only [F0]; push_cast; ring
      rw [hfac, norm_mul, hlam_norm, one_mul]
      calc ‖1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)‖
          ≤ |-w a b| := norm_one_sub_exp_mul_I_le (-w a b)
        _ = |w a b| := abs_neg _
        _ ≤ 48 * q := hw_bd a b
    rw [← ravg_prod (f := fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2)]
    have hle : ravg (fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => (‖F p.1 p.2 - lam p.1 p.2‖ + ‖lam p.1 p.2 - F0 p.1 p.2‖) ^ 2) := by
      refine ravg_mono fun p => ?_
      have := hpt p.1 p.2
      nlinarith [norm_nonneg (F p.1 p.2 - F0 p.1 p.2),
        norm_nonneg (F p.1 p.2 - lam p.1 p.2), norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => ‖F p.1 p.2 - lam p.1 p.2‖ ^ 2) ≤ (16 * q) ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, ‖F a b - lam a b‖ ^ 2 = ‖lam a b - F a b‖ ^ 2 := fun a b => by
        rw [norm_sub_rev]
      simp_rw [this]; exact hlam_F
    have h2 : ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤ (48 * q) ^ 2 := by
      calc ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2)
          ≤ ravg (fun _ : G × G => (48 * q) ^ 2) := ravg_mono fun p => by
            nlinarith [hlam_F0 p.1 p.2, norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
        _ = (48 * q) ^ 2 := ravg_const _
    have hsum := ravg_add_sq_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by linarith) (by linarith) h1 h2
    linarith [show (16 * q + 48 * q) ^ 2 = (64 * q) ^ 2 by ring]

/- #### Lemma A.3: Structure of Exact Scalar 2-Cocycles on `𝔽ₚⁿ` (`p ≠ 2`) -/

/-- Lemma A.3 (Exact scalar 2-cocycles on `𝔽ₚⁿ` for odd prime `p`): every phase 2-cocycle `F0`
on `Fin n → ZMod p` has the form `c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b)`. -/
lemma exact_cocycle_structure {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (F0 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ)
    (hF0_norm : ∀ a b, ‖F0 a b‖ = 1)
    (hF0_coc : ∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) :
    ∃ (c : ℂ) (v : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      ‖c‖ = 1 ∧ (∀ x, ‖v x‖ = 1) ∧
      ∀ a b, F0 a b = c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : ∀ x y, F0 x y ≠ 0 := fun x y h => by
    have := hF0_norm x y; rw [h, norm_zero] at this; norm_num at this
  let c0 : ℂ := F0 0 0
  have hc0_norm : ‖c0‖ = 1 := hF0_norm 0 0
  have hF0_zero_right : ∀ a, F0 a 0 = c0 := by
    intro a
    have h := hF0_coc a 0 0
    rw [add_zero, zero_add] at h
    exact mul_right_cancel₀ (hne a 0) h
  have hF0_zero_left : ∀ b, F0 0 b = c0 := by
    intro b
    have h := hF0_coc 0 0 b
    rw [zero_add, zero_add] at h
    exact mul_right_cancel₀ (hne 0 b) h.symm
  -- Normalize `σ a b = F0 a b * star c0`.
  let σ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => F0 a b * star c0
  have hσ_norm : ∀ a b, ‖σ a b‖ = 1 := fun a b => by
    simp [σ, hF0_norm, hc0_norm]
  have hσ_ne : ∀ a b, σ a b ≠ 0 := fun a b h => by
    have := hσ_norm a b; rw [h, norm_zero] at this; norm_num at this
  have hσ_zero_r : ∀ a, σ a 0 = 1 := fun a => by
    dsimp only [σ]; rw [hF0_zero_right a, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_zero_l : ∀ b, σ 0 b = 1 := fun b => by
    dsimp only [σ]; rw [hF0_zero_left b, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_coc : ∀ a b c, σ a b * σ (a + b) c = σ b c * σ a (b + c) := by
    intro a b c
    have h := hF0_coc a b c
    calc σ a b * σ (a + b) c = (F0 a b * F0 (a + b) c) * (star c0 * star c0) := by
          simp only [σ]; ring
      _ = (F0 b c * F0 a (b + c)) * (star c0 * star c0) := by rw [h]
      _ = σ b c * σ a (b + c) := by simp only [σ]; ring
  -- Commutator `κ a b = σ a b * star (σ b a)` is bi-additive and alternating!
  let κ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => σ a b * star (σ b a)
  have hσ_unit : ∀ x y, σ x y * star (σ x y) = 1 := fun x y => by
    rw [mul_star_self_eq_norm_sq, hσ_norm]; simp
  have hκ_add_left : ∀ a b c, κ (a + b) c = κ a c * κ b c := by
    intro a b c
    have h1 := hσ_coc a b c
    have h2 := hσ_coc a c b
    have h3 := hσ_coc c a b
    have hprod : (σ a b * σ (a + b) c) * (σ c a * σ (c + a) b) * (σ c b * σ a (c + b)) =
        (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := by
      rw [h1, h3, ← h2]
    rw [add_comm c a, add_comm c b] at hprod
    have hcancel : σ (a + b) c * σ c a * σ c b = σ b c * σ c (a + b) * σ a c := by
      have hne3 : σ a b * σ (a + c) b * σ a (b + c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hσ_ne _ _) (hσ_ne _ _)) (hσ_ne _ _)
      apply mul_left_cancel₀ hne3
      calc (σ a b * σ (a + c) b * σ a (b + c)) * (σ (a + b) c * σ c a * σ c b)
          = (σ a b * σ (a + b) c) * (σ c a * σ (a + c) b) * (σ c b * σ a (b + c)) := by ring
        _ = (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := hprod
        _ = (σ a b * σ (a + c) b * σ a (b + c)) * (σ b c * σ c (a + b) * σ a c) := by ring
    calc κ (a + b) c = σ (a + b) c * star (σ c (a + b)) *
            (σ c a * star (σ c a)) * (σ c b * star (σ c b)) := by
          rw [hσ_unit, hσ_unit, mul_one, mul_one]
      _ = (σ (a + b) c * σ c a * σ c b) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by ring
      _ = (σ b c * σ c (a + b) * σ a c) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by
          rw [hcancel]
      _ = (σ c (a + b) * star (σ c (a + b))) * (σ a c * star (σ c a)) * (σ b c * star (σ c b)) := by ring
      _ = κ a c * κ b c := by rw [hσ_unit, one_mul]
  have hκ_skew : ∀ a b, κ b a = star (κ a b) := fun a b => by
    simp only [κ, star_mul', star_star, mul_comm]
  have hκ_add_right : ∀ a b c, κ a (b + c) = κ a b * κ a c := by
    intro a b c
    rw [← star_star (κ a (b + c)), ← hκ_skew, hκ_add_left, star_mul', ← hκ_skew, ← hκ_skew,
      mul_comm]
  have hκ_zero_l : ∀ b, κ 0 b = 1 := fun b => by simp [κ, hσ_zero_l, hσ_zero_r]
  have hκ_nsmul_l : ∀ (k : ℕ) a b, κ (k • a) b = κ a b ^ k := by
    intro k a b; induction k with
    | zero => simp [hκ_zero_l]
    | succ k ih => rw [succ_nsmul, hκ_add_left, ih, pow_succ]
  have hκ_pow_p : ∀ a b, κ a b ^ p = 1 := by
    intro a b
    rw [← hκ_nsmul_l p a b]
    have hp0 : p • a = 0 := by
      ext i; simp
    rw [hp0, hκ_zero_l]
  -- Extract unique `A a b : ZMod p` with `ZMod.stdAddChar (A a b) = κ a b`.
  have hA_ex : ∀ a b, ∃! t : ZMod p, ZMod.stdAddChar t = κ a b :=
    fun a b => exists_stdAddChar_of_pow_eq_one (hκ_pow_p a b)
  choose A hA _ using hA_ex
  have hA_add_l : ∀ a b c, A (a + b) c = A a c + A b c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_left])
  have hA_add_r : ∀ a b c, A a (b + c) = A a b + A a c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_right])
  have hA_skew : ∀ a b, A b a = -A a b := fun a b =>
    stdAddChar_injective (by rw [← star_stdAddChar, hA, hA, hκ_skew])
  have hA_smul_l : ∀ (s : ZMod p) a b, A (s • a) b = s * A a b := by
    intro s a b
    have hnat : ∀ k : ℕ, A (k • a) b = (k : ZMod p) * A a b := by
      intro k; induction k with
      | zero =>
        have hA0 : A 0 b = 0 :=
          stdAddChar_injective (by rw [hA, AddChar.map_zero_eq_one, hκ_zero_l])
        simp [hA0]
      | succ k ih => rw [succ_nsmul, hA_add_l, ih]; push_cast; ring
    have hs : s • a = s.val • a := by
      ext i; simp
    rw [hs, hnat s.val, ZMod.natCast_zmod_val]
  have hA_smul_r : ∀ (s : ZMod p) a b, A a (s • b) = s * A a b := by
    intro s a b
    rw [← neg_neg (A a (s • b)), ← hA_skew, hA_smul_l, hA_skew]; ring
  -- Divide `A` by `2` (valid since `p` is an odd prime!).
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hprime : p.Prime := Fact.out
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hprime.two_le
    exact hp2 (le_antisymm hle hge)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun a =>
        { toFun := fun b => inv2 * A a b
          map_add' := fun b c => by rw [hA_add_r, mul_add]
          map_smul' := fun s b => by simp [hA_smul_r]; ring }
      map_add' := fun a b => by ext c; simp [hA_add_l, mul_add]
      map_smul' := fun s a => by ext c; simp [hA_smul_l]; ring }
  -- Form symmetric normalized cocycle `σ1 a b = σ a b * star (ZMod.stdAddChar (B a b))`.
  let σ1 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
    fun a b => σ a b * star (ZMod.stdAddChar (B a b))
  have hσ1_norm : ∀ a b, ‖σ1 a b‖ = 1 := fun a b => by
    simp [σ1, hσ_norm]
  have hσ1_zero_r : ∀ a, σ1 a 0 = 1 := fun a => by
    simp [σ1, hσ_zero_r]
  have hσ1_coc : ∀ a b c, σ1 a b * σ1 (a + b) c = σ1 b c * σ1 a (b + c) := by
    intro a b c
    have hB : B a b + B (a + b) c = B b c + B a (b + c) := by
      simp only [map_add, LinearMap.add_apply]; ring
    have hchi : star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c)) =
        star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c))) := by
      rw [← star_mul', ← star_mul', ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB]
    calc σ1 a b * σ1 (a + b) c
        = (σ a b * σ (a + b) c) * (star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c))) := by
          simp only [σ1]; ring
      _ = (σ b c * σ a (b + c)) * (star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c)))) := by
          rw [hσ_coc, hchi]
      _ = σ1 b c * σ1 a (b + c) := by simp only [σ1]; ring
  have hσ1_symm : ∀ a b, σ1 a b = σ1 b a := by
    intro a b
    have hBdiff : B a b - B b a = A a b := by
      change inv2 * A a b - inv2 * A b a = A a b
      rw [hA_skew a b]
      have : inv2 * A a b - inv2 * -A a b = (2 : ZMod p) * inv2 * A a b := by ring
      rw [this, mul_inv_cancel₀ h2_ne, one_mul]
    have hchi_eq : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a)) = κ a b := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, hBdiff, hA]
    have hch1 : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
      rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
    calc σ1 a b = σ a b * star (ZMod.stdAddChar (B a b)) * (σ b a * star (σ b a)) := by
          rw [hσ_unit, mul_one]
      _ = κ a b * σ b a * star (ZMod.stdAddChar (B a b)) := by dsimp only [κ]; ring
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a))) * σ b a *
          star (ZMod.stdAddChar (B a b)) := by rw [hchi_eq]
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (σ b a * star (ZMod.stdAddChar (B b a))) := by ring
      _ = σ1 b a := by rw [hch1, one_mul]
  -- Split symmetric normalized cocycle `σ1` along standard basis vectors `e_i = Pi.single i 1`.
  let e : Fin n → (Fin n → ZMod p) := fun i => Pi.single i (1 : ZMod p)
  have h1d : ∀ i : Fin n, ∃ f : ZMod p → ℂ, (∀ s, ‖f s‖ = 1) ∧
      ∀ s t : ZMod p, f (s + t) = f s * f t * σ1 (s • e i) (t • e i) := by
    intro i
    let P : ℕ → ℂ := Nat.rec 1 (fun k acc => acc * σ1 ((k : ZMod p) • e i) (e i))
    have hP_norm : ∀ k, ‖P k‖ = 1 := by
      intro k; induction k with
      | zero => simp [P]
      | succ k ih => simp [P, ih, hσ1_norm]
    let z : ℂ := P p
    have hz_norm : ‖z‖ = 1 := hP_norm p
    let u : ℂ := Complex.exp (-(z.arg / (p : ℝ) : ℝ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      have : -(z.arg / (p : ℝ) : ℝ) * Complex.I = (((-(z.arg / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [u]; rw [this, Complex.norm_exp_ofReal_mul_I]
    have hu_pow : u ^ p * z = 1 := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hz_exp : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z; simpa [hz_norm] using this.symm
      dsimp only [u]
      rw [← Complex.exp_nat_mul]
      conv_lhs => arg 2; rw [hz_exp]
      rw [← Complex.exp_add]
      have h0 : (p : ℂ) * (-(z.arg / (p : ℝ) : ℝ) * Complex.I) + (z.arg : ℂ) * Complex.I = 0 := by
        push_cast; field_simp; ring
      rw [h0, Complex.exp_zero]
    let g : ℕ → ℂ := fun k => u ^ k * P k
    have hg_norm : ∀ k, ‖g k‖ = 1 := fun k => by
      simp [g, norm_pow, hu_norm, hP_norm]
    have hg_add : ∀ a b : ℕ, g (a + b) = g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) := by
      intro a b; induction b with
      | zero => simp [g, P, hσ1_zero_r]
      | succ b ih =>
        have hstep : g (a + (b + 1)) = g (a + b) * u * σ1 (((a + b : ℕ) : ZMod p) • e i) (e i) := by
          simp only [g, ← add_assoc, P, pow_succ]; ring
        have hstep_b : g (b + 1) = g b * u * σ1 ((b : ZMod p) • e i) (e i) := by
          simp only [g, P, pow_succ]; ring
        rw [hstep, ih, hstep_b]
        have hcoc := hσ1_coc ((a : ZMod p) • e i) ((b : ZMod p) • e i) (e i)
        have hadd1 : ((a : ZMod p) • e i) + ((b : ZMod p) • e i) = (((a + b : ℕ) : ZMod p) • e i) := by
          rw [← add_smul]; push_cast; rfl
        have hadd2 : ((b : ZMod p) • e i) + (e i) = (((b + 1 : ℕ) : ZMod p) • e i) := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hadd1, hadd2] at hcoc
        calc g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) * u *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)
            = g a * g b * u * (σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)) := by ring
          _ = g a * g b * u * (σ1 ((b : ZMod p) • e i) (e i) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i)) := by rw [hcoc]
          _ = g a * (g b * u * σ1 ((b : ZMod p) • e i) (e i)) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i) := by ring
    have hg_mod : ∀ k : ℕ, g (k % p) = g k := by
      have hper : ∀ m : ℕ, g (m + p) = g m := by
        intro m
        rw [hg_add, show g p = 1 from hu_pow, ZMod.natCast_self, zero_smul, hσ1_zero_r, mul_one, mul_one]
      intro k
      have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
      conv_rhs => rw [hdiv]
      induction (k / p) with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
    refine ⟨fun s => g s.val, fun s => hg_norm s.val, fun s t => ?_⟩
    dsimp only
    rw [ZMod.val_add, hg_mod, hg_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  choose fi hfi_norm hfi_add using h1d
  -- Fold along coordinates `0, 1, ..., n-1` to split `σ1` on all of `𝔽ₚⁿ`.
  let trunc : ∀ k : ℕ, (Fin n → ZMod p) → (Fin n → ZMod p) :=
    fun k x j => if j.val < k then x j else 0
  have htrunc_add : ∀ k x y, trunc k (x + y) = trunc k x + trunc k y := by
    intro k x y; ext j; simp only [trunc, Pi.add_apply]; split_ifs <;> simp
  have htrunc_zero : ∀ x, trunc 0 x = 0 := fun x => by ext j; simp [trunc]
  have htrunc_n : ∀ x, trunc n x = x := fun x => by ext j; simp [trunc, j.isLt]
  have htrunc_succ : ∀ (k : ℕ) (hk : k < n) (x : Fin n → ZMod p),
      trunc (k + 1) x = trunc k x + x ⟨k, hk⟩ • e ⟨k, hk⟩ := by
    intro k hk x; ext j
    simp only [trunc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    by_cases hlt : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : j.val = k
      · have hj : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj; simp
      · have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congr_arg Fin.val h)
        have hlt1 : ¬(j.val < k + 1) := by omega
        simp [hlt, hlt1, hne]
  have h4coc : ∀ X X' Y Y' : Fin n → ZMod p,
      σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y') =
      σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by
    intro X X' Y Y'
    have h1 := hσ1_coc X Y (X' + Y')
    have h2 := hσ1_coc X X' (Y + Y')
    have h3 := hσ1_coc Y X' Y'
    have h4 := hσ1_coc X' Y Y'
    have h34 : σ1 X' Y' * σ1 Y (X' + Y') = σ1 Y Y' * σ1 X' (Y + Y') := by
      rw [← h3, ← h4, hσ1_symm Y X', add_comm Y X']
    have hsum_eq : Y + (X' + Y') = X' + (Y + Y') := by abel
    calc σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y')
        = σ1 X' Y' * (σ1 X Y * σ1 (X + Y) (X' + Y')) := by ring
      _ = σ1 X' Y' * (σ1 Y (X' + Y') * σ1 X (Y + (X' + Y'))) := by rw [h1]
      _ = (σ1 X' Y' * σ1 Y (X' + Y')) * σ1 X (X' + (Y + Y')) := by rw [hsum_eq]; ring
      _ = (σ1 Y Y' * σ1 X' (Y + Y')) * σ1 X (X' + (Y + Y')) := by rw [h34]
      _ = σ1 Y Y' * (σ1 X' (Y + Y') * σ1 X (X' + (Y + Y'))) := by ring
      _ = σ1 Y Y' * (σ1 X X' * σ1 (X + X') (Y + Y')) := by rw [← h2]
      _ = σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by ring
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ vk : (Fin n → ZMod p) → ℂ, (∀ x, ‖vk x‖ = 1) ∧
        ∀ x y, vk (x + y) = vk x * vk y * σ1 (trunc k x) (trunc k y) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => norm_one, fun x y => by simp [htrunc_zero, hσ1_zero_r]⟩
    | succ k ih =>
      intro hk
      obtain ⟨vk, hvk_norm, hvk_add⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      let vk1 : (Fin n → ZMod p) → ℂ := fun x => vk x * fi i (x i) * σ1 (trunc k x) (x i • e i)
      refine ⟨vk1, fun x => by simp [vk1, hvk_norm, hfi_norm, hσ1_norm], fun x y => ?_⟩
      dsimp only [vk1]
      rw [hvk_add x y, Pi.add_apply, hfi_add i (x i) (y i), htrunc_add k x y, add_smul,
        htrunc_succ k hk x, htrunc_succ k hk y]
      have h4 := h4coc (trunc k x) (x i • e i) (trunc k y) (y i • e i)
      calc vk x * vk y * σ1 (trunc k x) (trunc k y) *
            (fi i (x i) * fi i (y i) * σ1 (x i • e i) (y i • e i)) *
            σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)
          = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (trunc k y) * σ1 (x i • e i) (y i • e i) *
              σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)) := by ring
        _ = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (x i • e i) * σ1 (trunc k y) (y i • e i) *
              σ1 (trunc k x + x i • e i) (trunc k y + y i • e i)) := by rw [h4]
        _ = vk x * fi i (x i) * σ1 (trunc k x) (x i • e i) *
            (vk y * fi i (y i) * σ1 (trunc k y) (y i • e i)) *
            σ1 (trunc k x + x i • e i) (trunc k y + y i • e i) := by ring
  obtain ⟨v, hv_norm, hv_add⟩ := hind n le_rfl
  refine ⟨c0, v, B, hc0_norm, hv_norm, fun a b => ?_⟩
  have hv_ab : v (a + b) = v a * v b * σ1 a b := by
    simpa [htrunc_n] using hv_add a b
  have hvs : ∀ x, v x * star (v x) = 1 := fun x => by rw [mul_star_self_eq_norm_sq, hv_norm]; simp
  have hcs : c0 * star c0 = 1 := by rw [mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hBs : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  calc F0 a b = F0 a b * (c0 * star c0) * (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (v a * star (v a)) * (v b * star (v b)) := by
        rw [hcs, hBs, hvs, hvs]; ring
    _ = c0 * ZMod.stdAddChar (B a b) * (v a * v b * (F0 a b * star c0 * star (ZMod.stdAddChar (B a b)))) *
        star (v a) * star (v b) := by ring
    _ = c0 * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
        rw [← hv_ab]

/- #### Theorem A.1 and Corollary A.4: Near-Equality Stability -/

/-- Theorem A.1 (Near-equality stability in reflected coordinates): for any 1-bounded
`f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ` (odd prime `p ≠ 2`), there exists a global test phase
`s(x, y) = a x * b y * c (x - y) * ZMod.stdAddChar (B x y)` (with `‖a‖ = ‖b‖ = ‖c‖ = 1`)
such that `E_{x,y} ‖f (x, y) - s (x, y)‖² ≤ 32768 * (1 - cubeAvg f)`. -/
lemma near_equality_stability {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ (a b c : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧ (∀ d, ‖c d‖ = 1) ∧
      ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖f z - a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)‖ ^ 2) ≤
      32768 * (1 - cubeAvg f) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set ε : ℝ := 1 - cubeAvg f
  have hε0 : 0 ≤ ε := by
    have hle : cubeAvg f ≤ 1 := by
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4']
      calc ravg (fun h => boxNorm4' (multiplicativeDerivative (h, h) f))
          ≤ ravg (fun _ => (1 : ℝ)) := ravg_mono fun h => boxNorm4'_le_one fun z => by
            simp only [multiplicativeDerivative, norm_mul, norm_star]
            exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
        _ = 1 := ravg_const _
    linarith
  by_cases hbig : (1 : ℝ) / 16384 ≤ ε
  · -- Trivial case `ε ≥ 1/16384`: choose constant phase `u0` with `Re E f * star u0 ≥ 0`.
    let μ : ℂ := avg f
    let u0 : ℂ := if μ = 0 then 1 else μ / (‖μ‖ : ℂ)
    have hu0 : ‖u0‖ = 1 := by
      dsimp only [u0]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hre_nn : 0 ≤ (avg (fun z => f z * star u0)).re := by
      have : avg (fun z => f z * star u0) = μ * star u0 := by
        unfold avg μ; dsimp only; rw [← Finset.sum_mul, ← mul_assoc]; rfl
      rw [this]; dsimp only [u0]; split_ifs with h0
      · simp [h0]
      · have hprod : μ * star (μ / (‖μ‖ : ℂ)) = (‖μ‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc',
            ← Complex.star_def, mul_star_self_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
        rw [hprod, Complex.ofReal_re]; exact norm_nonneg _
    refine ⟨fun _ => u0, fun _ => 1, fun _ => 1, 0,
      fun _ => hu0, fun _ => norm_one, fun _ => norm_one, ?_⟩
    have hbd : ravg (fun z => ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2) ≤ 2 := by
      have h1 : ∀ z, ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2 =
          ‖f z‖ ^ 2 + 1 - 2 * (f z * star u0).re := by
        intro z
        simp only [LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]
        rw [norm_sub_sq (𝕜 := ℂ), hu0, one_pow]
        have hin : RCLike.re (inner ℂ (f z) u0) = (f z * star u0).re := by
          change (u0 * star (f z)).re = (f z * star u0).re
          have hconj : star (f z * star u0) = u0 * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [h1, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      have havg_re : ravg (fun z => (f z * star u0).re) = (avg (fun z => f z * star u0)).re :=
        (avg_re _).symm
      linarith
    linarith
  · -- Main case `ε < 1/16384`.
    push Not at hbig
    -- Polar decomposition `f z = ‖f z‖ * g z` with `‖g z‖ = 1`.
    let g : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ := fun z =>
      if f z = 0 then 1 else f z / (‖f z‖ : ℂ)
    have hg_norm : ∀ z, ‖g z‖ = 1 := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hfg : ∀ z, f z = (‖f z‖ : ℂ) * g z := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp [h0]
      · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    -- Relate `cubeAvg f` to the cube product of `m = |f|` and `C = cube(g)`.
    let Ccube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
      fun X Y a b c =>
        rectProd (multiplicativeDerivative (b, b) g) (X, X + a, Y - b, Y - b - c)
    let mcube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ :=
      fun X Y a b c =>
        ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
        ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
    have hcube_eq : cubeAvg f =
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          mcube X Y a b c * (Ccube X Y a b c).re))))) := by
      -- Rewrite `cubeAvg f` by shifting `(x0, x1, y0, y1) = (X, X+a, Y-b, Y-b-c)`.
      have hinner : ∀ b : Fin n → ZMod p,
          boxNorm4' (multiplicativeDerivative (b, b) f) =
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun c =>
            mcube X Y a b c * (Ccube X Y a b c).re)))) := by
        intro b
        have hre : boxNorm4' (multiplicativeDerivative (b, b) f) =
            (avg (fun w : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
              rectProd (multiplicativeDerivative (b, b) f) w)).re := rfl
        rw [hre]
        let e : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) ≃
            ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) :=
          { toFun := fun ⟨X, Y, a, c⟩ => (X, X + a, Y - b, Y - b - c)
            invFun := fun ⟨x0, x1, y0, y1⟩ => (x0, y0 + b, x1 - x0, y0 - y1)
            left_inv := fun ⟨X, Y, a, c⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩
            right_inv := fun ⟨x0, x1, y0, y1⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩ }
        rw [← avg_equiv e, avg_re, ravg_prod]
        refine ravg_congr fun X => ?_
        rw [ravg_prod]
        refine ravg_congr fun Y => ?_
        rw [ravg_prod]
        refine ravg_congr fun a => ravg_congr fun c => ?_
        have hfac : rectProd (multiplicativeDerivative (b, b) f) (e (X, Y, a, c)) =
            (mcube X Y a b c : ℂ) * Ccube X Y a b c := by
          have h1 : Y - b + b = Y := by abel
          have h2 : Y - b - c + b = Y - c := by abel
          have hmd : ∀ z, multiplicativeDerivative (b, b) f z =
              ((‖f z‖ * ‖f (z + (b, b))‖ : ℝ) : ℂ) * multiplicativeDerivative (b, b) g z := by
            intro z
            simp only [multiplicativeDerivative]
            conv_lhs => arg 1; rw [hfg z]
            conv_lhs => arg 2; rw [hfg (z + (b, b))]
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          simp only [e, Equiv.coe_fn_mk, rectProd, Ccube, mcube, hmd, Prod.mk_add_mk, h1, h2,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [hfac, Complex.re_ofReal_mul]
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4', hinner]
      rw [ravg_comm (f := fun b X => _)]
      refine ravg_congr fun X => ?_
      rw [ravg_comm (f := fun b Y => _)]
      refine ravg_congr fun Y => ?_
      exact ravg_comm (f := fun b a => _)
    have hm_le1 : ∀ X Y a b c, 0 ≤ mcube X Y a b c ∧ mcube X Y a b c ≤ 1 := by
      intro X Y a b c
      dsimp only [mcube]
      constructor
      · positivity
      · exact mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one
          (mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
    have hC_re_le1 : ∀ X Y a b c, (Ccube X Y a b c).re ≤ 1 := by
      intro X Y a b c
      have hn : ‖Ccube X Y a b c‖ = 1 := by
        simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
      exact (Complex.re_le_norm _).trans hn.le
    have h1m_le_eps : ravg (fun z => 1 - ‖f z‖) ≤ ε := by
      have hm_le_f : ∀ X Y a b c, mcube X Y a b c ≤ ‖f (X, Y - b)‖ := by
        intro X Y a b c
        dsimp only [mcube]
        have h7 : ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
            ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖ ≤ 1 :=
          mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one
            (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
            (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
        calc ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
            = ‖f (X, Y - b)‖ * (‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖) := by ring
          _ ≤ ‖f (X, Y - b)‖ * 1 := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
          _ = ‖f (X, Y - b)‖ := mul_one _
      have havg_f : ravg (fun z => ‖f z‖) =
          ravg (fun X : Fin n → ZMod p => ravg (fun Y : Fin n → ZMod p =>
            ravg (fun _ : Fin n → ZMod p => ravg (fun b : Fin n → ZMod p =>
              ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖))))) := by
        rw [ravg_prod]
        refine ravg_congr fun X => ?_
        have h1 : ∀ Y b : Fin n → ZMod p, ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖) = ‖f (X, Y - b)‖ :=
          fun Y b => ravg_const _
        simp_rw [h1, ravg_const]
        rw [ravg_comm]
        have hsh : ∀ b : Fin n → ZMod p, ravg (fun Y => ‖f (X, Y - b)‖) = ravg (fun Y => ‖f (X, Y)‖) := by
          intro b
          have := ravg_add_right (-b) (fun Y => ‖f (X, Y)‖)
          simpa [sub_eq_add_neg] using this
        simp_rw [hsh, ravg_const]
      have hcube_le_m : cubeAvg f ≤
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
        rw [hcube_eq]
        refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
        calc mcube X Y a b c * (Ccube X Y a b c).re
            ≤ mcube X Y a b c * 1 := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
          _ = mcube X Y a b c := mul_one _
      have hm_le_avg : ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) ≤
          ravg (fun z => ‖f z‖) := by
        rw [havg_f]
        exact ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hm_le_f X Y a b c
      rw [ravg_sub, ravg_const]
      linarith
    have h1C_le_2eps :
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          ‖1 - Ccube X Y a b c‖ ^ 2))))) ≤ 4 * ε := by
      have hpt : ∀ X Y a b c, ‖1 - Ccube X Y a b c‖ ^ 2 ≤
          2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c)) := by
        intro X Y a b c
        have hn : ‖Ccube X Y a b c‖ = 1 := by
          simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
        have hsq : ‖1 - Ccube X Y a b c‖ ^ 2 = 2 * (1 - (Ccube X Y a b c).re) := by
          rw [norm_sub_sq (𝕜 := ℂ), norm_one, hn, one_pow]
          have hin : RCLike.re (inner ℂ (1 : ℂ) (Ccube X Y a b c)) = (Ccube X Y a b c).re := by
            simp [inner]
          rw [hin]; ring
        rw [hsq]
        have hC_ge : -1 ≤ (Ccube X Y a b c).re := by
          have := neg_abs_le (Ccube X Y a b c).re
          have habs : |(Ccube X Y a b c).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans hn.le
          linarith
        nlinarith [(hm_le1 X Y a b c).1, (hm_le1 X Y a b c).2, hC_re_le1 X Y a b c]
      calc ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              ‖1 - Ccube X Y a b c‖ ^ 2)))))
          ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c))))))) :=
            ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hpt X Y a b c
        _ = 2 * ((1 - cubeAvg f) +
            (1 - ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))))) := by
            simp only [ravg_const_mul, ravg_add, ravg_sub, ravg_const, ← hcube_eq]
        _ ≤ 4 * ε := by
            have hle : cubeAvg f ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
              rw [hcube_eq]
              refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
              have := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
              linarith
            linarith
    -- Pick `(X, Y)` where the `(a, b, c)` defect average is `≤ 4 * ε`.
    have hXY_ex : ∃ XY : (Fin n → ZMod p) × (Fin n → ZMod p),
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))) ≤ 4 * ε := by
      obtain ⟨XY, hXY⟩ := exists_le_ravg (fun XY : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))))
      rw [ravg_prod] at hXY
      exact ⟨XY, hXY.trans h1C_le_2eps⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := hXY_ex
    -- Define rectangle phase `F a b = g(X+a, Y-b) g(X, Y) star g(X+a, Y) star g(X, Y-b)`.
    let F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b =>
      g (X + a, Y - b) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b))
    have hF_norm : ∀ a b, ‖F a b‖ = 1 := fun a b => by
      simp [F, hg_norm]
    have hdef_eq : ∀ a b c, cocycleDefect F a b c = Ccube X Y a b c := by
      intro a b c
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      simp only [cocycleDefect, F, Ccube, rectProd, multiplicativeDerivative, Prod.mk_add_mk,
        star_mul', star_star]
      have h1 : Y - b + b = Y := by abel
      have h2 : Y - b - c + b = Y - c := by abel
      have h3 : Y - (b + c) = Y - b - c := by abel
      rw [h1, h2, h3, ← add_assoc X a b]
      calc g (X + b, Y - c) * g (X, Y) * star (g (X + b, Y)) * star (g (X, Y - c)) *
            (g (X + a, Y - b - c) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b - c))) *
            (star (g (X + a + b, Y - c)) * star (g (X, Y)) * g (X + a + b, Y) * g (X, Y - c)) *
            (star (g (X + a, Y - b)) * star (g (X, Y)) * g (X + a, Y) * g (X, Y - b))
          = (g (X, Y) * star (g (X, Y))) * (g (X, Y) * star (g (X, Y))) *
            (g (X, Y - c) * star (g (X, Y - c))) * (g (X + a, Y) * star (g (X + a, Y))) *
            (g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c)))) := by ring
        _ = g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c))) := by
              simp only [hgu, one_mul]
    -- Apply Lemma A.2 with `q = √(4 * ε) < 1/64`!
    set q : ℝ := Real.sqrt (4 * ε)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq_sq : q ^ 2 = 4 * ε := Real.sq_sqrt (by linarith)
    have hq_le : q ≤ 1 / 64 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      apply Real.sqrt_le_sqrt
      linarith
    have hdef_F : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2 := by
      rw [hq_sq]
      -- Permute `(a, b, x)` to `(x, a, b)` using `ravg_comm`.
      have hperm : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) =
          ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) := by
        simp_rw [hdef_eq]
        calc ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - Ccube X Y x a b‖ ^ 2)))
            = ravg (fun a => ravg (fun x => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_congr fun a => ravg_comm _
          _ = ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_comm _
      rw [hperm]; exact hXY
    obtain ⟨F0, hF0_norm, hF0_coc, hF_F0⟩ := cocycle_correction F hF_norm hq0 hq_le hdef_F
    -- Apply Lemma A.3 to `F0`.
    obtain ⟨c0, v0, B0, hc0_norm, hv0_norm, hF0_form⟩ := exact_cocycle_structure hp2 F0 hF0_norm hF0_coc
    -- Reconstruct the global reflected test phase `s(x, y)`.
    let a_fn : (Fin n → ZMod p) → ℂ := fun x =>
      c0 * g (x, Y) * star (g (X, Y)) * star (v0 (x - X)) *
      ZMod.stdAddChar (B0 x Y - B0 X Y)
    let b_fn : (Fin n → ZMod p) → ℂ := fun y =>
      g (X, y) * star (v0 (Y - y)) * ZMod.stdAddChar (B0 X y)
    let c_fn : (Fin n → ZMod p) → ℂ := fun d => v0 (d + (Y - X))
    let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := -B0
    have ha_norm : ∀ x, ‖a_fn x‖ = 1 := fun x => by
      simp [a_fn, hc0_norm, hg_norm, hv0_norm]
    have hb_norm : ∀ y, ‖b_fn y‖ = 1 := fun y => by
      simp [b_fn, hg_norm, hv0_norm]
    have hc_norm : ∀ d, ‖c_fn d‖ = 1 := fun d => hv0_norm _
    refine ⟨a_fn, b_fn, c_fn, B, ha_norm, hb_norm, hc_norm, ?_⟩
    let s : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ :=
      fun z => a_fn z.1 * b_fn z.2 * c_fn (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)
    have hs_norm : ∀ z, ‖s z‖ = 1 := fun z => by
      simp [s, ha_norm, hb_norm, hc_norm]
    have hgs_eq : ∀ a b : Fin n → ZMod p,
        ‖g (X + a, Y - b) - s (X + a, Y - b)‖ = ‖F a b - F0 a b‖ := by
      intro a b
      have hs_val : s (X + a, Y - b) =
          F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
        simp only [s, a_fn, b_fn, c_fn, B, hF0_form a b, LinearMap.neg_apply]
        have h1 : X + a - X = a := by abel
        have h2 : Y - (Y - b) = b := by abel
        have h3 : (X + a) - (Y - b) + (Y - X) = a + b := by abel
        rw [h1, h2, h3]
        have hB_id : B0 a b = (B0 (X + a) Y - B0 X Y) + B0 X (Y - b) + -B0 (X + a) (Y - b) := by
          simp only [map_add, map_sub, LinearMap.add_apply]; ring
        have hchi : ZMod.stdAddChar (B0 a b) =
            ZMod.stdAddChar (B0 (X + a) Y - B0 X Y) * ZMod.stdAddChar (B0 X (Y - b)) *
            ZMod.stdAddChar (-B0 (X + a) (Y - b)) := by
          rw [hB_id, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        rw [hchi]; ring
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      have hfac : g (X + a, Y - b) - s (X + a, Y - b) =
          (g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) * (F a b - F0 a b) := by
        rw [hs_val]; dsimp only [F]
        calc g (X + a, Y - b) - F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y))
            = g (X + a, Y - b) * (g (X, Y) * star (g (X, Y))) *
                (g (X + a, Y) * star (g (X + a, Y))) * (g (X, Y - b) * star (g (X, Y - b))) -
              F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
                rw [hgu, hgu, hgu]; ring
          _ = _ := by ring
      rw [hfac, norm_mul]
      have hunit : ‖g (X + a, Y) * g (X, Y - b) * star (g (X, Y))‖ = 1 := by
        simp [hg_norm]
      rw [hunit, one_mul]
    have hgs_L2 : ravg (fun z => ‖g z - s z‖ ^ 2) ≤ (64 * q) ^ 2 := by
      let e : ((Fin n → ZMod p) × (Fin n → ZMod p)) ≃ ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
        { toFun := fun ⟨a, b⟩ => (X + a, Y - b)
          invFun := fun ⟨x, y⟩ => (x - X, Y - y)
          left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      rw [← ravg_equiv e, ravg_prod]
      have : ∀ a b, ‖g (e (a, b)) - s (e (a, b))‖ ^ 2 = ‖F a b - F0 a b‖ ^ 2 := fun a b => by
        simp only [e, Equiv.coe_fn_mk]; rw [hgs_eq]
      simp_rw [this]; exact hF_F0
    -- Pass from `‖g - s‖_2²` to `‖f - s‖_2²` using `E |f - g| = E (1 - |f|) ≤ ε`.
    have hfg_dist : ∀ z, ‖f z - g z‖ = 1 - ‖f z‖ := by
      intro z
      have : f z - g z = (((‖f z‖ - 1 : ℝ) : ℂ)) * g z := by
        conv_lhs => rw [hfg z]
        push_cast; ring
      rw [this, norm_mul, hg_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hf z])]
      ring
    have hre_gs : 1 - (1 / 2 : ℝ) * (64 * q) ^ 2 ≤ ravg (fun z => (g z * star (s z)).re) := by
      have hexp : ∀ z, ‖g z - s z‖ ^ 2 = 2 - 2 * (g z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hg_norm, hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (g z) (s z)) = (g z * star (s z)).re := by
          change (s z * star (g z)).re = (g z * star (s z)).re
          have hconj : star (g z * star (s z)) = s z * star (g z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_const, ravg_const_mul] at hgs_L2
      linarith
    have hre_fs : 1 - 16384 * ε ≤ ravg (fun z => (f z * star (s z)).re) := by
      have hdiff : ravg (fun z => (g z * star (s z)).re) - ravg (fun z => (f z * star (s z)).re) ≤ ε := by
        rw [← ravg_sub]
        calc ravg (fun z => (g z * star (s z)).re - (f z * star (s z)).re)
            ≤ ravg (fun z => 1 - ‖f z‖) := ravg_mono fun z => by
              rw [← Complex.sub_re, ← sub_mul]
              calc ((g z - f z) * star (s z)).re ≤ ‖(g z - f z) * star (s z)‖ := Complex.re_le_norm _
                _ = ‖f z - g z‖ * ‖s z‖ := by rw [norm_mul, norm_star, norm_sub_rev]
                _ = 1 - ‖f z‖ := by rw [hfg_dist, hs_norm, mul_one]
          _ ≤ ε := h1m_le_eps
      linarith [hq_sq]
    have hfs_L2 : ravg (fun z => ‖f z - s z‖ ^ 2) ≤ 2 * (1 - ravg (fun z => (f z * star (s z)).re)) := by
      have hexp : ∀ z, ‖f z - s z‖ ^ 2 = ‖f z‖ ^ 2 + 1 - 2 * (f z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (f z) (s z)) = (f z * star (s z)).re := by
          change (s z * star (f z)).re = (f z * star (s z)).re
          have hconj : star (f z * star (s z)) = s z * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      linarith
    linarith

/-- Corollary A.4 (Near-equality stability restricted to a product of cosets `C = (a0 + H) × (b0 + H)`):
given a subspace `H ≤ 𝔽ₚⁿ` and 1-bounded `g : H × H → ℂ` representing a function on `C`,
there exists a GLOBAL test phase `s(a, b) = u a * v b * w (a - b) * ZMod.stdAddChar (B a b)`
on `𝔽ₚⁿ × 𝔽ₚⁿ` whose restriction to `(a0 + H) × (b0 + H)` approximates `g` with squared `L²` error
at most `32768 * (1 - cubeAvg g)`. -/
lemma near_equality_coset_prod {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥H]
    (a0 b0 : Fin n → ZMod p)
    (g : ↥H × ↥H → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∃ (u v w : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
      ravg (fun z : ↥H × ↥H =>
        ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
          ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
      32768 * (1 - cubeAvg g) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let d := Module.finrank (ZMod p) H
  let eH : (Fin d → ZMod p) ≃ₗ[ZMod p] ↥H := (Module.finBasis (ZMod p) H).equivFun.symm
  -- Pull `g` back to `(Fin d → ZMod p) × (Fin d → ZMod p)`.
  let g' : (Fin d → ZMod p) × (Fin d → ZMod p) → ℂ := fun z => g (eH z.1, eH z.2)
  have hcube_eq : cubeAvg g' = cubeAvg g := by
    unfold cubeAvg
    simp_rw [boxNorm4_eq_boxNorm4']
    rw [← ravg_equiv eH.toEquiv]
    refine ravg_congr fun h => ?_
    unfold boxNorm4'
    let e4 : ((Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p)) ≃
        (↥H × ↥H × ↥H × ↥H) :=
      Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv eH.toEquiv))
    rw [← avg_equiv e4]
    congr 1; refine avg_congr fun ⟨x0, x1, y0, y1⟩ => ?_
    simp [e4, multiplicativeDerivative, g', map_add]
  obtain ⟨aH, bH, cH, BH, haH, hbH, hcH, hbound⟩ :=
    near_equality_stability hp2 g' (fun z => hg (eH z.1, eH z.2))
  -- Extend `BH` to a global bilinear form on `𝔽ₚⁿ` via a complement `Q` of `H`.
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl H
  let π : (Fin n → ZMod p) →ₗ[ZMod p] ↥H := H.projectionOnto Q hQ
  have hπ_mem : ∀ x : ↥H, π x.1 = x := H.projectionOnto_apply_left hQ
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x =>
        { toFun := fun y => BH (eH.symm (π x)) (eH.symm (π y))
          map_add' := fun y1 y2 => by simp [map_add]
          map_smul' := fun s y => by simp [map_smul] }
      map_add' := fun x1 x2 => by ext y; simp [map_add]
      map_smul' := fun s x => by ext y; simp [map_smul] }
  let u : (Fin n → ZMod p) → ℂ := fun x =>
    if hx : x - a0 ∈ H then
      aH (eH.symm ⟨x - a0, hx⟩) * ZMod.stdAddChar (-B x b0 + B a0 b0)
    else 1
  let v : (Fin n → ZMod p) → ℂ := fun y =>
    if hy : y - b0 ∈ H then
      bH (eH.symm ⟨y - b0, hy⟩) * ZMod.stdAddChar (-B a0 y)
    else 1
  let w : (Fin n → ZMod p) → ℂ := fun d_vec =>
    if hd : d_vec - (a0 - b0) ∈ H then
      cH (eH.symm ⟨d_vec - (a0 - b0), hd⟩)
    else 1
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    dsimp only [u]; split_ifs
    · simp [haH]
    · exact norm_one
  have hv_norm : ∀ y, ‖v y‖ = 1 := fun y => by
    dsimp only [v]; split_ifs
    · simp [hbH]
    · exact norm_one
  have hw_norm : ∀ d_vec, ‖w d_vec‖ = 1 := fun d_vec => by
    dsimp only [w]; split_ifs
    · exact hcH _
    · exact norm_one
  refine ⟨u, v, w, B, hu_norm, hv_norm, hw_norm, ?_⟩
  let e2 : ((Fin d → ZMod p) × (Fin d → ZMod p)) ≃ (↥H × ↥H) :=
    Equiv.prodCongr eH.toEquiv eH.toEquiv
  rw [← hcube_eq, ← ravg_equiv e2]
  refine (le_of_eq ?_).trans hbound
  refine ravg_congr fun ⟨x, y⟩ => ?_
  have hxH : (a0 + (eH x).1) - a0 = (eH x).1 := by abel
  have hyH : (b0 + (eH y).1) - b0 = (eH y).1 := by abel
  have hdH : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) = (eH (x - y)).1 := by
    rw [map_sub]; simp only [Submodule.coe_sub]; abel
  have hu_val : u (a0 + (eH x).1) = aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) := by
    have hmem : (a0 + (eH x).1) - a0 ∈ H := by rw [hxH]; exact (eH x).2
    simp only [u, dite_eq_left hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hxH
  have hv_val : v (b0 + (eH y).1) = bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) := by
    have hmem : (b0 + (eH y).1) - b0 ∈ H := by rw [hyH]; exact (eH y).2
    simp only [v, dite_eq_left hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hyH
  have hw_val : w ((a0 + (eH x).1) - (b0 + (eH y).1)) = cH (x - y) := by
    have hmem : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) ∈ H := by
      rw [hdH]; exact (eH (x - y)).2
    simp only [w, dite_eq_left hmem]
    congr 1; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hdH
  have hB_val : (-B (a0 + (eH x).1) b0 + B a0 b0) + (-B a0 (b0 + (eH y).1)) +
      B (a0 + (eH x).1) (b0 + (eH y).1) = BH x y := by
    have hBxy : B (eH x).1 (eH y).1 = BH x y := by
      simp [B, hπ_mem]
    rw [← hBxy]
    simp only [map_add, LinearMap.add_apply]; ring
  have hchi : ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) = ZMod.stdAddChar (BH x y) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB_val]
  simp only [e2, Equiv.prodCongr_apply, Prod.map_apply, LinearEquiv.coe_toEquiv, g']
  rw [hu_val, hv_val, hw_val]
  have hprod : aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      (bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1))) * cH (x - y) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) =
      aH x * bH y * cH (x - y) * ZMod.stdAddChar (BH x y) := by
    rw [← hchi]; ring
  rw [hprod]

end NearEqualityStability

end Green55
