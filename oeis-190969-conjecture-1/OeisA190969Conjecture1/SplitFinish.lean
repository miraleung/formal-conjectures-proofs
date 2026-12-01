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

public import OeisA190969Conjecture1.SplitEndo
public import Mathlib

/-!
# Hensel Lift, Mod-`p` GCD Lemma, Mod-`p²` Supercongruence, and Main Assembly
-/

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace OeisA190969

namespace Conjecture1Proof

open Polynomial Finset

namespace SplitCase

/- ### Module 4: Hensel Lift, Mod-`p` GCD Lemma, Mod-`p³` Congruence, and Final Theorems -/

section Module4

open Polynomial EtaRing

/- #### 4.1 ZMod Utilities & Hensel Lift of `√(-7)` to `ZMod (p^3)` -/

lemma zmod_coprime_mul_inv {n m : ℕ} (h : Nat.Coprime n m) :
    (n : ZMod m) * (n : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (n : ZMod m) ((ZMod.isUnit_iff_coprime n m).mpr h)

lemma zmod_two_mul_inv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹ = 1 := by
  have hcop2 : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  simpa using zmod_coprime_mul_inv (hcop2.pow_right k)

lemma exists_sqrt_neg7_mod_p3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ s₀ : ZMod (p ^ 3), s₀ ^ 2 = -7 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hsq
  have hr_sq : r ^ 2 = (-7 : ZMod p) := by rw [sq]; exact hr.symm
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr_sq
    have h7 : (7 : ZMod p) = 0 := by linear_combination hr_sq
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h7)
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h2r_ne : (2 * r : ZMod p) ≠ 0 := mul_ne_zero h2_ne hr_ne
  let inv2r : ZMod p := (2 * r)⁻¹
  have h2r_inv : (2 * r) * inv2r = 1 := mul_inv_cancel₀ h2r_ne
  let r0 : ℤ := (r.val : ℤ)
  let u : ℤ := (inv2r.val : ℤ)
  have hp_r0 : (p : ℤ) ∣ r0 ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r0, ZMod.natCast_zmod_val]
    rw [hr_sq]; ring
  have hp_inv : (p : ℤ) ∣ 1 - 2 * r0 * u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r0, u, ZMod.natCast_zmod_val]
    linear_combination -h2r_inv
  let r1 : ℤ := r0 - (r0 ^ 2 + 7) * u
  have hp2_r1 : (p : ℤ) ^ 2 ∣ r1 ^ 2 + 7 := by
    have hid : r1 ^ 2 + 7 = (r0 ^ 2 + 7) * (1 - 2 * r0 * u) + (r0 ^ 2 + 7) ^ 2 * u ^ 2 := by
      simp only [r1]; ring
    rw [hid]
    obtain ⟨a, ha⟩ := hp_r0
    obtain ⟨b, hb⟩ := hp_inv
    refine ⟨a * b + a ^ 2 * u ^ 2, ?_⟩
    rw [ha, hb]; ring
  have hp_inv1 : (p : ℤ) ∣ 1 - 2 * r1 * u := by
    have hid : 1 - 2 * r1 * u = (1 - 2 * r0 * u) + 2 * (r0 ^ 2 + 7) * u ^ 2 := by
      simp only [r1]; ring
    rw [hid]
    exact dvd_add hp_inv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_r0 2) _)
  let r2 : ℤ := r1 - (r1 ^ 2 + 7) * u
  have hp3_r2 : ((p ^ 3 : ℕ) : ℤ) ∣ r2 ^ 2 + 7 := by
    have hid : r2 ^ 2 + 7 = (r1 ^ 2 + 7) * (1 - 2 * r1 * u) + (r1 ^ 2 + 7) ^ 2 * u ^ 2 := by
      simp only [r2]; ring
    rw [hid, Nat.cast_pow]
    obtain ⟨a, ha⟩ := hp2_r1
    obtain ⟨b, hb⟩ := hp_inv1
    refine ⟨a * b + (p : ℤ) * a ^ 2 * u ^ 2, ?_⟩
    rw [ha, hb]; ring
  refine ⟨(r2 : ZMod (p ^ 3)), ?_⟩
  have hz : ((r2 ^ 2 + 7 : ℤ) : ZMod (p ^ 3)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp3_r2
  push_cast at hz
  linear_combination hz

lemma zmod_dvd_p_of_proj_eq_zero {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 3))
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 3)) ∣ x := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hval : (x.val : ZMod p) = 0 := by
    have h1 := congr_arg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast, hx] at h1
    exact h1
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  refine ⟨(q : ZMod (p ^ 3)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

lemma zmod_cancel_p_to_sq {p : ℕ} (hp : p.Prime) {x y : ZMod (p ^ 3)}
    (h : (p : ZMod (p ^ 3)) * x = (p : ZMod (p ^ 3)) * y) :
    ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2)) x =
      ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2)) y := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let proj2 := ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2))
  set z := x - y
  have hpz : (p : ZMod (p ^ 3)) * z = 0 := by simp only [z, mul_sub]; exact sub_eq_zero.mpr h
  have hcast : ((p * z.val : ℕ) : ZMod (p ^ 3)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hpz]
  have hdvd3 : p ^ 3 ∣ p * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd2 : p ^ 2 ∣ z.val := by
    have hpow : p * p ^ 2 = p ^ 3 := by ring
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (dvd_trans (dvd_of_eq hpow) hdvd3)
  have hz2 : proj2 z = 0 := by
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
  rw [show proj2 z = proj2 x - proj2 y from map_sub proj2 x y] at hz2
  exact sub_eq_zero.mp hz2

/- #### 4.2 Mapping `S`-Integral Polynomials via `φ : S →+* R` -/

lemma map_evalS {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (ψ : R₁ →+* R₂)
    (inv2 s₀ : R₁) (h2 : (2 : R₁) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    ψ.comp (evalS inv2 s₀ h2 hs) =
      evalS (ψ inv2) (ψ s₀)
        (by rw [← map_ofNat ψ 2, ← map_mul, h2, map_one])
        (by rw [← map_pow, hs, map_neg, map_ofNat]) := by
  ext x
  obtain ⟨k, z, hz⟩ := x.2
  rw [RingHom.comp_apply, evalS_spec inv2 s₀ h2 hs x k z hz,
    evalS_spec (ψ inv2) (ψ s₀) _ _ x k z hz, map_mul, map_pow]
  congr 1
  simp only [evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_add, map_mul, map_intCast, map_one]

noncomputable def mapPolyS {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) : R[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C (φ ⟨f.coeff i, hf i⟩) * X ^ i

lemma coeff_mapPolyS {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) (n : ℕ) :
    (mapPolyS φ f hf).coeff n = φ ⟨f.coeff n, hf n⟩ := by
  unfold mapPolyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ Finset.range (f.natDegree + 1)
  · rw [if_pos hn]
  · rw [if_neg hn]
    rw [Finset.mem_range] at hn
    have h0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h0S : (⟨f.coeff n, hf n⟩ : S) = 0 := Subtype.ext h0
    rw [h0S, map_zero]

lemma S_natCast_mem (n : ℕ) : (n : K) ∈ S := by
  induction n with
  | zero => simp [S.zero_mem]
  | succ n ih => push_cast; exact S.add_mem ih S.one_mem

lemma mapPolyS_congr {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hfg : f = g) (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ f hf = mapPolyS φ g hg := by
  subst hfg
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]

lemma mapPolyS_natDegree_le {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_mapPolyS]
  have h0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn
  have h0S : (⟨f.coeff n, hf n⟩ : S) = 0 := Subtype.ext h0
  rw [h0S, map_zero]

lemma mapPolyS_eval_zero {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).eval 0 = φ ⟨f.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hf 0⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_mapPolyS]
  congr 1; apply Subtype.ext; exact Polynomial.coeff_zero_eq_eval_zero f

lemma mapPolyS_add {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f + g) (polyInS_add hf hg) = mapPolyS φ f hf + mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_add, coeff_mapPolyS, coeff_mapPolyS, coeff_mapPolyS, ← map_add]
  exact congr_arg φ (Subtype.ext (Polynomial.coeff_add f g n))

lemma mapPolyS_sub {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f - g) (polyInS_sub hf hg) = mapPolyS φ f hf - mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_sub, coeff_mapPolyS, coeff_mapPolyS, coeff_mapPolyS, ← map_sub]
  exact congr_arg φ (Subtype.ext (Polynomial.coeff_sub f g n))

lemma mapPolyS_mul {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f * g) (polyInS_mul hf hg) = mapPolyS φ f hf * mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]
  have hS : (⟨(f * g).coeff n, polyInS_mul hf hg n⟩ : S) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (⟨f.coeff x.1, hf x.1⟩ : S) * ⟨g.coeff x.2, hg x.2⟩ := by
    apply Subtype.ext
    change (f * g).coeff n = _
    rw [Polynomial.coeff_mul, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hS, map_sum, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, coeff_mapPolyS, coeff_mapPolyS]

lemma mapPolyS_pow {R : Type*} [CommRing R] (φ : S →+* R) {f : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (k : ℕ) :
    mapPolyS φ (f ^ k) (polyInS_pow hf k) = (mapPolyS φ f hf) ^ k := by
  induction k with
  | zero =>
    refine Polynomial.ext fun n => ?_
    rw [coeff_mapPolyS]
    conv_rhs => rw [pow_zero, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 : (⟨(f ^ 0).coeff 0, polyInS_pow hf 0 0⟩ : S) = 1 := Subtype.ext (by simp)
      rw [h1, map_one]
    · have h0 : (⟨(f ^ 0).coeff n, polyInS_pow hf 0 n⟩ : S) = 0 :=
        Subtype.ext (by simp [pow_zero, Polynomial.coeff_one, h])
      rw [h0, map_zero]
  | succ k ih =>
    conv_rhs => rw [pow_succ]
    rw [mapPolyS_congr φ (pow_succ f k) (polyInS_pow hf (k + 1))
      (polyInS_mul (polyInS_pow hf k) hf), mapPolyS_mul φ (polyInS_pow hf k) hf, ih]

lemma mapPolyS_C {R : Type*} [CommRing R] (φ : S →+* R) {c : K} (hc : c ∈ S) :
    mapPolyS φ (C c) (polyInS_C hc) = C (φ ⟨c, hc⟩) := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]
  conv_rhs => rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    congr 1; apply Subtype.ext; simp
  · have h0 : (⟨(C c).coeff n, polyInS_C hc n⟩ : S) = 0 :=
      Subtype.ext (by simp [Polynomial.coeff_C, h])
    rw [h0, map_zero]

lemma mapPolyS_one {R : Type*} [CommRing R] (φ : S →+* R)
    (h1 : ∀ i, (1 : K[X]).coeff i ∈ S) :
    mapPolyS φ 1 h1 = 1 := by
  rw [mapPolyS_congr φ (map_one C).symm h1 (polyInS_C S.one_mem), mapPolyS_C φ S.one_mem]
  exact (congr_arg C (map_one φ)).trans (map_one C)

lemma polyInS_sum {ι : Type*} (s : Finset ι) (g : ι → K[X]) (hg : ∀ k, ∀ i, (g k).coeff i ∈ S) :
    ∀ i, (∑ k ∈ s, g k).coeff i ∈ S := fun i => by
  rw [finsetSum_coeff]
  exact S.sum_mem fun k _ => hg k i

lemma mapPolyS_sum {R : Type*} [CommRing R] {ι : Type*} (φ : S →+* R)
    (s : Finset ι) (g : ι → K[X]) (hg : ∀ k, ∀ i, (g k).coeff i ∈ S) :
    mapPolyS φ (∑ k ∈ s, g k) (polyInS_sum s g hg) =
      ∑ k ∈ s, mapPolyS φ (g k) (hg k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Polynomial.ext fun n => ?_
    rw [coeff_mapPolyS]
    conv_rhs => rw [Finset.sum_empty, Polynomial.coeff_zero]
    have h0 : (⟨(∑ k ∈ (∅ : Finset ι), g k).coeff n, polyInS_sum ∅ g hg n⟩ : S) = 0 :=
      Subtype.ext (by simp)
    rw [h0, map_zero]
  | @insert a s ha ih =>
    conv_rhs => rw [Finset.sum_insert ha]
    rw [mapPolyS_congr φ (Finset.sum_insert ha) _ (polyInS_add (hg a) (polyInS_sum s g hg)),
      mapPolyS_add φ (hg a) (polyInS_sum s g hg), ih]

lemma polyInS_derivative {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∀ i, (Polynomial.derivative f).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hf (i + 1)) (by
    rw [show ((i : K) + 1) = ((i + 1 : ℕ) : K) by push_cast; ring]
    exact S_natCast_mem (i + 1))

lemma mapPolyS_derivative {R : Type*} [CommRing R] (φ : S →+* R) {f : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) :
    mapPolyS φ (Polynomial.derivative f) (polyInS_derivative hf) =
      Polynomial.derivative (mapPolyS φ f hf) := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_mapPolyS]
  conv_rhs => rw [Polynomial.coeff_derivative, coeff_mapPolyS]
  have hS : (⟨(Polynomial.derivative f).coeff i, polyInS_derivative hf i⟩ : S) =
      ⟨f.coeff (i + 1), hf (i + 1)⟩ * (((i + 1 : ℕ) : S)) := by
    apply Subtype.ext
    change (Polynomial.derivative f).coeff i = f.coeff (i + 1) * ((i + 1 : ℕ) : K)
    rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  rw [hS, map_mul, map_natCast, Nat.cast_add, Nat.cast_one]

lemma map_mapPolyS {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (ψ : R₁ →+* R₂) (φ : S →+* R₁) (f : K[X]) (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).map ψ = mapPolyS (ψ.comp φ) f hf := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_map, coeff_mapPolyS, coeff_mapPolyS, RingHom.comp_apply]

lemma legPoly_eval_u1K_mem_S (n : ℕ) : (legPoly K n).eval u1K ∈ S := by
  unfold legPoly
  rw [Polynomial.eval_finsetSum]
  refine S.sum_mem fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine S.mul_mem ?_ (S.pow_mem u1K_mem_S k)
  exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) k) (S_natCast_mem _))
    (S_natCast_mem _)

lemma map_legPoly_eval_u1K {R : Type*} [CommRing R] (φ : S →+* R) (n : ℕ) :
    φ ⟨(legPoly K n).eval u1K, legPoly_eval_u1K_mem_S n⟩ =
      (legPoly R n).eval (φ ⟨u1K, u1K_mem_S⟩) := by
  have hS : (⟨(legPoly K n).eval u1K, legPoly_eval_u1K_mem_S n⟩ : S) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : S) ^ k * (n.choose k : S) * ((n + k).choose k : S)) * (⟨u1K, u1K_mem_S⟩ : S) ^ k := by
    apply Subtype.ext
    change (legPoly K n).eval u1K = _
    unfold legPoly
    rw [Polynomial.eval_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Subring.coe_mul, Subring.coe_pow, Subring.coe_neg, Subring.coe_one, Subring.coe_natCast]
  rw [hS, map_sum]
  unfold legPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

/- #### 4.3 Step 2: Mod-`p` Polynomial GCD Lemma -/

lemma coeff_eq_zero_of_derivative_eq_zero_zmod {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0) {k : ℕ} (hk : ¬ p ∣ k) :
    f.coeff k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => exact (hk (dvd_zero p)).elim
  | succ j =>
    have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff j) hf
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hne : ((j : ZMod p) + 1) ≠ 0 := by
      rw [show (j : ZMod p) + 1 = ((j + 1 : ℕ) : ZMod p) by push_cast; ring]
      intro h0
      exact hk ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
    exact (mul_eq_zero.mp hc).resolve_right hne

lemma eq_C_of_derivative_eq_zero_lt_p {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0) (hdeg : f.natDegree < p) :
    f = C (f.coeff 0) := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_C]
  split_ifs with hk
  · subst hk; rfl
  · by_cases hlt : f.natDegree < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · exact coeff_eq_zero_of_derivative_eq_zero_zmod hp hf (fun hdvd => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
        omega)

lemma eq_C_mul_X_pow_of_derivative_eq_zero_le_p {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0)
    (hdeg : f.natDegree ≤ p) (h0 : f.coeff 0 = 0) :
    f = C (f.coeff p) * X ^ p := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · subst hk; simp
  · rw [mul_zero]
    by_cases hk0 : k = 0
    · subst hk0; exact h0
    · by_cases hlt : p < k
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt)
      · exact coeff_eq_zero_of_derivative_eq_zero_zmod hp hf (fun hdvd => by
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
          omega)

lemma step2_mod_p {p : ℕ} (hp : p.Prime)
    {inv2_p s0_p : ZMod p} (h2_p : 2 * inv2_p = 1) (hs_p : s0_p ^ 2 = -7)
    {γ : K} (hγ : γ ∈ S) (e : ReducedEndo γ)
    (hγ_zero : evalS inv2_p s0_p h2_p hs_p ⟨γ, hγ⟩ = 0) :
    let φ := evalS inv2_p s0_p h2_p hs_p
    p ≤ e.N.natDegree ∧
      (e.N.natDegree = p →
        mapPolyS φ e.D e.hD_inS = 1 ∧
        mapPolyS φ e.N e.hN_inS = C (φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩) * X ^ p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set φ := evalS inv2_p s0_p h2_p hs_p
  set d := e.N.natDegree
  set Nbar := mapPolyS φ e.N e.hN_inS
  set Dbar := mapPolyS φ e.D e.hD_inS
  set Pbar := mapPolyS φ P_K P_K_inS
  set ε := φ ⟨e.N.leadingCoeff, e.hN_inS d⟩
  have hε_sq : ε ^ 2 = 1 := by
    have hS : (⟨e.N.leadingCoeff, e.hN_inS d⟩ : S) ^ 2 = 1 := Subtype.ext e.hlc_sq
    rw [← map_pow, hS, map_one]
  have hε_ne : ε ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hε_sq; exact zero_ne_one hε_sq
  have hNbar_coeff_d : Nbar.coeff d = ε := coeff_mapPolyS φ e.N e.hN_inS d
  have hNbar_deg : Nbar.natDegree = d := by
    apply le_antisymm (mapPolyS_natDegree_le φ e.N e.hN_inS)
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hNbar_coeff_d]; exact hε_ne)
  have hDbar_deg : Dbar.natDegree < d :=
    lt_of_le_of_lt (mapPolyS_natDegree_le φ e.D e.hD_inS) e.hdeg_lt
  have hNbar0 : Nbar.eval 0 = 0 := by
    rw [mapPolyS_eval_zero]
    have h0S : (⟨e.N.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact e.hN_inS 0⟩ : S) = 0 :=
      Subtype.ext e.hN0
    rw [h0S, map_zero]
  have hDbar0 : Dbar.eval 0 = 1 := by
    rw [mapPolyS_eval_zero]
    have h1S : (⟨e.D.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact e.hD_inS 0⟩ : S) = 1 :=
      Subtype.ext e.hD0
    rw [h1S, map_one]
  have hPbar0 : Pbar.eval 0 = 1 := by
    rw [mapPolyS_eval_zero]
    have h1S : (⟨P_K.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact P_K_inS 0⟩ : S) = 1 :=
      Subtype.ext P_K_eval_zero
    rw [h1S, map_one]
  have hNbar_ne : Nbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hNbar_coeff_d; exact hε_ne hNbar_coeff_d.symm
  have hDbar_ne : Dbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.eval_zero] at hDbar0; exact zero_ne_one hDbar0
  have hPbar_ne : Pbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.eval_zero] at hPbar0; exact zero_ne_one hPbar0
  -- Map `e.hdiff` to `(ZMod p)[X]` to get `derivative Nbar * Dbar = Nbar * derivative Dbar`
  have hwronsk : Polynomial.derivative Nbar * Dbar = Nbar * Polynomial.derivative Dbar := by
    let hL_inS : ∀ i, ((Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D) ^ 2 * P_K).coeff i ∈ S :=
      polyInS_mul (polyInS_pow (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
        (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2) P_K_inS
    have h2S : (2 : K) ∈ S := S_natCast_mem 2
    let hR_inS_tail : ∀ i, (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4).coeff i ∈ S :=
      polyInS_add (polyInS_sub (polyInS_pow e.hD_inS 4)
        (polyInS_mul (polyInS_mul (polyInS_C (S.mul_mem h2S x1K_mem_S)) (polyInS_pow e.hN_inS 2))
          (polyInS_pow e.hD_inS 2)))
        (polyInS_pow e.hN_inS 4)
    let hR_inS : ∀ i, (C (γ ^ 2) * (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4)).coeff i ∈ S :=
      polyInS_mul (polyInS_C (S.pow_mem hγ 2)) hR_inS_tail
    have hL_map : mapPolyS φ ((Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D) ^ 2 * P_K) hL_inS =
        (Polynomial.derivative Nbar * Dbar - Nbar * Polynomial.derivative Dbar) ^ 2 * Pbar := by
      rw [mapPolyS_mul φ (polyInS_pow (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2) P_K_inS,
          mapPolyS_pow φ (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2,
          mapPolyS_sub φ (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS)),
          mapPolyS_mul φ (polyInS_derivative e.hN_inS) e.hD_inS,
          mapPolyS_mul φ e.hN_inS (polyInS_derivative e.hD_inS),
          mapPolyS_derivative φ e.hN_inS, mapPolyS_derivative φ e.hD_inS]
    have hR_map : mapPolyS φ (C (γ ^ 2) * (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4)) hR_inS = 0 := by
      rw [mapPolyS_mul φ (polyInS_C (S.pow_mem hγ 2)) hR_inS_tail,
          mapPolyS_C φ (S.pow_mem hγ 2)]
      have hγ2_zero : φ ⟨γ ^ 2, S.pow_mem hγ 2⟩ = 0 := by
        have hsqS : (⟨γ ^ 2, S.pow_mem hγ 2⟩ : S) = ⟨γ, hγ⟩ ^ 2 := Subtype.ext rfl
        rw [hsqS, map_pow, hγ_zero, zero_pow two_ne_zero]
      rw [hγ2_zero, map_zero, zero_mul]
    have hmap := mapPolyS_congr φ e.hdiff hL_inS hR_inS
    rw [hL_map, hR_map] at hmap
    have hsq0 : (Polynomial.derivative Nbar * Dbar - Nbar * Polynomial.derivative Dbar) ^ 2 = 0 :=
      (mul_eq_zero.mp hmap).resolve_right hPbar_ne
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
  -- Factor out `g = gcd Nbar Dbar`
  set g := EuclideanDomain.gcd Nbar Dbar
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left Nbar Dbar
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right Nbar Dbar
  change Nbar = g * u at hu
  change Dbar = g * v at hv
  have hg_ne : g ≠ 0 := fun h0 => hDbar_ne (by rw [hv, h0, zero_mul])
  have hu_ne : u ≠ 0 := fun h0 => hNbar_ne (by rw [hu, h0, mul_zero])
  have hv_ne : v ≠ 0 := fun h0 => hDbar_ne (by rw [hv, h0, mul_zero])
  have hcop : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA Nbar Dbar, EuclideanDomain.gcdB Nbar Dbar, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA Nbar Dbar * u + EuclideanDomain.gcdB Nbar Dbar * v) = g * 1 := by
      calc g * (EuclideanDomain.gcdA Nbar Dbar * u + EuclideanDomain.gcdB Nbar Dbar * v)
          = (g * u) * EuclideanDomain.gcdA Nbar Dbar + (g * v) * EuclideanDomain.gcdB Nbar Dbar := by ring
        _ = Nbar * EuclideanDomain.gcdA Nbar Dbar + Dbar * EuclideanDomain.gcdB Nbar Dbar := by
              rw [← hu, ← hv]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab Nbar Dbar).symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  have huv_wronsk : Polynomial.derivative u * v = u * Polynomial.derivative v := by
    rw [hu, hv, Polynomial.derivative_mul, Polynomial.derivative_mul] at hwronsk
    have hmul : g ^ 2 * (Polynomial.derivative u * v - u * Polynomial.derivative v) = 0 := by
      linear_combination hwronsk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne))
  have hv_dvd : v ∣ Polynomial.derivative v :=
    hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative u, by linear_combination -huv_wronsk⟩
  have hdv_zero : Polynomial.derivative v = 0 := by
    by_contra hne
    have hv_deg_ne : v.natDegree ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      rw [← hc, Polynomial.derivative_C] at hne
      exact hne rfl
    have hlt := Polynomial.natDegree_derivative_lt hv_deg_ne
    have hle := Polynomial.natDegree_le_of_dvd hv_dvd hne
    omega
  have hdu_zero : Polynomial.derivative u = 0 := by
    rw [hdv_zero, mul_zero] at huv_wronsk
    exact (mul_eq_zero.mp huv_wronsk).resolve_right hv_ne
  have hg0_ne : g.eval 0 ≠ 0 := by
    intro h0; rw [hv, Polynomial.eval_mul, h0, zero_mul] at hDbar0; exact zero_ne_one hDbar0
  have hu0 : u.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [hu, Polynomial.eval_mul] at hNbar0
    exact (mul_eq_zero.mp hNbar0).resolve_left hg0_ne
  have hu_deg_le : u.natDegree ≤ d := by
    rw [hu, Polynomial.natDegree_mul hg_ne hu_ne] at hNbar_deg; omega
  have hv_deg_lt : v.natDegree < d := by
    rw [hv, Polynomial.natDegree_mul hg_ne hv_ne] at hDbar_deg; omega
  constructor
  · by_contra hlt
    have hdu_lt : u.natDegree < p := by omega
    have huC := eq_C_of_derivative_eq_zero_lt_p hp hdu_zero hdu_lt
    rw [hu0, map_zero] at huC
    exact hu_ne huC
  · intro hd_eq
    have hvC := eq_C_of_derivative_eq_zero_lt_p hp hdv_zero (by omega)
    have huXp := eq_C_mul_X_pow_of_derivative_eq_zero_le_p hp hdu_zero (by omega) hu0
    have hucp_ne : u.coeff p ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at huXp; exact hu_ne huXp
    have hu_deg : u.natDegree = p := by
      rw [huXp, Polynomial.natDegree_C_mul_X_pow p _ hucp_ne]
    have hg_deg0 : g.natDegree = 0 := by
      rw [hu, Polynomial.natDegree_mul hg_ne hu_ne, hu_deg] at hNbar_deg
      change d = p at hd_eq
      omega
    obtain ⟨cg, hcg⟩ := Polynomial.natDegree_eq_zero.mp hg_deg0
    have hDbar_eq : Dbar = 1 := by
      rw [hv, ← hcg, hvC, ← map_mul]
      have h1 : cg * v.coeff 0 = 1 := by
        rw [hv, ← hcg, hvC, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at hDbar0
        exact hDbar0
      rw [h1, map_one]
    have hNbar_eq : Nbar = C ε * X ^ p := by
      have hN_eq : Nbar = C (cg * u.coeff p) * X ^ p := by
        calc Nbar = g * u := hu
          _ = C cg * (C (u.coeff p) * X ^ p) := by
              rw [← hcg]; exact congr_arg (C cg * ·) huXp
          _ = C (cg * u.coeff p) * X ^ p := by rw [← mul_assoc, ← map_mul]
      have hcp : cg * u.coeff p = ε := by
        have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff p) hN_eq
        have hNcp : Nbar.coeff p = ε := (congr_arg Nbar.coeff hd_eq).symm.trans hNbar_coeff_d
        rw [hNcp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at hc
        exact hc.symm
      rw [hN_eq, hcp]
    exact ⟨hDbar_eq, hNbar_eq⟩

/- #### 4.4 Step 3: Mod-`p³` Formal-Log Congruence -/

lemma poly_coeff_pow_zero {R : Type*} [CommSemiring R] (f : R[X]) (n : ℕ) :
    (f ^ n).coeff 0 = f.coeff 0 ^ n := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

lemma X_pow_dvd_cancel_unit {H G : K[X]} (hH0 : H.eval 0 ≠ 0) :
    ∀ k : ℕ, X ^ k ∣ H * G → X ^ k ∣ G := by
  intro k
  induction k generalizing G with
  | zero => intro _; exact one_dvd G
  | succ k ih =>
    intro hdvd
    have hX_dvd : X ∣ H * G := dvd_trans ⟨X ^ k, by ring⟩ hdvd
    have h0 : (H * G).eval 0 = 0 := by
      obtain ⟨q, hq⟩ := hX_dvd; rw [hq]; simp
    rw [Polynomial.eval_mul] at h0
    have hG0 : G.eval 0 = 0 := (mul_eq_zero.mp h0).resolve_left hH0
    have hXG : X ∣ G := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hG0])
    obtain ⟨G', rfl⟩ := hXG
    have hdvd' : X ^ k ∣ H * G' := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc X * (H * G') = H * (X * G') := by ring
        _ = X ^ (k + 1) * q := hq
        _ = X * (X ^ k * q) := by ring
    obtain ⟨r, hr⟩ := ih hdvd'
    refine ⟨r, ?_⟩
    rw [hr]; ring

set_option maxHeartbeats 800000 in
lemma step3_mod_p3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {inv2 s₀ : ZMod (p ^ 3)} (h2 : (2 : ZMod (p ^ 3)) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    {γ : K} (hγ : γ ∈ S) (hγ_ne : γ ≠ 0) (e : ReducedEndo γ)
    (hdeg_p : e.N.natDegree = p)
    (hγ_mod_p : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
      (evalS inv2 s₀ h2 hs ⟨γ, hγ⟩) = 0) :
    let φ := evalS inv2 s₀ h2 hs
    let m := (p - 1) / 2
    φ ⟨γ, hγ⟩ * (legPoly (ZMod (p ^ 3)) m).eval (φ ⟨u1K, u1K_mem_S⟩) =
      φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩ * (p : ZMod (p ^ 3)) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (hp2 rfl).elim
    · exact hodd
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := by omega
  have hm_eq2 : 2 * m + 2 = p + 1 := by omega
  set φ := evalS inv2 s₀ h2 hs
  let proj := ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  have h2_p : (2 : ZMod p) * proj inv2 = 1 := by
    rw [← map_ofNat proj 2, ← map_mul, h2, map_one]
  have hs_p : proj s₀ ^ 2 = -7 := by
    rw [← map_pow, hs, map_neg, map_ofNat]
  have hproj_φ : proj.comp φ = evalS (proj inv2) (proj s₀) h2_p hs_p :=
    map_evalS proj inv2 s₀ h2 hs
  have hγ_p0 : evalS (proj inv2) (proj s₀) h2_p hs_p ⟨γ, hγ⟩ = 0 := by
    rw [← hproj_φ, RingHom.comp_apply]; exact hγ_mod_p
  -- Part A: Pure polynomial identity in `K[X]` (with all coefficients in `S`)!
  set G_S : K[X] := ∑ j ∈ Finset.range (p + 1), (1 - e.D) ^ j
  set f_S : K[X] := e.N * G_S
  set L_K : K[X] := ∑ n ∈ Finset.range (m + 1), C ((legPoly K n).eval u1K) * X ^ (2 * n)
  set L_comp : K[X] := ∑ n ∈ Finset.range (m + 1), C ((legPoly K n).eval u1K) * f_S ^ (2 * n)
  let h1S : ∀ i, (1 : K[X]).coeff i ∈ S := polyInS_C S.one_mem
  let hG_inS : ∀ i, G_S.coeff i ∈ S :=
    polyInS_sum (Finset.range (p + 1)) (fun j => (1 - e.D) ^ j)
      (fun j => polyInS_pow (polyInS_sub h1S e.hD_inS) j)
  let hf_inS : ∀ i, f_S.coeff i ∈ S := polyInS_mul e.hN_inS hG_inS
  let hLcomp_inS : ∀ i, L_comp.coeff i ∈ S :=
    polyInS_sum (Finset.range (m + 1)) (fun n => C ((legPoly K n).eval u1K) * f_S ^ (2 * n))
      (fun n => polyInS_mul (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)))
  have hX_1mD : X ∣ (1 - e.D) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      Polynomial.eval_one, e.hD0, sub_self]
  have hX_N : X ∣ e.N := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, e.hN0]
  have hX_f : X ∣ f_S := dvd_mul_of_dvd_left hX_N G_S
  have hDf_sub_N : X ^ (p + 1) ∣ e.D * f_S - e.N := by
    have hgeom : e.D * G_S = 1 - (1 - e.D) ^ (p + 1) := by
      have h1 : G_S * (1 - (1 - e.D)) = 1 - (1 - e.D) ^ (p + 1) := geom_sum_mul_neg (1 - e.D) (p + 1)
      have h2' : 1 - (1 - e.D) = e.D := by ring
      rw [h2', mul_comm] at h1
      exact h1
    have heq : e.D * f_S - e.N = -(e.N * (1 - e.D) ^ (p + 1)) := by
      calc e.D * f_S - e.N = e.N * (e.D * G_S) - e.N := by simp only [f_S]; ring
        _ = e.N * (1 - (1 - e.D) ^ (p + 1)) - e.N := by rw [hgeom]
        _ = -(e.N * (1 - e.D) ^ (p + 1)) := by ring
    rw [heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX_1mD (p + 1)) e.N)
  have hDf_sub_N_p : X ^ p ∣ e.D * f_S - e.N :=
    dvd_trans (pow_dvd_pow X (Nat.le_succ p)) hDf_sub_N
  have hf0 : f_S.eval 0 = 0 := by simp [f_S, e.hN0]
  have hf1 : f_S.coeff 1 = γ := by
    have hd2 : X ^ 2 ∣ e.D * f_S - e.N := dvd_trans (pow_dvd_pow X (by omega)) hDf_sub_N
    obtain ⟨q, hq⟩ := hd2
    have hc1 := congr_arg (fun r : K[X] => r.coeff 1) hq
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc1
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte] at hc1
    have hEq : (e.D * f_S).coeff 1 = e.N.coeff 1 := sub_eq_zero.mp hc1
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hEq
    simpa [Polynomial.coeff_zero_eq_eval_zero, e.hD0, hf0, e.hN1] using hEq
  -- Derivative congruence mod `X^p`
  set W : K[X] := Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D
  have hW_congr : X ^ p ∣ e.D ^ 2 * Polynomial.derivative f_S - W := by
    obtain ⟨Q, hQ⟩ := hDf_sub_N
    have hderiv_eq : Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
        Polynomial.derivative e.N =
        C ((p + 1 : ℕ) : K) * X ^ p * Q + X ^ (p + 1) * Polynomial.derivative Q := by
      have hd := congr_arg Polynomial.derivative hQ
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        Nat.add_sub_cancel] at hd
      exact hd
    have hdvd1 : X ^ p ∣ Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
        Polynomial.derivative e.N := by
      rw [hderiv_eq]
      exact dvd_add ⟨C ((p + 1 : ℕ) : K) * Q, by ring⟩
        ⟨X * Polynomial.derivative Q, by ring⟩
    have hid : e.D ^ 2 * Polynomial.derivative f_S - W =
        e.D * (Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
          Polynomial.derivative e.N) -
        Polynomial.derivative e.D * (e.D * f_S - e.N) := by simp only [W]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hDf_sub_N_p _)
  -- Curve congruences mod `X^p`
  have hPL2 : X ^ p ∣ P_K * L_K ^ 2 - 1 := by
    have h := legPoly_sq_mod_pow u1K m
    rw [← x1K_eq, hm_eq2] at h
    exact dvd_trans (pow_dvd_pow X (Nat.le_succ p)) h
  set Q_f : K[X] := 1 - C (2 * x1K) * f_S ^ 2 + f_S ^ 4
  have hQLcomp2 : X ^ p ∣ Q_f * L_comp ^ 2 - 1 := by
    obtain ⟨q, hq⟩ := hPL2
    have hcomp := congr_arg (Polynomial.aeval f_S) hq
    have haP : Polynomial.aeval f_S P_K = Q_f := by
      simp [P_K, Q_f]
    have haL : Polynomial.aeval f_S L_K = L_comp := by
      simp [L_K, L_comp, map_sum]
    simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, haP, haL] at hcomp
    rw [hcomp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_f p) _
  set R_ND : K[X] := e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4
  have hD4Q_R : X ^ p ∣ e.D ^ 4 * Q_f - R_ND := by
    have hid : e.D ^ 4 * Q_f - R_ND =
        (e.D * f_S - e.N) * (-C (2 * x1K) * e.D ^ 2 * (e.D * f_S + e.N) +
          (e.D * f_S + e.N) * ((e.D * f_S) ^ 2 + e.N ^ 2)) := by
      simp only [Q_f, R_ND]; ring
    rw [hid]
    exact dvd_mul_of_dvd_left hDf_sub_N_p _
  -- Combine all 4 congruences with `e.hdiff`!
  have hsq_congr : X ^ p ∣ e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) := by
    have hW2 : X ^ p ∣ (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2 := by
      have hid : (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2 =
          (e.D ^ 2 * Polynomial.derivative f_S - W) * (e.D ^ 2 * Polynomial.derivative f_S + W) := by ring
      rw [hid]; exact dvd_mul_of_dvd_left hW_congr _
    have hid : e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) =
        ((e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2) * L_comp ^ 2 * (P_K * L_K ^ 2) -
        (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 * L_comp ^ 2 * (P_K * L_K ^ 2 - 1) -
        C (γ ^ 2) * (e.D ^ 4 * Q_f - R_ND) * L_comp ^ 2 * L_K ^ 2 +
        C (γ ^ 2) * e.D ^ 4 * (Q_f * L_comp ^ 2 - 1) * L_K ^ 2 := by
      have hdiff' : W ^ 2 * P_K = C (γ ^ 2) * R_ND := e.hdiff
      simp only [map_pow] at hdiff' ⊢
      linear_combination L_comp ^ 2 * L_K ^ 2 * hdiff'
    rw [hid]
    exact dvd_add
      (dvd_sub
        (dvd_sub
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hW2 _) _)
          (dvd_mul_of_dvd_right hPL2 _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD4Q_R _) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQLcomp2 _) _)
  -- Cancel the unit `e.D ^ 4 * (derivative f_S * L_comp + C γ * L_K)` mod `X ^ p`
  have hLK0 : L_K.eval 0 = 1 := by
    simp only [L_K, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp [legPoly_zero]
    · intro n _ hn; simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : 2 * n ≠ 0)]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have hLcomp0 : L_comp.eval 0 = 1 := by
    simp only [L_comp, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp [legPoly_zero]
    · intro n _ hn
      simp [Polynomial.eval_mul, Polynomial.eval_pow, hf0, zero_pow (by omega : 2 * n ≠ 0)]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have hH0 : (e.D ^ 4 * (Polynomial.derivative f_S * L_comp + C γ * L_K)).eval 0 ≠ 0 := by
    have hdf0 : (Polynomial.derivative f_S).eval 0 = γ := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp [hf1]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      e.hD0, hdf0, hLcomp0, hLK0, one_pow, mul_one, one_mul]
    intro h0
    have h2γ : (2 : K) * γ = 0 := by linear_combination h0
    have h2ne : (2 : K) ≠ 0 := by
      intro h; have := congr_arg Quad7.re h; simp at this
    exact hγ_ne ((mul_eq_zero.mp h2γ).resolve_left h2ne)
  have hlin_congr : X ^ p ∣ Polynomial.derivative f_S * L_comp - C γ * L_K := by
    refine X_pow_dvd_cancel_unit hH0 p ?_
    have hfac : e.D ^ 4 * (Polynomial.derivative f_S * L_comp + C γ * L_K) *
        (Polynomial.derivative f_S * L_comp - C γ * L_K) =
        e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) := by ring
    rw [hfac]; exact hsq_congr
  -- Extract `.coeff (p - 1)` in `K` (hence in `S`)!
  have hcoeff_K : (Polynomial.derivative f_S * L_comp).coeff (p - 1) = γ * (legPoly K m).eval u1K := by
    obtain ⟨q, hq⟩ := hlin_congr
    have hc := congr_arg (fun r : K[X] => r.coeff (p - 1)) hq
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show ¬ (p ≤ p - 1) by omega, ↓reduceIte] at hc
    have heq := sub_eq_zero.mp hc
    rw [heq, Polynomial.coeff_C_mul]
    congr 1
    simp only [L_K, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m]
    · simp [show 2 * m = p - 1 by omega]
    · intro n _ hn; rw [if_neg (show p - 1 ≠ 2 * n by omega)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
  -- Part B: Map the exact `S`-equality via `φ : S →+* ZMod (p ^ 3)`!
  set N_R := mapPolyS φ e.N e.hN_inS
  set D_R := mapPolyS φ e.D e.hD_inS
  set f_R := mapPolyS φ f_S hf_inS
  set Lcomp_R := mapPolyS φ L_comp hLcomp_inS
  set ε_R := φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩
  set γ_R := φ ⟨γ, hγ⟩
  set u_R := φ ⟨u1K, u1K_mem_S⟩
  have hmap_eq : (Polynomial.derivative f_R * Lcomp_R).coeff (p - 1) =
      γ_R * (legPoly (ZMod (p ^ 3)) m).eval u_R := by
    have hS : (⟨(Polynomial.derivative f_S * L_comp).coeff (p - 1),
        polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS (p - 1)⟩ : S) =
        ⟨γ, hγ⟩ * ⟨(legPoly K m).eval u1K, legPoly_eval_u1K_mem_S m⟩ :=
      Subtype.ext hcoeff_K
    have h1 := congr_arg φ hS
    have hL : φ ⟨(Polynomial.derivative f_S * L_comp).coeff (p - 1),
        polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS (p - 1)⟩ =
        (Polynomial.derivative f_R * Lcomp_R).coeff (p - 1) := by
      rw [← coeff_mapPolyS φ _ (polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS) (p - 1),
        mapPolyS_mul φ (polyInS_derivative hf_inS) hLcomp_inS, mapPolyS_derivative φ hf_inS]
    have hR : φ (⟨γ, hγ⟩ * ⟨(legPoly K m).eval u1K, legPoly_eval_u1K_mem_S m⟩) =
        γ_R * (legPoly (ZMod (p ^ 3)) m).eval u_R := by
      rw [map_mul, map_legPoly_eval_u1K]
    exact hL.symm.trans (h1.trans hR)
  have hLcomp_R_eq : Lcomp_R =
      ∑ n ∈ Finset.range (m + 1), C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * f_R ^ (2 * n) := by
    change mapPolyS φ L_comp hLcomp_inS = _
    dsimp only [L_comp, hLcomp_inS]
    rw [mapPolyS_sum φ (Finset.range (m + 1)) _
      (fun n => polyInS_mul (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mapPolyS_mul φ (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)),
      mapPolyS_C φ (legPoly_eval_u1K_mem_S n), mapPolyS_pow φ hf_inS (2 * n), map_legPoly_eval_u1K]
  -- Structure of `N_R` and `D_R` from Step 2 (`Nbar = C ε_p * X ^ p`, `Dbar = 1`)
  have hstep2 := (step2_mod_p hp h2_p hs_p hγ e hγ_p0).2 hdeg_p
  have hNbar_proj : N_R.map proj = C (proj ε_R) * X ^ p := by
    rw [map_mapPolyS, hproj_φ, hstep2.2]
    congr 1; congr 1
    rw [← RingHom.comp_apply, hproj_φ]
  have hDbar_proj : D_R.map proj = 1 := by
    rw [map_mapPolyS, hproj_φ]; exact hstep2.1
  have hNR_deg : N_R.natDegree ≤ p :=
    le_trans (mapPolyS_natDegree_le φ e.N e.hN_inS) (le_of_eq hdeg_p)
  have hNR_cp : N_R.coeff p = ε_R := by
    rw [coeff_mapPolyS]
    congr 1; apply Subtype.ext
    change e.N.coeff p = e.N.coeff e.N.natDegree
    rw [hdeg_p]
  have hNR_c0 : N_R.coeff 0 = 0 := by
    rw [coeff_mapPolyS]
    have h0S : (⟨e.N.coeff 0, e.hN_inS 0⟩ : S) = 0 :=
      Subtype.ext ((Polynomial.coeff_zero_eq_eval_zero e.N).trans e.hN0)
    rw [h0S, map_zero]
  have hDR_c0 : D_R.coeff 0 = 1 := by
    rw [coeff_mapPolyS]
    have h1S : (⟨e.D.coeff 0, e.hD_inS 0⟩ : S) = 1 :=
      Subtype.ext ((Polynomial.coeff_zero_eq_eval_zero e.D).trans e.hD0)
    rw [h1S, map_one]
  -- Extract `A` and `B` in `(ZMod (p^3))[X]` with `N_R = C ε_R * X^p + C p * A`, `D_R = 1 + C p * B`
  have hA_ex : ∃ A : (ZMod (p ^ 3))[X],
      N_R = C ε_R * X ^ p + C (p : ZMod (p ^ 3)) * A ∧ A.coeff 0 = 0 ∧ A.coeff p = 0 := by
    have hdvd : ∀ i : ℕ, (p : ZMod (p ^ 3)) ∣ (N_R - C ε_R * X ^ p).coeff i := fun i => by
      apply zmod_dvd_p_of_proj_eq_zero hp
      have h1 := congr_arg (fun r : (ZMod p)[X] => r.coeff i) hNbar_proj
      rw [Polynomial.coeff_map] at h1
      change proj ((N_R - C ε_R * X ^ p).coeff i) = 0
      rw [Polynomial.coeff_sub, map_sub, h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    choose q hq using hdvd
    let A : (ZMod (p ^ 3))[X] := ∑ i ∈ Finset.Ico 1 p, C (q i) * X ^ i
    have hA_coeff : ∀ i, A.coeff i = if i ∈ Finset.Ico 1 p then q i else 0 := fun i => by
      simp only [A, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    refine ⟨A, ?_, by rw [hA_coeff]; simp, by rw [hA_coeff]; simp⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      hA_coeff]
    by_cases hi0 : i = 0
    · subst hi0; simp [hNR_c0, show 0 ≠ p by omega]
    · by_cases hip : i = p
      · subst hip; simp [hNR_cp]
      · by_cases hilt : i < p
        · have hmem : i ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hilt⟩
          rw [if_neg hip, mul_zero, zero_add, if_pos hmem, ← hq i, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hip, mul_zero, sub_zero]
        · have hgt : p < i := by omega
          have hnotmem : i ∉ Finset.Ico 1 p := by rw [Finset.mem_Ico]; omega
          rw [if_neg hip, mul_zero, zero_add, if_neg hnotmem, mul_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hNR_deg hgt)
  have hB_ex : ∃ B : (ZMod (p ^ 3))[X],
      D_R = 1 + C (p : ZMod (p ^ 3)) * B ∧ B.coeff 0 = 0 := by
    have hdvd : ∀ i : ℕ, (p : ZMod (p ^ 3)) ∣ (D_R - 1).coeff i := fun i => by
      apply zmod_dvd_p_of_proj_eq_zero hp
      have h1 := congr_arg (fun r : (ZMod p)[X] => r.coeff i) hDbar_proj
      rw [Polynomial.coeff_map] at h1
      change proj ((D_R - 1).coeff i) = 0
      rw [Polynomial.coeff_sub, map_sub, h1, Polynomial.coeff_one, Polynomial.coeff_one]
      split_ifs <;> simp
    choose r hr using hdvd
    let B : (ZMod (p ^ 3))[X] := ∑ i ∈ Finset.Ico 1 (D_R.natDegree + 1), C (r i) * X ^ i
    have hB_coeff : ∀ i, B.coeff i = if i ∈ Finset.Ico 1 (D_R.natDegree + 1) then r i else 0 := fun i => by
      simp only [B, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    refine ⟨B, ?_, by rw [hB_coeff]; simp⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, hB_coeff]
    by_cases hi0 : i = 0
    · subst hi0; simp [hDR_c0]
    · by_cases hle : i ≤ D_R.natDegree
      · have hmem : i ∈ Finset.Ico 1 (D_R.natDegree + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [if_neg hi0, zero_add, if_pos hmem, ← hr i, Polynomial.coeff_sub,
          Polynomial.coeff_one, if_neg hi0, sub_zero]
      · have hnotmem : i ∉ Finset.Ico 1 (D_R.natDegree + 1) := by rw [Finset.mem_Ico]; omega
        rw [if_neg hi0, zero_add, if_neg hnotmem, mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨A, hNR_eq, hA0, hAp⟩ := hA_ex
  obtain ⟨B, hDR_eq, hB0⟩ := hB_ex
  have hp3_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 3)
  have hp_pow_zero : ∀ k : ℕ, 3 ≤ k → (p : ZMod (p ^ 3)) ^ k = 0 := fun k hk => by
    rw [show k = 3 + (k - 3) by omega, pow_add, hp3_zero, zero_mul]
  -- Simplify `f_R` using `(1 - D_R) ^ j = 0` for `j ≥ 3`
  have hfR_eq : f_R = N_R * (1 - C (p : ZMod (p ^ 3)) * B + C ((p : ZMod (p ^ 3)) ^ 2) * B ^ 2) := by
    have hmapf : f_R = N_R * ∑ j ∈ Finset.range (p + 1), (1 - D_R) ^ j := by
      change mapPolyS φ f_S hf_inS = _
      dsimp only [f_S, G_S, hf_inS, hG_inS]
      rw [mapPolyS_mul φ e.hN_inS hG_inS,
        mapPolyS_sum φ (Finset.range (p + 1)) _ (fun j => polyInS_pow (polyInS_sub h1S e.hD_inS) j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mapPolyS_pow φ (polyInS_sub h1S e.hD_inS) j, mapPolyS_sub φ h1S e.hD_inS,
        mapPolyS_one φ h1S]
    rw [hmapf]
    congr 1
    have h1mD : 1 - D_R = -(C (p : ZMod (p ^ 3)) * B) := by rw [hDR_eq]; ring
    have hpow3 : ∀ j : ℕ, 3 ≤ j → (1 - D_R) ^ j = 0 := fun j hj => by
      rw [h1mD, neg_pow, mul_pow, ← map_pow, hp_pow_zero j hj, map_zero, zero_mul, mul_zero]
    have hsum_eq : ∑ j ∈ Finset.range (p + 1), (1 - D_R) ^ j =
        ∑ j ∈ Finset.range 3, (1 - D_R) ^ j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj3
      rw [Finset.mem_range] at hj3
      exact hpow3 j (by omega)
    rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1mD]
    simp only [pow_zero, pow_one, neg_sq, mul_pow, ← map_pow]
    ring
  -- Express `f_R = C ε_R * X ^ p + C p * G` with `G.coeff 0 = 0`
  let G : (ZMod (p ^ 3))[X] :=
    A - C ε_R * X ^ p * B - C (p : ZMod (p ^ 3)) * A * B +
      C (p : ZMod (p ^ 3)) * C ε_R * X ^ p * B ^ 2 +
      C ((p : ZMod (p ^ 3)) ^ 2) * A * B ^ 2
  have hfR_G : f_R = C ε_R * X ^ p + C (p : ZMod (p ^ 3)) * G := by
    rw [hfR_eq, hNR_eq]
    simp only [G, map_pow]
    ring
  have hG0 : G.coeff 0 = 0 := by
    simp only [G, Polynomial.coeff_add, Polynomial.coeff_sub, hA0, Polynomial.mul_coeff_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ p by omega, ↓reduceIte,
      mul_zero, zero_mul, sub_zero, add_zero]
  have hfR0 : f_R.coeff 0 = 0 := by
    rw [hfR_G, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (show (0 : ℕ) ≠ p by omega), hG0, mul_zero, mul_zero, add_zero]
  have hfR1 : f_R.coeff 1 = γ_R := by
    rw [coeff_mapPolyS]
    congr 1; exact Subtype.ext hf1
  -- Term `n = 0`: `(derivative f_R).coeff (p - 1) = ε_R * p`
  have hterm0 : (Polynomial.derivative f_R).coeff (p - 1) = ε_R * (p : ZMod (p ^ 3)) := by
    have hp1_cast : ((p - 1 : ℕ) : ZMod (p ^ 3)) + 1 = (p : ZMod (p ^ 3)) := by
      have hnat : p - 1 + 1 = p := by omega
      have := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hnat
      simpa [Nat.cast_add] using this
    rw [Polynomial.coeff_derivative, show p - 1 + 1 = p by omega, hp1_cast,
      mul_comm, ← Polynomial.coeff_C_mul]
    have hpf : C (p : ZMod (p ^ 3)) * f_R =
        C ((p : ZMod (p ^ 3)) * ε_R) * X ^ p +
        C ((p : ZMod (p ^ 3)) ^ 2) * A -
        C ((p : ZMod (p ^ 3)) ^ 2 * ε_R) * (X ^ p * B) := by
      rw [hfR_G]
      simp only [G, map_mul, map_pow]
      have hCp3 : (C (p : ZMod (p ^ 3))) ^ 3 = 0 := by rw [← map_pow, hp3_zero, map_zero]
      linear_combination (-A * B + C ε_R * X ^ p * B ^ 2 + C (p : ZMod (p ^ 3)) * A * B ^ 2) * hCp3
    rw [hpf, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, hAp, Polynomial.coeff_X_pow_mul',
      if_pos (le_refl p), Nat.sub_self, hB0]
    ring
  -- Terms `1 ≤ n < m`: `(derivative f_R * f_R ^ (2 * n)).coeff (p - 1) = 0`
  have hterm_mid : ∀ n : ℕ, 1 ≤ n → n < m →
      (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1) = 0 := by
    intro n hn1 hnm
    have hfp : (f_R ^ (2 * n + 1)).coeff p = 0 := by
      rw [hfR_G, add_pow, finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have h3 : 3 ≤ 2 * n + 1 := by omega
        rw [Nat.sub_zero, pow_zero, one_mul, mul_pow, ← map_pow, hp_pow_zero (2 * n + 1) h3,
          map_zero, zero_mul, zero_mul, Polynomial.coeff_zero]
      · by_cases hk1 : k = 1
        · subst hk1
          have hsub : 2 * n + 1 - 1 = 2 * n := by omega
          rw [hsub, pow_one]
          have hrew : C ε_R * X ^ p * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n) *
              (((2 * n + 1).choose 1 : ℕ) : (ZMod (p ^ 3))[X]) =
              X ^ p * (C ε_R * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n) *
                (((2 * n + 1).choose 1 : ℕ) : (ZMod (p ^ 3))[X])) := by ring
          rw [hrew, Polynomial.coeff_X_pow_mul', if_pos (le_refl p), Nat.sub_self]
          simp only [Polynomial.mul_coeff_zero, poly_coeff_pow_zero, hG0,
            mul_zero, zero_pow (by omega : 2 * n ≠ 0), zero_mul]
        · have hk2 : 2 ≤ k := by omega
          have hrew : (C ε_R * X ^ p) ^ k * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n + 1 - k) *
              (((2 * n + 1).choose k : ℕ) : (ZMod (p ^ 3))[X]) =
              X ^ (p * k) * (C ε_R ^ k * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n + 1 - k) *
                (((2 * n + 1).choose k : ℕ) : (ZMod (p ^ 3))[X])) := by
            rw [mul_pow, ← pow_mul]; ring
          rw [hrew, Polynomial.coeff_X_pow_mul', if_neg (by nlinarith)]
    have hderiv_pow : Polynomial.derivative (f_R ^ (2 * n + 1)) =
        C ((2 * n + 1 : ℕ) : ZMod (p ^ 3)) * (Polynomial.derivative f_R * f_R ^ (2 * n)) := by
      rw [Polynomial.derivative_pow, Nat.add_sub_cancel]; ring
    have hc := congr_arg (fun r : (ZMod (p ^ 3))[X] => r.coeff (p - 1)) hderiv_pow
    rw [Polynomial.coeff_derivative, show p - 1 + 1 = p by omega, hfp, zero_mul,
      Polynomial.coeff_C_mul] at hc
    have hcop : Nat.Coprime (2 * n + 1) (p ^ 3) := by
      refine Nat.Coprime.pow_right 3 ?_
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hu : ((2 * n + 1 : ℕ) : ZMod (p ^ 3)) * ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
      zmod_coprime_mul_inv hcop
    calc (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1)
        = ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ *
            (((2 * n + 1 : ℕ) : ZMod (p ^ 3)) *
              (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1)) := by
            rw [← mul_assoc, mul_comm _ ((2 * n + 1 : ℕ) : ZMod (p ^ 3)), hu, one_mul]
      _ = ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ * 0 := by rw [← hc]
      _ = 0 := mul_zero _
  -- Term `n = m` (`2 * m = p - 1`): `(derivative f_R * f_R ^ (p - 1)).coeff (p - 1) = γ_R ^ p = 0`
  have hterm_m : (Polynomial.derivative f_R * f_R ^ (2 * m)).coeff (p - 1) = 0 := by
    have hX_fR : X ∣ f_R := Polynomial.X_dvd_iff.mpr hfR0
    obtain ⟨h, hh⟩ := hX_fR
    have hh0 : h.coeff 0 = γ_R := by
      have h1 := congr_arg (fun r : (ZMod (p ^ 3))[X] => r.coeff 1) hh
      rw [hfR1, Polynomial.coeff_X_mul] at h1
      exact h1.symm
    have h2m : 2 * m = p - 1 := by omega
    rw [h2m, hh, mul_pow, mul_left_comm (Polynomial.derivative (X * h)) (X ^ (p - 1)) (h ^ (p - 1)),
      Polynomial.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self, Polynomial.mul_coeff_zero,
      poly_coeff_pow_zero, ← hh, Polynomial.coeff_derivative, Nat.cast_zero, zero_add, zero_add,
      mul_one, hfR1, hh0, ← pow_succ', show p - 1 + 1 = p by omega]
    obtain ⟨q, hq⟩ := zmod_dvd_p_of_proj_eq_zero hp γ_R hγ_mod_p
    rw [hq, mul_pow, hp_pow_zero p hp_ge3, zero_mul]
  -- Evaluate the sum in `hmap_eq`!
  dsimp only
  rw [← hmap_eq, hLcomp_R_eq, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp only [legPoly_zero, Polynomial.eval_one, map_one, mul_zero, pow_zero, mul_one]
    exact hterm0
  · intro n hn hn0
    rw [Finset.mem_range] at hn
    rw [show Polynomial.derivative f_R * (C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * f_R ^ (2 * n)) =
        C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * (Polynomial.derivative f_R * f_R ^ (2 * n)) by ring,
      Polynomial.coeff_C_mul]
    by_cases hnm : n = m
    · subst hnm; rw [hterm_m, mul_zero]
    · rw [hterm_mid n (by omega) (by omega), mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))

/- #### 4.5 Final Split-Case Theorems matching `test_190969.lean` -/

/-- Main split-case congruence: for any prime `p ≠ 2, 7` with `IsSquare (-7 : ZMod p)`, there is
`s₀ : ZMod (p ^ 2)` with `s₀ ^ 2 = -7` such that `P_m(u₁)^2 = P_m(u₂)^2` in `ZMod (p ^ 2)`. -/
theorem split_legPoly_sq_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ s₀ : ZMod (p ^ 2), s₀ ^ 2 = -7 ∧
      let m := (p - 1) / 2
      let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
      (legPoly (ZMod (p ^ 2)) m).eval ((1 - 3 * s₀) * inv32) ^ 2 =
        (legPoly (ZMod (p ^ 2)) m).eval ((1 + 3 * s₀) * inv32) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨aZ, bZ, hab_eq, haZ_ne, hbZ_ne, hparZ⟩ := split_prime_sum_sq hp hp2 hp7 hsq
  set a : ℕ := aZ.natAbs
  set b : ℕ := bZ.natAbs
  have hp_ab : p = a ^ 2 + 7 * b ^ 2 := by
    have hZ : (p : ℤ) = (a : ℤ) ^ 2 + 7 * (b : ℤ) ^ 2 := by
      have ha2 : (a : ℤ) ^ 2 = aZ ^ 2 := Int.natAbs_sq aZ
      have hb2 : (b : ℤ) ^ 2 = bZ ^ 2 := Int.natAbs_sq bZ
      linarith
    exact_mod_cast hZ
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr haZ_ne)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hbZ_ne)
  have hpar : (a + b) % 2 = 1 := by
    have h1 : ((a : ℤ) + (b : ℤ)) % 2 = (aZ + bZ) % 2 := by
      have ha : (a : ℤ) % 2 = aZ % 2 := by
        rcases Int.natAbs_eq aZ with h | h <;> omega
      have hb : (b : ℤ) % 2 = bZ % 2 := by
        rcases Int.natAbs_eq bZ with h | h <;> omega
      omega
    have h2 : ((a : ℤ) + (b : ℤ)) % 2 ≠ 0 := by rw [h1]; exact hparZ
    omega
  obtain ⟨ep, em, hdeg_prod⟩ := exists_split_reduced_endos hp_ab ha1 hb1 hpar
  obtain ⟨s_raw, hs_raw⟩ := exists_sqrt_neg7_mod_p3 hp hp2 hp7 hsq
  let proj := ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  let proj2 := ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2))
  -- Align sign of `s0_3` so `a + b * proj s0_3 = 0` in `ZMod p`
  have hprod_p : ((a : ZMod p) + (b : ZMod p) * proj s_raw) *
      ((a : ZMod p) - (b : ZMod p) * proj s_raw) = 0 := by
    have hs_p : proj s_raw ^ 2 = -7 := by rw [← map_pow, hs_raw, map_neg, map_ofNat]
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hp_cast : (p : ZMod p) = (a : ZMod p) ^ 2 + 7 * (b : ZMod p) ^ 2 := by
      have h := congr_arg (Nat.cast (R := ZMod p)) hp_ab
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    calc ((a : ZMod p) + (b : ZMod p) * proj s_raw) * ((a : ZMod p) - (b : ZMod p) * proj s_raw)
        = (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 * proj s_raw ^ 2 := by ring
      _ = (a : ZMod p) ^ 2 + 7 * (b : ZMod p) ^ 2 := by rw [hs_p]; ring
      _ = 0 := by rw [← hp_cast, hp0]
  have hs0_ex : ∃ s0_3 : ZMod (p ^ 3), s0_3 ^ 2 = -7 ∧
      (a : ZMod p) + (b : ZMod p) * proj s0_3 = 0 := by
    rcases mul_eq_zero.mp hprod_p with h1 | h2
    · exact ⟨s_raw, hs_raw, h1⟩
    · refine ⟨-s_raw, by rw [neg_sq, hs_raw], ?_⟩
      rw [map_neg]; linear_combination h2
  obtain ⟨s0_3, hs0_3, hab_mod_p⟩ := hs0_ex
  have hinv2_3 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := zmod_two_mul_inv hp hp2 3
  set inv2_3 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
  have hs_S : (Quad7.s : K) ∈ S := ⟨0, ⟨-1, 2⟩, by ext <;> simp [toK]⟩
  have hpi_S : (a : K) + (b : K) * Quad7.s ∈ S :=
    S.add_mem (S_natCast_mem a) (S.mul_mem (S_natCast_mem b) hs_S)
  have hpibar_S : (a : K) - (b : K) * Quad7.s ∈ S :=
    S.sub_mem (S_natCast_mem a) (S.mul_mem (S_natCast_mem b) hs_S)
  have hpi_ne : (a : K) + (b : K) * Quad7.s ≠ 0 := fun h0 => by
    have hre := congr_arg Quad7.re h0; simp [Quad7.s] at hre; omega
  have hpibar_ne : (a : K) - (b : K) * Quad7.s ≠ 0 := fun h0 => by
    have hre := congr_arg Quad7.re h0; simp [Quad7.s] at hre; omega
  -- Evaluate `φ_p` and `φ_m` on `a ± b*s`
  have eval_pi : ∀ {R : Type} [CommRing R] (i2 sR : R) (hi2 : 2 * i2 = 1) (hsR : sR ^ 2 = -7),
      evalS i2 sR hi2 hsR ⟨(a : K) + (b : K) * Quad7.s, hpi_S⟩ = (a : R) + (b : R) * sR := by
    intro R _ i2 sR hi2 hsR
    have hS : (⟨(a : K) + (b : K) * Quad7.s, hpi_S⟩ : S) =
        (a : S) + (b : S) * ⟨Quad7.s, hs_S⟩ := Subtype.ext rfl
    rw [hS, map_add, map_mul, map_natCast, map_natCast, evalS_s]
  have eval_pibar : ∀ {R : Type} [CommRing R] (i2 sR : R) (hi2 : 2 * i2 = 1) (hsR : sR ^ 2 = -7),
      evalS i2 sR hi2 hsR ⟨(a : K) - (b : K) * Quad7.s, hpibar_S⟩ = (a : R) - (b : R) * sR := by
    intro R _ i2 sR hi2 hsR
    have hS : (⟨(a : K) - (b : K) * Quad7.s, hpibar_S⟩ : S) =
        (a : S) - (b : S) * ⟨Quad7.s, hs_S⟩ := Subtype.ext rfl
    rw [hS, map_sub, map_mul, map_natCast, map_natCast, evalS_s]
  -- Step 2 gives `ep.N.natDegree ≥ p` and `em.N.natDegree ≥ p`, hence BOTH equal `p`!
  have h2_p : (2 : ZMod p) * proj inv2_3 = 1 := by
    rw [← map_ofNat proj 2, ← map_mul, hinv2_3, map_one]
  have hs_p : proj s0_3 ^ 2 = -7 := by rw [← map_pow, hs0_3, map_neg, map_ofNat]
  have hneg_s_p : (-proj s0_3) ^ 2 = -7 := by rw [neg_sq, hs_p]
  have hge_p : p ≤ ep.N.natDegree :=
    (step2_mod_p hp h2_p hs_p hpi_S ep (by rw [eval_pi]; exact hab_mod_p)).1
  have hge_m : p ≤ em.N.natDegree :=
    (step2_mod_p hp h2_p hneg_s_p hpibar_S em
      (by rw [eval_pibar]; linear_combination hab_mod_p)).1
  have hdeg_ep : ep.N.natDegree = p := by nlinarith
  have hdeg_em : em.N.natDegree = p := by nlinarith
  -- Step 3 for `(ep, s0_3)` and `(em, -s0_3)`!
  have hneg_s0_3 : (-s0_3) ^ 2 = -7 := by rw [neg_sq, hs0_3]
  have hcong_p := step3_mod_p3 hp hp2 hinv2_3 hs0_3 hpi_S hpi_ne ep hdeg_ep (by
    rw [eval_pi, map_add, map_mul, map_natCast, map_natCast]; exact hab_mod_p)
  have hcong_m := step3_mod_p3 hp hp2 hinv2_3 hneg_s0_3 hpibar_S hpibar_ne em hdeg_em (by
    rw [eval_pibar, map_sub, map_mul, map_neg, map_natCast, map_natCast]; linear_combination hab_mod_p)
  dsimp only at hcong_p hcong_m
  rw [eval_pi, evalS_u1K] at hcong_p
  rw [eval_pibar, evalS_u1K] at hcong_m
  -- Multiply both congruences by `a - b * s0_3`, since `(a - b*s0_3)*(a + b*s0_3) = p` in `ZMod (p^3)`!
  have hnorm3 : ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
      ((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) = (p : ZMod (p ^ 3)) := by
    have hp_cast : (p : ZMod (p ^ 3)) = (a : ZMod (p ^ 3)) ^ 2 + 7 * (b : ZMod (p ^ 3)) ^ 2 := by
      have h := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hp_ab
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    rw [hp_cast]
    linear_combination -(b : ZMod (p ^ 3)) ^ 2 * hs0_3
  set εp3 := evalS inv2_3 s0_3 hinv2_3 hs0_3 ⟨ep.N.leadingCoeff, ep.hN_inS ep.N.natDegree⟩
  set εm3 := evalS inv2_3 (-s0_3) hinv2_3 hneg_s0_3 ⟨em.N.leadingCoeff, em.hN_inS em.N.natDegree⟩
  have hεp_sq : εp3 ^ 2 = 1 := by
    have hS : (⟨ep.N.leadingCoeff, ep.hN_inS ep.N.natDegree⟩ : S) ^ 2 = 1 := Subtype.ext ep.hlc_sq
    rw [← map_pow, hS, map_one]
  have hεm_sq : εm3 ^ 2 = 1 := by
    have hS : (⟨em.N.leadingCoeff, em.hN_inS em.N.natDegree⟩ : S) ^ 2 = 1 := Subtype.ext em.hlc_sq
    rw [← map_pow, hS, map_one]
  set m := (p - 1) / 2
  have hp_mul_p : (p : ZMod (p ^ 3)) *
      (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5) =
      (p : ZMod (p ^ 3)) * (εp3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by
    calc (p : ZMod (p ^ 3)) * (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5)
        = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
            (((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) *
              (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5)) := by
          rw [← mul_assoc, hnorm3]
      _ = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) * (εp3 * (p : ZMod (p ^ 3))) := by
          rw [hcong_p]
      _ = (p : ZMod (p ^ 3)) * (εp3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by ring
  have hp_mul_m : (p : ZMod (p ^ 3)) *
      (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5) =
      (p : ZMod (p ^ 3)) * (εm3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by
    have hrew1 : (a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * -s0_3 =
        (a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3 := by ring
    have hrew2 : (1 - 3 * -s0_3) * inv2_3 ^ 5 = (1 + 3 * s0_3) * inv2_3 ^ 5 := by ring
    rw [hrew1, hrew2] at hcong_m
    calc (p : ZMod (p ^ 3)) * (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5)
        = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
            (((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) *
              (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5)) := by
          rw [← mul_assoc, hnorm3]
      _ = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) * (εm3 * (p : ZMod (p ^ 3))) := by
          rw [hcong_m]
      _ = (p : ZMod (p ^ 3)) * (εm3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by ring
  -- Descend to `ZMod (p ^ 2)` via `zmod_cancel_p_to_sq`!
  have hdesc_p := zmod_cancel_p_to_sq hp hp_mul_p
  have hdesc_m := zmod_cancel_p_to_sq hp hp_mul_m
  -- Helper: `proj2 ((legPoly (ZMod (p^3)) m).eval x) = (legPoly (ZMod (p^2)) m).eval (proj2 x)`
  have hproj2_leg : ∀ x : ZMod (p ^ 3),
      proj2 ((legPoly (ZMod (p ^ 3)) m).eval x) = (legPoly (ZMod (p ^ 2)) m).eval (proj2 x) := by
    intro x
    unfold legPoly
    simp only [Polynomial.eval_finsetSum, map_sum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_X,
      map_mul, map_pow, map_neg, map_one, map_natCast]
  -- Check `proj2 (inv2_3 ^ 5) = (32 : ZMod (p ^ 2))⁻¹`
  have hinv32_eq : proj2 (inv2_3 ^ 5) = (32 : ZMod (p ^ 2))⁻¹ := by
    have hcop2 : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hcop32 : Nat.Coprime 32 (p ^ 2) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
      exact (hcop2.pow_left 5).pow_right 2
    have h32inv : (32 : ZMod (p ^ 2)) * (32 : ZMod (p ^ 2))⁻¹ = 1 := zmod_coprime_mul_inv hcop32
    have h32_proj : (32 : ZMod (p ^ 2)) * proj2 (inv2_3 ^ 5) = 1 := by
      have h25 : (32 : ZMod (p ^ 3)) * inv2_3 ^ 5 = 1 := by
        calc (32 : ZMod (p ^ 3)) * inv2_3 ^ 5 = ((2 : ZMod (p ^ 3)) * inv2_3) ^ 5 := by ring
          _ = 1 := by rw [hinv2_3, one_pow]
      have h := congr_arg proj2 h25
      simpa [map_mul, map_ofNat] using h
    calc proj2 (inv2_3 ^ 5)
        = (32 : ZMod (p ^ 2))⁻¹ * ((32 : ZMod (p ^ 2)) * proj2 (inv2_3 ^ 5)) := by
            rw [← mul_assoc, mul_comm _ (32 : ZMod (p ^ 2)), h32inv, one_mul]
      _ = (32 : ZMod (p ^ 2))⁻¹ := by rw [h32_proj, mul_one]
  refine ⟨proj2 s0_3, by rw [← map_pow, hs0_3, map_neg, map_ofNat], ?_⟩
  dsimp only
  rw [hproj2_leg, map_mul, map_sub, map_one, map_mul, map_ofNat, hinv32_eq] at hdesc_p
  rw [hproj2_leg, map_mul, map_add, map_one, map_mul, map_ofNat, hinv32_eq] at hdesc_m
  rw [hdesc_p, hdesc_m]
  simp only [map_mul, mul_pow, ← map_pow, hεp_sq, hεm_sq, map_one, one_mul]

/-- Direct corollary matching `test_190969.lean :: sMod_mul_s_eq_legPoly_sq_diff`:
if `Quad7.ofBase x * Quad7.s` equals the `Quad7 (ZMod (p ^ 2))` Legendre square difference,
then `x = 0` in `ZMod (p ^ 2)`. -/
theorem split_quad7_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) {x : ZMod (p ^ 2)}
    (hx :
      let m := (p - 1) / 2
      let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
      let u₁ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, -3 * inv32⟩
      let u₂ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, 3 * inv32⟩
      Quad7.ofBase x * Quad7.s =
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 -
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2) :
    x = 0 := by
  obtain ⟨s₀, hs₀, hleg⟩ := split_legPoly_sq_eq hp hp2 hp7 hsq
  let ψ : Quad7 (ZMod (p ^ 2)) →+* ZMod (p ^ 2) :=
    { toFun := fun z => z.re + z.im * s₀
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [Quad7.mul_re, Quad7.mul_im]
        linear_combination -z.im * w.im * hs₀
      map_zero' := by simp
      map_add' := fun z w => by simp only [Quad7.add_re, Quad7.add_im]; ring }
  have hψ_leg : ∀ (n : ℕ) (u : Quad7 (ZMod (p ^ 2))),
      ψ ((legPoly (Quad7 (ZMod (p ^ 2))) n).eval u) = (legPoly (ZMod (p ^ 2)) n).eval (ψ u) := by
    intro n u
    unfold legPoly
    simp only [Polynomial.eval_finsetSum, map_sum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_X,
      map_mul, map_pow, map_neg, map_one, map_natCast]
  have h1 := congr_arg ψ hx
  dsimp only at h1 hleg
  rw [map_sub, map_pow, map_pow, hψ_leg, hψ_leg] at h1
  have hu1 : ψ ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ =
      (1 - 3 * s₀) * (32 : ZMod (p ^ 2))⁻¹ := by
    simp only [ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  have hu2 : ψ ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ =
      (1 + 3 * s₀) * (32 : ZMod (p ^ 2))⁻¹ := by
    simp only [ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  have hlhs : ψ (Quad7.ofBase x * Quad7.s) = x * s₀ := by
    simp [ψ, Quad7.ofBase, Quad7.s]
  rw [hu1, hu2, hlhs, hleg, sub_self] at h1
  have h7x : (7 : ZMod (p ^ 2)) * x = 0 := by
    have h2 := congr_arg (· * s₀) h1
    rw [zero_mul, mul_assoc, ← sq, hs₀] at h2
    linear_combination -h2
  have hcop7 : Nat.Coprime 7 (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h7inv : (7 : ZMod (p ^ 2)) * (7 : ZMod (p ^ 2))⁻¹ = 1 := zmod_coprime_mul_inv hcop7
  calc x = (7 : ZMod (p ^ 2))⁻¹ * ((7 : ZMod (p ^ 2)) * x) := by
          rw [← mul_assoc, mul_comm _ (7 : ZMod (p ^ 2)), h7inv, one_mul]
    _ = 0 := by rw [h7x, mul_zero]

end Module4

end SplitCase

end Conjecture1Proof

/-- Main proof assembly for `OeisA190969.conjecture_1`. -/
theorem conjecture_1_proof (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    sMod p 2 = 0 := by
  by_cases h3 : p = 3
  · subst h3; exact Conjecture1Proof.sMod_3
  by_cases h5 : p = 5
  · subst h5; exact Conjecture1Proof.sMod_5
  by_cases h7 : p = 7
  · subst h7; exact Conjecture1Proof.sMod_7
  by_cases hsq : IsSquare (-7 : ZMod p)
  · exact Conjecture1Proof.SplitCase.split_quad7_eq_zero hp hp2 h7 hsq
      (Conjecture1Proof.sMod_mul_s_eq_legPoly_sq_diff hp hp2)
  · exact Conjecture1Proof.sMod_inert hp hp2 h7 hsq

end OeisA190969
