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

public import OeisA190969Conjecture1.InertCase
public import Mathlib

/-!
# Split Case Setup: `K = ℚ(√-7)`, Euclidean Ring `ℤ[η]`, Subring `S`, and Formal Power Series
-/

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace OeisA190969

namespace Conjecture1Proof

open Polynomial Finset

namespace SplitCase

/- ### Module 1: Field `K = Quad7 ℚ`, Euclidean Domain `EtaRing = ℤ[η]`, Splitting `p = a² + 7b²`, Subring `S`, and Gauss's Lemma -/

abbrev K := Quad7 ℚ

namespace KField

def normQ (z : K) : ℚ := z.re ^ 2 + 7 * z.im ^ 2

lemma normQ_eq_zero_iff (z : K) : normQ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : z.re = 0 := by
      by_contra hne
      have h1 : 0 < z.re ^ 2 := sq_pos_of_ne_zero hne
      have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
      unfold normQ at h; linarith
    have him : z.im = 0 := by
      by_contra hne
      have h1 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hne
      unfold normQ at h; rw [hre] at h; linarith
    ext <;> simp [hre, him]
  · rintro rfl; simp [normQ]

noncomputable instance : Inv K := ⟨fun z => ⟨z.re / normQ z, -z.im / normQ z⟩⟩

lemma inv_re (z : K) : z⁻¹.re = z.re / normQ z := rfl
lemma inv_im (z : K) : z⁻¹.im = -z.im / normQ z := rfl

noncomputable instance : Field K where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg Quad7.re h; norm_num at this⟩
  mul_inv_cancel z hz := by
    have hn : normQ z ≠ 0 := mt (normQ_eq_zero_iff z).mp hz
    ext
    · simp only [Quad7.mul_re, Quad7.one_re, inv_re, inv_im]
      unfold normQ at hn ⊢
      field_simp [hn]; ring
    · simp only [Quad7.mul_im, Quad7.one_im, inv_re, inv_im]
      unfold normQ at hn ⊢
      field_simp [hn]; ring
  inv_zero := by ext <;> simp [inv_re, inv_im, normQ]
  nnqsmul := _
  qsmul := _

instance : CharZero K where
  cast_injective a b h := by
    have := congr_arg Quad7.re h
    simpa using this

end KField

/-- Ring of integers `ℤ[η]` where `η = (1 + √(-7))/2` satisfies `η² - η + 2 = 0`. -/
@[ext]
structure EtaRing where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace EtaRing

instance : Zero EtaRing := ⟨⟨0, 0⟩⟩
instance : One EtaRing := ⟨⟨1, 0⟩⟩
instance : Add EtaRing := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg EtaRing := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub EtaRing := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
-- (a + bη)(c + dη) = (ac - 2bd) + (ad + bc + bd)η since η² = η - 2
instance : Mul EtaRing := ⟨fun x y => ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : NatCast EtaRing := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast EtaRing := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_a : (0 : EtaRing).a = 0 := rfl
@[simp] lemma zero_b : (0 : EtaRing).b = 0 := rfl
@[simp] lemma one_a : (1 : EtaRing).a = 1 := rfl
@[simp] lemma one_b : (1 : EtaRing).b = 0 := rfl
@[simp] lemma add_a (x y : EtaRing) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : EtaRing) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : EtaRing) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : EtaRing) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : EtaRing) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : EtaRing) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : EtaRing) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : EtaRing) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : EtaRing).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : EtaRing).b = 0 := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : EtaRing).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : EtaRing).b = 0 := rfl

instance : CommRing EtaRing where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : EtaRing)).a = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := EtaRing), natCast_a]; simp
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : EtaRing)).b = 0 := by
  rw [← Nat.cast_ofNat (R := EtaRing), natCast_b]

def eta : EtaRing := ⟨0, 1⟩
def conj (x : EtaRing) : EtaRing := ⟨x.a + x.b, -x.b⟩
def normZ (x : EtaRing) : ℤ := x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2
def norm (x : EtaRing) : ℕ := (normZ x).toNat

lemma normZ_nonneg (x : EtaRing) : 0 ≤ normZ x := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

lemma norm_coe (x : EtaRing) : (norm x : ℤ) = normZ x :=
  Int.toNat_of_nonneg (normZ_nonneg x)

lemma normZ_mul (x y : EtaRing) : normZ (x * y) = normZ x * normZ y := by
  simp only [normZ, mul_a, mul_b]; ring

lemma norm_mul (x y : EtaRing) : norm (x * y) = norm x * norm y := by
  zify; rw [norm_coe, norm_coe, norm_coe, normZ_mul]

lemma normZ_eq_zero_iff (x : EtaRing) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.a + x.b) ^ 2 + 7 * x.b ^ 2 = 0 := by unfold normZ at h; linarith
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by rw [hb] at h4; nlinarith
    ext <;> simp [ha, hb]
  · rintro rfl; simp [normZ]

lemma norm_eq_zero_iff (x : EtaRing) : norm x = 0 ↔ x = 0 := by
  rw [← normZ_eq_zero_iff, ← norm_coe]; omega

lemma norm_pos {x : EtaRing} (hx : x ≠ 0) : 0 < norm x :=
  Nat.pos_of_ne_zero (mt (norm_eq_zero_iff x).mp hx)

lemma mul_conj (x : EtaRing) : x * conj x = (normZ x : EtaRing) := by
  ext
  · simp only [mul_a, conj, intCast_a, normZ]; ring
  · simp only [mul_b, conj, intCast_b]; ring

instance : IsDomain EtaRing where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg EtaRing.a h; norm_num at this⟩
  mul_left_cancel_of_ne_zero {x} hx y z h := by
    dsimp only at h
    have hsub : x * (y - z) = 0 := by rw [mul_sub, h, sub_self]
    have hn : norm x * norm (y - z) = 0 := by rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    have hnx : norm x ≠ 0 := mt (norm_eq_zero_iff x).mp hx
    have hnyz : norm (y - z) = 0 := (mul_eq_zero.mp hn).resolve_left hnx
    exact sub_eq_zero.mp ((norm_eq_zero_iff (y - z)).mp hnyz)
  mul_right_cancel_of_ne_zero {x} hx y z h := by
    dsimp only at h
    have hsub : (y - z) * x = 0 := by rw [sub_mul, h, sub_self]
    have hn : norm (y - z) * norm x = 0 := by rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    have hnx : norm x ≠ 0 := mt (norm_eq_zero_iff x).mp hx
    have hnyz : norm (y - z) = 0 := (mul_eq_zero.mp hn).resolve_right hnx
    exact sub_eq_zero.mp ((norm_eq_zero_iff (y - z)).mp hnyz)

/-- Nearest-integer rounding of `num / den` for `den > 0`. -/
def roundDiv (num den : ℤ) : ℤ := (2 * num + den) / (2 * den)

lemma roundDiv_bound (num den : ℤ) (hd : 0 < den) :
    |2 * (num - roundDiv num den * den)| ≤ den := by
  unfold roundDiv
  have h2d : 0 < 2 * den := by omega
  have hmod_lo : 0 ≤ (2 * num + den) % (2 * den) := Int.emod_nonneg _ (by omega)
  have hmod_hi : (2 * num + den) % (2 * den) < 2 * den := Int.emod_lt_of_pos _ h2d
  have hdiv := Int.mul_ediv_add_emod (2 * num + den) (2 * den)
  have hcomm : 2 * (num - (2 * num + den) / (2 * den) * den) =
      2 * num - 2 * den * ((2 * num + den) / (2 * den)) := by ring
  rw [hcomm, abs_le]
  constructor <;> omega

def edivEta (x y : EtaRing) : EtaRing :=
  if y = 0 then 0 else
  let xy := x * conj y
  let N := normZ y
  let q2 := roundDiv xy.b N
  let r2 := xy.b - q2 * N
  let q1 := roundDiv (2 * xy.a + r2) (2 * N)
  ⟨q1, q2⟩

lemma norm_emod_lt (x y : EtaRing) (hy : y ≠ 0) :
    norm (x - y * edivEta x y) < norm y := by
  have hNpos : 0 < normZ y := by
    have := norm_pos hy; rw [← norm_coe]; omega
  set q := edivEta x y
  set xy := x * conj y
  set N := normZ y
  set q2 := roundDiv xy.b N
  set r2 := xy.b - q2 * N
  set q1 := roundDiv (2 * xy.a + r2) (2 * N)
  have hq : q = ⟨q1, q2⟩ := by simp [q, edivEta, hy, xy, N, q2, r2, q1]
  have hr2_bd : |2 * r2| ≤ N := roundDiv_bound xy.b N hNpos
  have hr1_bd_raw : |2 * ((2 * xy.a + r2) - q1 * (2 * N))| ≤ 2 * N :=
    roundDiv_bound (2 * xy.a + r2) (2 * N) (by omega)
  set r1 := xy.a - q1 * N
  have hr1_bd : |2 * r1 + r2| ≤ N := by
    have hEq : 2 * ((2 * xy.a + r2) - q1 * (2 * N)) = 2 * (2 * r1 + r2) := by
      simp [r1]; ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hr1_bd_raw
    omega
  have hrem_conj : (x - y * q) * conj y = ⟨r1, r2⟩ := by
    rw [sub_mul, mul_assoc, mul_comm q (conj y), ← mul_assoc, mul_conj]
    rw [hq]
    ext <;> simp [xy, N, r1, r2] <;> ring
  have h16 : 16 * normZ ⟨r1, r2⟩ = 4 * (2 * r1 + r2) ^ 2 + 7 * (2 * r2) ^ 2 := by
    simp [normZ]; ring
  have hsq1 : (2 * r1 + r2) ^ 2 ≤ N ^ 2 := by
    have := abs_le.mp hr1_bd; nlinarith
  have hsq2 : (2 * r2) ^ 2 ≤ N ^ 2 := by
    have := abs_le.mp hr2_bd; nlinarith
  have hlt : normZ ⟨r1, r2⟩ < N ^ 2 := by nlinarith
  have hconj_norm : normZ (conj y) = N := by simp [conj, normZ, N]; ring
  have hprod : normZ (x - y * q) * N = normZ ⟨r1, r2⟩ := by
    rw [← hconj_norm, ← normZ_mul, hrem_conj]
  have hres : normZ (x - y * q) < N := by nlinarith
  zify; rw [norm_coe, norm_coe]; exact hres

noncomputable instance : EuclideanDomain EtaRing where
  quotient := edivEta
  quotient_zero x := by simp [edivEta]
  remainder x y := x - y * edivEta x y
  quotient_mul_add_remainder_eq x y := by ring
  r a b := norm a < norm b
  r_wellFounded := InvImage.wf norm wellFounded_lt
  remainder_lt x y hy := norm_emod_lt x y hy
  mul_left_not_lt a b hb := by
    show ¬ norm (a * b) < norm a
    rw [norm_mul]
    have hnb : 1 ≤ norm b := norm_pos hb
    nlinarith

/-- Embedding `ℤ[η] →+* K = Quad7 ℚ` sending `a + bη ↦ (a + b/2) + (b/2)s`. -/
def toK : EtaRing →+* K where
  toFun x := ⟨(x.a : ℚ) + (x.b : ℚ) / 2, (x.b : ℚ) / 2⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp <;> ring

lemma toK_injective : Function.Injective toK := by
  intro x y h
  have him : (x.b : ℚ) / 2 = (y.b : ℚ) / 2 := congr_arg Quad7.im h
  have hb : x.b = y.b := by exact_mod_cast (by linarith : (x.b : ℚ) = (y.b : ℚ))
  have hre : (x.a : ℚ) + (x.b : ℚ) / 2 = (y.a : ℚ) + (y.b : ℚ) / 2 := congr_arg Quad7.re h
  have ha : x.a = y.a := by rw [hb] at hre; exact_mod_cast (by linarith : (x.a : ℚ) = (y.a : ℚ))
  ext <;> assumption

lemma norm_unit_iff (x : EtaRing) : IsUnit x ↔ norm x = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have := congr_arg norm huv
    rw [norm_mul, show norm 1 = 1 by rfl] at this
    exact Nat.eq_one_of_mul_eq_one_right this
  · intro h
    have h1 : x * conj x = 1 := by
      rw [mul_conj, ← norm_coe, h]; rfl
    exact ⟨⟨x, conj x, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- Every odd prime `p` with `IsSquare (-7 : ZMod p)` splits as `p = a² + 7b²` with `a, b ∈ ℤ`. -/
lemma split_prime_sum_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ a b : ℤ, a ^ 2 + 7 * b ^ 2 = (p : ℤ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ (a + b) % 2 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hsq
  have hr_eq : r ^ 2 = (-7 : ZMod p) := by rw [sq]; exact hr.symm
  have hr0_div : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 + 7) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.natCast_zmod_val]
    rw [hr_eq]; ring
  set r₀ : ℤ := if (r.val : ℤ) % 2 = 0 then (r.val : ℤ) + p else (r.val : ℤ)
  have hp_odd : (p : ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2; omega
  have hr₀_odd : r₀ % 2 = 1 := by
    dsimp only [r₀]; split_ifs with h <;> omega
  have hr₀_div : (p : ℤ) ∣ (r₀ ^ 2 + 7) := by
    dsimp only [r₀]; split_ifs with h
    · obtain ⟨c, hc⟩ := hr0_div
      exact ⟨c + 2 * (r.val : ℤ) + p, by linarith⟩
    · exact hr0_div
  set k : ℤ := (r₀ + 1) / 2
  have hr₀_eq : r₀ = 2 * k - 1 := by omega
  have hk_div : (p : ℤ) ∣ (k ^ 2 - k + 2) := by
    have h4 : r₀ ^ 2 + 7 = 4 * (k ^ 2 - k + 2) := by rw [hr₀_eq]; ring
    rw [h4] at hr₀_div
    have hcop : IsCoprime (p : ℤ) 4 := by
      have : Nat.Coprime p 4 := (hp.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right 2
      exact_mod_cast this.isCoprime
    exact hcop.dvd_of_dvd_mul_left hr₀_div
  set z : EtaRing := ⟨k, -1⟩
  set π : EtaRing := EuclideanDomain.gcd (p : EtaRing) z
  have hπp : π ∣ (p : EtaRing) := EuclideanDomain.gcd_dvd_left _ _
  have hπz : π ∣ z := EuclideanDomain.gcd_dvd_right _ _
  have hnorm_p : norm (p : EtaRing) = p ^ 2 := by
    zify; rw [norm_coe]; simp [normZ, sq]
  have hndvd : norm π ∣ p ^ 2 := by
    obtain ⟨q, hq⟩ := hπp
    rw [← hnorm_p, hq, norm_mul]
    exact dvd_mul_right _ _
  have hcases : norm π = 1 ∨ norm π = p ∨ norm π = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hndvd
    obtain ⟨i, hi, heq⟩ := hndvd
    interval_cases i <;> simp [heq]
  have hne1 : norm π ≠ 1 := by
    intro h1
    have hu : IsUnit π := (norm_unit_iff π).mpr h1
    obtain ⟨u, v, huv⟩ : ∃ u v : EtaRing, u * (p : EtaRing) + v * z = 1 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (p : EtaRing) z
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      refine ⟨w * EuclideanDomain.gcdA (p : EtaRing) z, w * EuclideanDomain.gcdB (p : EtaRing) z, ?_⟩
      calc w * EuclideanDomain.gcdA (p : EtaRing) z * (p : EtaRing) +
              w * EuclideanDomain.gcdB (p : EtaRing) z * z
          = w * ((p : EtaRing) * EuclideanDomain.gcdA (p : EtaRing) z +
              z * EuclideanDomain.gcdB (p : EtaRing) z) := by ring
        _ = w * π := by rw [← hbez]
        _ = 1 := by rw [mul_comm, hw]
    have hz_mul : (p : EtaRing) ∣ z * conj z := by
      rw [mul_conj]
      have hnz : normZ z = k ^ 2 - k + 2 := by simp [z, normZ]; ring
      rw [hnz]
      obtain ⟨c, hc⟩ := hk_div
      refine ⟨(c : EtaRing), ?_⟩
      ext <;> simp [hc]
    have hpdvd_cz : (p : EtaRing) ∣ conj z := by
      have h1' : conj z = (u * conj z) * (p : EtaRing) + v * (z * conj z) := by
        calc conj z = 1 * conj z := (one_mul _).symm
          _ = (u * (p : EtaRing) + v * z) * conj z := by rw [huv]
          _ = (u * conj z) * (p : EtaRing) + v * (z * conj z) := by ring
      rw [h1']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hz_mul v)
    obtain ⟨w, hw⟩ := hpdvd_cz
    have hwb := congr_arg EtaRing.b hw
    simp [conj, z] at hwb
    have hpdvd1 : (p : ℤ) ∣ 1 := ⟨w.b, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hpdvd1
    exact hp.not_dvd_one this
  have hnep2 : norm π ≠ p ^ 2 := by
    intro hp2eq
    obtain ⟨q, hq⟩ := hπp
    have hnq : norm q = 1 := by
      have := congr_arg norm hq
      rw [hnorm_p, norm_mul, hp2eq] at this
      have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have huq : IsUnit q := (norm_unit_iff q).mpr hnq
    obtain ⟨qinv, hqinv⟩ := huq.exists_right_inv
    have hpz : (p : EtaRing) ∣ z := by
      obtain ⟨w, hw⟩ := hπz
      refine ⟨qinv * w, ?_⟩
      calc z = π * w := hw
        _ = π * (q * qinv) * w := by rw [hqinv, mul_one]
        _ = (π * q) * (qinv * w) := by ring
        _ = (p : EtaRing) * (qinv * w) := by rw [← hq]
    obtain ⟨w, hw⟩ := hpz
    have hwb := congr_arg EtaRing.b hw
    simp [z] at hwb
    have hpdvd1 : (p : ℤ) ∣ 1 := ⟨-w.b, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hpdvd1
    exact hp.not_dvd_one this
  have hnorm_π : norm π = p := by
    rcases hcases with h | h | h
    · exact absurd h hne1
    · exact h
    · exact absurd h hnep2
  have hnz : π.a ^ 2 + π.a * π.b + 2 * π.b ^ 2 = (p : ℤ) := by
    have := norm_coe π; rw [hnorm_π] at this; exact this.symm
  have hmod2_sq : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := fun t => by
    rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp [sq, Int.mul_emod, h]
  have hb_even : π.b % 2 = 0 := by
    by_contra hodd
    have hb1 : π.b % 2 = 1 := by omega
    have hsum_mod : (π.a ^ 2 + π.a * π.b + 2 * π.b ^ 2) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one π.a with ha0 | ha1
      · simp [Int.add_emod, Int.mul_emod, hmod2_sq, ha0, hb1]
      · simp [Int.add_emod, Int.mul_emod, hmod2_sq, ha1, hb1]
    rw [hnz] at hsum_mod; omega
  set b : ℤ := π.b / 2
  set a : ℤ := π.a + b
  have hπb : π.b = 2 * b := by omega
  have hsq_eq : a ^ 2 + 7 * b ^ 2 = (p : ℤ) := by
    have h1 : a ^ 2 + 7 * b ^ 2 = π.a ^ 2 + π.a * (2 * b) + 2 * (2 * b) ^ 2 := by
      dsimp only [a]; ring
    rw [h1, ← hπb, hnz]
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hsq_eq
    have h7p : (7 : ℤ) ∣ (p : ℤ) := ⟨b ^ 2, by linarith⟩
    have : 7 ∣ p := by exact_mod_cast h7p
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this).symm
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0] at hsq_eq
    have hpsq : (a.natAbs) ^ 2 = p := by
      zify; rw [sq_abs]; linarith
    have : a.natAbs ∣ p := ⟨a.natAbs, by linarith [sq a.natAbs]⟩
    rcases hp.eq_one_or_self_of_dvd _ this with h1 | hself
    · rw [h1] at hpsq; exact hp.ne_one hpsq.symm
    · rw [hself] at hpsq; have := hp.two_le; nlinarith
  have hpar : (a + b) % 2 ≠ 0 := by
    intro hev
    have hsum_mod : (a ^ 2 + 7 * b ^ 2) % 2 = 0 := by
      rw [Int.add_emod, hmod2_sq, Int.mul_emod, hmod2_sq]
      rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1 <;> omega
    rw [hsq_eq] at hsum_mod; omega
  exact ⟨a, b, hsq_eq, ha_ne, hb_ne, hpar⟩

/-- Subring `S = ℤ[η][1/2] ⊂ K = Quad7 ℚ`. -/
def inS (x : K) : Prop := ∃ k : ℕ, ∃ z : EtaRing, (2 : K) ^ k * x = toK z

def S : Subring K where
  carrier := { x | inS x }
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k1, z1, h1⟩ ⟨k2, z2, h2⟩
    refine ⟨k1 + k2, (2 : EtaRing) ^ k2 * z1 + (2 : EtaRing) ^ k1 * z2, ?_⟩
    simp only [map_add, map_mul, map_pow, map_ofNat]
    calc (2 : K) ^ (k1 + k2) * (x + y)
        = (2 : K) ^ k2 * ((2 : K) ^ k1 * x) + (2 : K) ^ k1 * ((2 : K) ^ k2 * y) := by
          rw [pow_add]; ring
      _ = (2 : K) ^ k2 * toK z1 + (2 : K) ^ k1 * toK z2 := by rw [h1, h2]
  mul_mem' := by
    rintro x y ⟨k1, z1, h1⟩ ⟨k2, z2, h2⟩
    refine ⟨k1 + k2, z1 * z2, ?_⟩
    simp only [map_mul]
    calc (2 : K) ^ (k1 + k2) * (x * y)
        = ((2 : K) ^ k1 * x) * ((2 : K) ^ k2 * y) := by rw [pow_add]; ring
      _ = toK z1 * toK z2 := by rw [h1, h2]
  neg_mem' := by
    rintro x ⟨k, z, h⟩
    exact ⟨k, -z, by rw [map_neg, mul_neg, h]⟩

lemma toK_mem_S (z : EtaRing) : toK z ∈ S := ⟨0, z, by simp⟩

lemma half_mem_S : (2 : K)⁻¹ ∈ S := ⟨1, 1, by simp⟩

lemma polyInS_mul {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f * g).coeff i ∈ S := by
  intro i
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hf p.1) (hg p.2)

lemma polyInS_add {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f + g).coeff i ∈ S := fun i => by rw [coeff_add]; exact S.add_mem (hf i) (hg i)

lemma polyInS_sub {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f - g).coeff i ∈ S := fun i => by rw [coeff_sub]; exact S.sub_mem (hf i) (hg i)

lemma polyInS_neg {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∀ i, (-f).coeff i ∈ S := fun i => by rw [coeff_neg]; exact S.neg_mem (hf i)

lemma polyInS_pow {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) (n : ℕ) :
    ∀ i, (f ^ n).coeff i ∈ S := by
  induction n with
  | zero => intro i; rw [pow_zero, coeff_one]; split_ifs <;> simp [S.one_mem, S.zero_mem]
  | succ n ih => rw [pow_succ]; exact polyInS_mul ih hf

/-- Prime divisibility Gauss lemma in `EtaRing[X]`. -/
lemma gauss_prime_eta {ϖ : EtaRing} (hϖ : Prime ϖ) {f g : EtaRing[X]}
    (hf : ∃ i, ¬ ϖ ∣ f.coeff i) (hg : ∃ j, ¬ ϖ ∣ g.coeff j) :
    ∃ k, ¬ ϖ ∣ (f * g).coeff k := by
  classical
  let i₀ := Nat.find hf
  let j₀ := Nat.find hg
  have hi₀ : ¬ ϖ ∣ f.coeff i₀ := Nat.find_spec hf
  have hj₀ : ¬ ϖ ∣ g.coeff j₀ := Nat.find_spec hg
  refine ⟨i₀ + j₀, fun hdvd => ?_⟩
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f.coeff x * g.coeff y)] at hdvd
  have hmem : i₀ ∈ Finset.range (i₀ + j₀ + 1) := Finset.mem_range.mpr (by omega)
  have hrest : ϖ ∣ ∑ x ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀,
      f.coeff x * g.coeff (i₀ + j₀ - x) := by
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_erase, Finset.mem_range] at hx
    by_cases hlt : x < i₀
    · exact dvd_mul_of_dvd_left (by_contra fun h => Nat.find_min hf hlt h) _
    · have hlt2 : i₀ + j₀ - x < j₀ := by omega
      exact dvd_mul_of_dvd_right (by_contra fun h => Nat.find_min hg hlt2 h) _
  have hsplit : ∑ x ∈ Finset.range (i₀ + j₀ + 1), f.coeff x * g.coeff (i₀ + j₀ - x) =
      f.coeff i₀ * g.coeff j₀ +
      ∑ x ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀, f.coeff x * g.coeff (i₀ + j₀ - x) := by
    rw [← Finset.add_sum_erase _ (fun x => f.coeff x * g.coeff (i₀ + j₀ - x)) hmem,
      Nat.add_sub_cancel_left]
  rw [hsplit] at hdvd
  have hprod : ϖ ∣ f.coeff i₀ * g.coeff j₀ := (dvd_add_left hrest).mp hdvd
  rcases hϖ.dvd_or_dvd hprod with h1 | h2
  · exact hi₀ h1
  · exact hj₀ h2

/-- Any element `x : K` can be written as `toK z / (n : K)` with `n : ℕ`, `n ≠ 0`. -/
lemma exists_den_K (x : K) : ∃ n : ℕ, n ≠ 0 ∧ ∃ z : EtaRing, (n : K) * x = toK z := by
  let d := 2 * x.re.den * x.im.den
  have hd : d ≠ 0 := by positivity
  have hre : (d : ℚ) * x.re = (2 * x.im.den : ℤ) * x.re.num := by
    have h1 := x.re.mul_den_eq_num
    push_cast [d]
    calc (2 : ℚ) * (x.re.den : ℚ) * (x.im.den : ℚ) * x.re
        = 2 * (x.im.den : ℚ) * (x.re * (x.re.den : ℚ)) := by ring
      _ = 2 * (x.im.den : ℚ) * (x.re.num : ℚ) := by rw [h1]
  have him : (d : ℚ) * x.im = (2 * x.re.den : ℤ) * x.im.num := by
    have h1 := x.im.mul_den_eq_num
    push_cast [d]
    calc (2 : ℚ) * (x.re.den : ℚ) * (x.im.den : ℚ) * x.im
        = 2 * (x.re.den : ℚ) * (x.im * (x.im.den : ℚ)) := by ring
      _ = 2 * (x.re.den : ℚ) * (x.im.num : ℚ) := by rw [h1]
  set bZ : ℤ := 2 * (2 * x.re.den : ℤ) * x.im.num
  set aZ : ℤ := (2 * x.im.den : ℤ) * x.re.num - (2 * x.re.den : ℤ) * x.im.num
  refine ⟨d, hd, ⟨aZ, bZ⟩, ?_⟩
  ext
  · simp only [Quad7.mul_re, Quad7.natCast_re, Quad7.natCast_im, zero_mul, mul_zero, sub_zero,
      toK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hre]; push_cast [aZ, bZ]; ring
  · simp only [Quad7.mul_im, Quad7.natCast_re, Quad7.natCast_im, zero_mul, add_zero,
      toK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [him]; push_cast [bZ]; ring

/-- Any nonzero polynomial `f : K[X]` can be written as `C (toK c) * f = C (toK d) * fP.map toK`
    with `fP : EtaRing[X]` primitive and `c, d : EtaRing` nonzero and coprime. -/
lemma exists_primitive_eta (f : K[X]) (hf : f ≠ 0) :
    ∃ (c d : EtaRing) (fP : EtaRing[X]), c ≠ 0 ∧ d ≠ 0 ∧
      (∀ ϖ : EtaRing, Prime ϖ → ¬ (ϖ ∣ c ∧ ϖ ∣ d)) ∧
      (∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ fP.coeff i) ∧
      C (toK c) * f = C (toK d) * fP.map toK := by
  classical
  have hclear : ∃ (n : ℕ) (f₀ : EtaRing[X]), n ≠ 0 ∧ C (n : K) * f = f₀.map toK := by
    choose nf hnf_ne zf hzf using fun i => exists_den_K (f.coeff i)
    let N : ℕ := ∏ i ∈ Finset.range (f.natDegree + 1), nf i
    have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnf_ne i
    have hN_dvd : ∀ i ∈ Finset.range (f.natDegree + 1), nf i ∣ N := fun i hi =>
      Finset.dvd_prod_of_mem nf hi
    let f₀ : EtaRing[X] := ∑ i ∈ Finset.range (f.natDegree + 1),
      C (((N / nf i : ℕ) : EtaRing) * zf i) * X ^ i
    refine ⟨N, f₀, hN_ne, ?_⟩
    refine Polynomial.ext fun i => ?_
    rw [coeff_C_mul, Polynomial.coeff_map]
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · have hmul : (N / nf i) * nf i = N := Nat.div_mul_cancel (hN_dvd i hi)
      have hf₀i : f₀.coeff i = ((N / nf i : ℕ) : EtaRing) * zf i := by
        simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_pos hi]
      rw [hf₀i, map_mul, map_natCast, ← hzf i, ← mul_assoc, ← Nat.cast_mul, hmul]
    · have hf0 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi; omega)
      have hf₀i : f₀.coeff i = 0 := by
        simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_neg hi]
      simp [hf0, hf₀i]
  obtain ⟨n, f₀, hn_ne, hf₀⟩ := hclear
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hf₀
    have hnK : (n : K) ≠ 0 := fun h => hn_ne (by
      have := congr_arg Quad7.re h
      simp only [Quad7.natCast_re, Quad7.zero_re] at this
      exact_mod_cast this)
    exact hf ((mul_eq_zero.mp hf₀).resolve_left (C_ne_zero.mpr hnK))
  have hprim : ∀ (M : ℕ) (g : EtaRing[X]), g ≠ 0 →
      (∑ i ∈ g.support, norm (g.coeff i)) = M →
      ∃ (d : EtaRing) (fP : EtaRing[X]), d ≠ 0 ∧
        (∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ fP.coeff i) ∧
        g = C d * fP := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro g hg hM
      by_cases hall : ∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ g.coeff i
      · exact ⟨1, g, one_ne_zero, hall, by simp⟩
      · push Not at hall
        obtain ⟨ϖ, hϖ, hϖg⟩ := hall
        have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
        have hϖ_norm : 2 ≤ norm ϖ := by
          have hpos := norm_pos hϖ_ne
          have hne1 : norm ϖ ≠ 1 := fun h1 => hϖ.not_isUnit ((norm_unit_iff ϖ).mpr h1)
          omega
        choose q hq using hϖg
        let g₁ : EtaRing[X] := ∑ i ∈ g.support, C (q i) * X ^ i
        have hg_eq : g = C ϖ * g₁ := by
          refine Polynomial.ext fun i => ?_
          rw [coeff_C_mul, finsetSum_coeff]
          simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq g.support i]
          by_cases hi : i ∈ g.support
          · rw [if_pos hi, hq i]
          · rw [if_neg hi, mul_zero]; exact Polynomial.notMem_support_iff.mp hi
        have hg₁_ne : g₁ ≠ 0 := fun h0 => hg (by rw [hg_eq, h0, mul_zero])
        have hsup : g₁.support = g.support := by
          ext i
          simp only [Polynomial.mem_support_iff, hg_eq, coeff_C_mul]
          constructor
          · intro h1 h2; exact h1 ((mul_eq_zero.mp h2).resolve_left hϖ_ne)
          · intro h1 h2; exact h1 (by rw [h2, mul_zero])
        have hsum_eq : ∑ i ∈ g.support, norm (g.coeff i) =
            norm ϖ * ∑ i ∈ g₁.support, norm (g₁.coeff i) := by
          rw [hsup, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_eq, coeff_C_mul, norm_mul]
        have hsum_pos : 0 < ∑ i ∈ g₁.support, norm (g₁.coeff i) := by
          obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hg₁_ne
          have hpos := norm_pos (Polynomial.mem_support_iff.mp hi)
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, hpos⟩
        have hlt : ∑ i ∈ g₁.support, norm (g₁.coeff i) < M := by
          rw [← hM, hsum_eq]; nlinarith
        obtain ⟨d₁, fP, hd₁, hpfP, hg₁_eq⟩ := ih _ hlt g₁ hg₁_ne rfl
        refine ⟨ϖ * d₁, fP, mul_ne_zero hϖ_ne hd₁, hpfP, ?_⟩
        rw [hg_eq, hg₁_eq, map_mul, mul_assoc]
  obtain ⟨d₀, fP, hd₀_ne, hpfP, hf₀_eq⟩ := hprim _ f₀ hf₀_ne rfl
  let c₀ : EtaRing := (n : EtaRing)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h; have := congr_arg EtaRing.a h; simp [c₀] at this; exact hn_ne this
  let g : EtaRing := EuclideanDomain.gcd c₀ d₀
  have hg_ne : g ≠ 0 := fun hg0 => hc₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  obtain ⟨c, hc_eq⟩ := EuclideanDomain.gcd_dvd_left c₀ d₀
  obtain ⟨d, hd_eq⟩ := EuclideanDomain.gcd_dvd_right c₀ d₀
  have hc_ne : c ≠ 0 := fun h => hc₀_ne (by rw [hc_eq, h, mul_zero])
  have hd_ne : d ≠ 0 := fun h => hd₀_ne (by rw [hd_eq, h, mul_zero])
  have hcop : ∀ ϖ : EtaRing, Prime ϖ → ¬ (ϖ ∣ c ∧ ϖ ∣ d) := by
    intro ϖ hϖ ⟨h1, h2⟩
    have hgdvd : g * ϖ ∣ g := by
      have hdvd1 : g * ϖ ∣ c₀ := by rw [hc_eq]; exact mul_dvd_mul_left g h1
      have hdvd2 : g * ϖ ∣ d₀ := by rw [hd_eq]; exact mul_dvd_mul_left g h2
      exact EuclideanDomain.dvd_gcd hdvd1 hdvd2
    obtain ⟨w, hw⟩ := hgdvd
    have h1eq : ϖ * w = 1 := mul_left_cancel₀ hg_ne (by linear_combination -hw)
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨w, h1eq.symm⟩)
  have hfin : C (toK c) * f = C (toK d) * fP.map toK := by
    have h1 : C (toK g) * (C (toK c) * f) = C (toK g) * (C (toK d) * fP.map toK) := by
      calc C (toK g) * (C (toK c) * f)
          = C (toK c₀) * f := by rw [← mul_assoc, ← map_mul, ← map_mul, ← hc_eq]
        _ = f₀.map toK := by simpa [c₀] using hf₀
        _ = C (toK d₀) * fP.map toK := by rw [hf₀_eq, Polynomial.map_mul, Polynomial.map_C]
        _ = C (toK g) * (C (toK d) * fP.map toK) := by
          rw [← mul_assoc, ← map_mul, ← map_mul, ← hd_eq]
    have hgK : C (toK g) ≠ 0 := C_ne_zero.mpr (fun h => hg_ne (toK_injective (by simpa using h)))
    exact mul_left_cancel₀ hgK h1
  exact ⟨c, d, fP, hc_ne, hd_ne, hcop, hpfP, hfin⟩

/-- If every prime factor of nonzero `z : EtaRing` divides `2`, then `z ∣ 2 ^ m` for some `m`. -/
lemma dvd_two_pow_of_prime_dvd_two (z : EtaRing) (hz : z ≠ 0)
    (h2 : ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ z → ϖ ∣ 2) :
    ∃ m : ℕ, z ∣ (2 : EtaRing) ^ m := by
  suffices ∀ (M : ℕ) (x : EtaRing), norm x = M → x ≠ 0 →
      (∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ x → ϖ ∣ 2) → ∃ m : ℕ, x ∣ (2 : EtaRing) ^ m from
    this (norm z) z rfl hz h2
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro x hM hx hx2
    by_cases hu : IsUnit x
    · exact ⟨0, by rw [pow_zero]; exact hu.dvd⟩
    · have hex : ∃ n : ℕ, 1 < n ∧ ∃ y : EtaRing, y ∣ x ∧ norm y = n := by
        refine ⟨norm x, ?_, x, dvd_refl x, rfl⟩
        have hpos := norm_pos hx
        have hne1 : norm x ≠ 1 := fun h1 => hu ((norm_unit_iff x).mpr h1)
        omega
      classical
      let n₀ := Nat.find hex
      have hn₀_spec := Nat.find_spec hex
      obtain ⟨ϖ, hϖx, hϖn⟩ := hn₀_spec.2
      have hϖ_ne : ϖ ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ hϖx))
      have hϖ_notu : ¬ IsUnit ϖ := fun h => by
        have := (norm_unit_iff ϖ).mp h; omega
      have hϖ_irr : Irreducible ϖ := by
        refine ⟨hϖ_notu, fun a b hab => ?_⟩
        by_contra hneither
        push Not at hneither
        have ha_ne : a ≠ 0 := fun h0 => hϖ_ne (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 => hϖ_ne (by rw [hab, h0, mul_zero])
        have ha_gt : 1 < norm a := by
          have := norm_pos ha_ne
          have h1 : norm a ≠ 1 := fun h => hneither.1 ((norm_unit_iff a).mpr h)
          omega
        have hb_gt : 1 < norm b := by
          have := norm_pos hb_ne
          have h1 : norm b ≠ 1 := fun h => hneither.2 ((norm_unit_iff b).mpr h)
          omega
        have hmul_n : norm a * norm b = n₀ := by rw [← norm_mul, ← hab, hϖn]
        have ha_lt : norm a < n₀ := by nlinarith
        have hmin := Nat.find_min hex ha_lt
        exact hmin ⟨ha_gt, a, dvd_trans ⟨b, hab⟩ hϖx, rfl⟩
      have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ_irr
      have hϖ2 : ϖ ∣ 2 := hx2 ϖ hϖ_prime hϖx
      obtain ⟨y, hy⟩ := hϖx
      have hy_ne : y ≠ 0 := fun h0 => hx (by rw [hy, h0, mul_zero])
      have hy_lt : norm y < M := by
        rw [← hM, hy, norm_mul, hϖn]
        have := norm_pos hy_ne
        have := hn₀_spec.1
        nlinarith
      obtain ⟨m, hm⟩ := ih (norm y) hy_lt y rfl hy_ne (fun q hq hqy =>
        hx2 q hq (dvd_trans hqy ⟨ϖ, by rw [hy, mul_comm]⟩))
      refine ⟨m + 1, ?_⟩
      rw [hy, pow_succ']
      exact mul_dvd_mul hϖ2 hm

/-- Clear powers of `2` from a polynomial in `S[X]`. -/
lemma poly_inS_clear_two {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∃ (k : ℕ) (f₀ : EtaRing[X]), C ((2 : K) ^ k) * f = f₀.map toK := by
  classical
  choose kf zf hzf using fun i => hf i
  let Kmax : ℕ := (Finset.range (f.natDegree + 1)).sup kf
  have hle : ∀ i ∈ Finset.range (f.natDegree + 1), kf i ≤ Kmax := fun i hi =>
    Finset.le_sup hi
  let f₀ : EtaRing[X] := ∑ i ∈ Finset.range (f.natDegree + 1),
    C ((2 : EtaRing) ^ (Kmax - kf i) * zf i) * X ^ i
  refine ⟨Kmax, f₀, ?_⟩
  refine Polynomial.ext fun i => ?_
  rw [coeff_C_mul, Polynomial.coeff_map]
  by_cases hi : i ∈ Finset.range (f.natDegree + 1)
  · have hf₀i : f₀.coeff i = (2 : EtaRing) ^ (Kmax - kf i) * zf i := by
      simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_pos hi]
    rw [hf₀i, map_mul, map_pow, map_ofNat, ← hzf i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hle i hi)]
  · have hf0 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi; omega)
    have hf₀i : f₀.coeff i = 0 := by
      simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_neg hi]
    simp [hf0, hf₀i]

/-- Gauss's Lemma for `S[X]` (factorization): if `A * B ∈ S[X]` and `A(0) = B(0) = 1`,
    then `A ∈ S[X]` and `B ∈ S[X]`. -/
lemma gauss_mul_inS {A B : K[X]} (hAB : ∀ i, (A * B).coeff i ∈ S)
    (hA0 : A.eval 0 = 1) (hB0 : B.eval 0 = 1) :
    (∀ i, A.coeff i ∈ S) ∧ (∀ i, B.coeff i ∈ S) := by
  have hAne : A ≠ 0 := fun h => by rw [h, eval_zero] at hA0; exact zero_ne_one hA0
  have hBne : B ≠ 0 := fun h => by rw [h, eval_zero] at hB0; exact zero_ne_one hB0
  obtain ⟨cA, dA, AP, hcA, hdA, _, hAP_prim, hAP_eq⟩ := exists_primitive_eta A hAne
  obtain ⟨cB, dB, BP, hcB, hdB, _, hBP_prim, hBP_eq⟩ := exists_primitive_eta B hBne
  have hcA_eq : cA = dA * AP.coeff 0 := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hAP_eq
    rw [coeff_C_mul, coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hA0, mul_one] at h0
    exact toK_injective (by simpa [map_mul] using h0)
  have hcB_eq : cB = dB * BP.coeff 0 := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hBP_eq
    rw [coeff_C_mul, coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hB0, mul_one] at h0
    exact toK_injective (by simpa [map_mul] using h0)
  have hAP0_ne : AP.coeff 0 ≠ 0 := fun h0 => hcA (by rw [hcA_eq, h0, mul_zero])
  have hBP0_ne : BP.coeff 0 ≠ 0 := fun h0 => hcB (by rw [hcB_eq, h0, mul_zero])
  have hA_clean : C (toK (AP.coeff 0)) * A = AP.map toK := by
    have hdAK : C (toK dA) ≠ 0 := C_ne_zero.mpr (fun h => hdA (toK_injective (by simpa using h)))
    apply mul_left_cancel₀ hdAK
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hcA_eq, hAP_eq]
  have hB_clean : C (toK (BP.coeff 0)) * B = BP.map toK := by
    have hdBK : C (toK dB) ≠ 0 := C_ne_zero.mpr (fun h => hdB (toK_injective (by simpa using h)))
    apply mul_left_cancel₀ hdBK
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hcB_eq, hBP_eq]
  obtain ⟨k, F, hF⟩ := poly_inS_clear_two hAB
  have hEq_eta : C (AP.coeff 0 * BP.coeff 0) * F = C ((2 : EtaRing) ^ k) * (AP * BP) := by
    have hmap : (C (AP.coeff 0 * BP.coeff 0) * F).map toK =
        (C ((2 : EtaRing) ^ k) * (AP * BP)).map toK := by
      have hC1 : (C (AP.coeff 0 * BP.coeff 0)).map toK =
          C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) := by
        rw [Polynomial.map_C, map_mul, map_mul]
      have hC2 : (C ((2 : EtaRing) ^ k)).map toK = C ((2 : K) ^ k) := by
        rw [Polynomial.map_C, map_pow, map_ofNat]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hC1, hC2]
      calc C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) * F.map toK
          = C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) * (C ((2 : K) ^ k) * (A * B)) := by rw [hF]
        _ = C ((2 : K) ^ k) * ((C (toK (AP.coeff 0)) * A) * (C (toK (BP.coeff 0)) * B)) := by ring
        _ = C ((2 : K) ^ k) * (AP.map toK * BP.map toK) := by rw [hA_clean, hB_clean]
    refine Polynomial.ext fun i => toK_injective ?_
    have := congr_arg (fun p : K[X] => p.coeff i) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
    exact this
  have h2_prime_dvd : ∀ z : EtaRing, z = AP.coeff 0 ∨ z = BP.coeff 0 →
      ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ z → ϖ ∣ 2 := by
    intro z hz ϖ hϖ hϖz
    by_contra hnot2
    have hϖ_prod : ϖ ∣ AP.coeff 0 * BP.coeff 0 := by
      rcases hz with rfl | rfl
      · exact dvd_mul_of_dvd_left hϖz _
      · exact dvd_mul_of_dvd_right hϖz _
    obtain ⟨j, hj⟩ := gauss_prime_eta hϖ (hAP_prim ϖ hϖ) (hBP_prim ϖ hϖ)
    have hcoeff := congr_arg (fun p : EtaRing[X] => p.coeff j) hEq_eta
    simp only [coeff_C_mul] at hcoeff
    have hϖ_rhs : ϖ ∣ (2 : EtaRing) ^ k * (AP * BP).coeff j := by
      rw [← hcoeff]; exact dvd_mul_of_dvd_left hϖ_prod _
    rcases hϖ.dvd_or_dvd hϖ_rhs with h2k | hprod
    · exact hnot2 (hϖ.dvd_of_dvd_pow h2k)
    · exact hj hprod
  obtain ⟨mA, uA, huA⟩ := dvd_two_pow_of_prime_dvd_two (AP.coeff 0) hAP0_ne
    (h2_prime_dvd _ (Or.inl rfl))
  obtain ⟨mB, uB, huB⟩ := dvd_two_pow_of_prime_dvd_two (BP.coeff 0) hBP0_ne
    (h2_prime_dvd _ (Or.inr rfl))
  constructor
  · intro i
    refine ⟨mA, uA * AP.coeff i, ?_⟩
    have h1 := congr_arg (fun p : K[X] => p.coeff i) hA_clean
    simp only [coeff_C_mul, Polynomial.coeff_map] at h1
    rw [map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm uA, ← huA, map_pow, map_ofNat]
  · intro i
    refine ⟨mB, uB * BP.coeff i, ?_⟩
    have h1 := congr_arg (fun p : K[X] => p.coeff i) hB_clean
    simp only [coeff_C_mul, Polynomial.coeff_map] at h1
    rw [map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm uB, ← huB, map_pow, map_ofNat]

/-- Gauss's Lemma for `S[X]` (division): if `A * B ∈ S[X]`, `B ∈ S[X]`, and `B(0) = 1`,
    then `A ∈ S[X]`. -/
lemma gauss_div_inS {A B : K[X]} (hAB : ∀ i, (A * B).coeff i ∈ S)
    (hB : ∀ i, B.coeff i ∈ S) (hB0 : B.eval 0 = 1) :
    ∀ i, A.coeff i ∈ S := by
  by_cases hA0 : A = 0
  · intro i; rw [hA0, coeff_zero]; exact S.zero_mem
  obtain ⟨c, d, AP, hc, hd, hcop, hAP_prim, hAP_eq⟩ := exists_primitive_eta A hA0
  obtain ⟨kB, BP, hBP⟩ := poly_inS_clear_two hB
  obtain ⟨kF, F, hF⟩ := poly_inS_clear_two hAB
  have hBP0 : BP.coeff 0 = (2 : EtaRing) ^ kB := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hBP
    rw [coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hB0, mul_one] at h0
    exact toK_injective (by simpa [map_pow, map_ofNat] using h0.symm)
  have hEq_eta : C (c * (2 : EtaRing) ^ kB) * F = C (d * (2 : EtaRing) ^ kF) * (AP * BP) := by
    have hmap : (C (c * (2 : EtaRing) ^ kB) * F).map toK =
        (C (d * (2 : EtaRing) ^ kF) * (AP * BP)).map toK := by
      have hC1 : (C (c * (2 : EtaRing) ^ kB)).map toK = C (toK c) * C ((2 : K) ^ kB) := by
        rw [Polynomial.map_C, map_mul, map_pow, map_ofNat, map_mul]
      have hC2 : (C (d * (2 : EtaRing) ^ kF)).map toK = C (toK d) * C ((2 : K) ^ kF) := by
        rw [Polynomial.map_C, map_mul, map_pow, map_ofNat, map_mul]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hC1, hC2]
      calc C (toK c) * C ((2 : K) ^ kB) * F.map toK
          = C (toK c) * C ((2 : K) ^ kB) * (C ((2 : K) ^ kF) * (A * B)) := by rw [hF]
        _ = C ((2 : K) ^ kF) * ((C (toK c) * A) * (C ((2 : K) ^ kB) * B)) := by ring
        _ = C ((2 : K) ^ kF) * ((C (toK d) * AP.map toK) * BP.map toK) := by rw [hAP_eq, hBP]
        _ = C (toK d) * C ((2 : K) ^ kF) * (AP.map toK * BP.map toK) := by ring
    refine Polynomial.ext fun i => toK_injective ?_
    have := congr_arg (fun p : K[X] => p.coeff i) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
    exact this
  have hc2 : ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ c → ϖ ∣ 2 := by
    intro ϖ hϖ hϖc
    by_contra hnot2
    have hϖBP : ∃ j, ¬ ϖ ∣ BP.coeff j := ⟨0, fun h => by
      rw [hBP0] at h; exact hnot2 (hϖ.dvd_of_dvd_pow h)⟩
    obtain ⟨j, hj⟩ := gauss_prime_eta hϖ (hAP_prim ϖ hϖ) hϖBP
    have hcoeff := congr_arg (fun p : EtaRing[X] => p.coeff j) hEq_eta
    simp only [coeff_C_mul] at hcoeff
    have hϖ_rhs : ϖ ∣ d * (2 : EtaRing) ^ kF * (AP * BP).coeff j := by
      rw [← hcoeff]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hϖc _) _
    rcases hϖ.dvd_or_dvd hϖ_rhs with hd2 | hprod
    · rcases hϖ.dvd_or_dvd hd2 with hϖd | h2k
      · exact hcop ϖ hϖ ⟨hϖc, hϖd⟩
      · exact hnot2 (hϖ.dvd_of_dvd_pow h2k)
    · exact hj hprod
  obtain ⟨m, u, hu⟩ := dvd_two_pow_of_prime_dvd_two c hc hc2
  intro i
  refine ⟨m, u * (d * AP.coeff i), ?_⟩
  have h1 := congr_arg (fun p : K[X] => p.coeff i) hAP_eq
  simp only [coeff_C_mul, Polynomial.coeff_map] at h1
  rw [map_mul, map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm u, ← hu, map_pow, map_ofNat]

/-- Ring homomorphism `ℤ[η] →+* R` for any `CommRing R` with `2 * inv2 = 1` and `s₀ ^ 2 = -7`. -/
noncomputable def evalEta {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) : EtaRing →+* R where
  toFun z := (z.a : R) + (z.b : R) * ((1 + s₀) * inv2)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_a, mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h4 : (4 : R) * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2
    have hη : ((1 + s₀) * inv2) ^ 2 = (1 + s₀) * inv2 - 2 := by
      linear_combination inv2 ^ 2 * hs + (1 + s₀) * inv2 * h2 - 2 * h4
    linear_combination (x.b : R) * (y.b : R) * hη.symm

lemma evalEta_two {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalEta inv2 s₀ h2 hs 2 = 2 := by
  change ((2 : EtaRing).a : R) + ((2 : EtaRing).b : R) * ((1 + s₀) * inv2) = 2
  simp

noncomputable def evalSFun {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) (x : S) : R :=
  let h : inS (x : K) := x.2
  inv2 ^ (Classical.choose h) * evalEta inv2 s₀ h2 hs (Classical.choose (Classical.choose_spec h))

lemma evalSFun_spec {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    (x : S) (k : ℕ) (z : EtaRing) (hz : (2 : K) ^ k * (x : K) = toK z) :
    evalSFun inv2 s₀ h2 hs x = inv2 ^ k * evalEta inv2 s₀ h2 hs z := by
  unfold evalSFun
  set h : inS (x : K) := x.2
  set kx := Classical.choose h
  set zx := Classical.choose (Classical.choose_spec h)
  have hx : (2 : K) ^ kx * (x : K) = toK zx := Classical.choose_spec (Classical.choose_spec h)
  have hrel : (2 : EtaRing) ^ k * zx = (2 : EtaRing) ^ kx * z := by
    apply toK_injective
    simp only [map_mul, map_pow, map_ofNat, ← hx, ← hz]; ring
  have hrelR := congr_arg (evalEta inv2 s₀ h2 hs) hrel
  simp only [map_mul, map_pow, evalEta_two] at hrelR
  have hc : ∀ n : ℕ, inv2 ^ n * (2 : R) ^ n = 1 := fun n => by
    rw [← mul_pow, mul_comm inv2, h2, one_pow]
  calc inv2 ^ kx * evalEta inv2 s₀ h2 hs zx
      = inv2 ^ kx * (inv2 ^ k * (2 : R) ^ k) * evalEta inv2 s₀ h2 hs zx := by rw [hc, mul_one]
    _ = inv2 ^ kx * inv2 ^ k * ((2 : R) ^ k * evalEta inv2 s₀ h2 hs zx) := by ring
    _ = inv2 ^ kx * inv2 ^ k * ((2 : R) ^ kx * evalEta inv2 s₀ h2 hs z) := by rw [hrelR]
    _ = (inv2 ^ kx * (2 : R) ^ kx) * (inv2 ^ k * evalEta inv2 s₀ h2 hs z) := by ring
    _ = inv2 ^ k * evalEta inv2 s₀ h2 hs z := by rw [hc, one_mul]

noncomputable def evalS {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) : S →+* R where
  toFun := evalSFun inv2 s₀ h2 hs
  map_one' := by
    rw [evalSFun_spec inv2 s₀ h2 hs 1 0 1 (by simp)]
    simp
  map_zero' := by
    rw [evalSFun_spec inv2 s₀ h2 hs 0 0 0 (by simp)]
    simp
  map_add' x y := by
    obtain ⟨kx, zx, hx⟩ := x.2
    obtain ⟨ky, zy, hy⟩ := y.2
    have hxy : (2 : K) ^ (kx + ky) * ((x + y : S) : K) =
        toK ((2 : EtaRing) ^ ky * zx + (2 : EtaRing) ^ kx * zy) := by
      simp only [Subring.coe_add, map_add, map_mul, map_pow, map_ofNat]
      calc (2 : K) ^ (kx + ky) * ((x : K) + (y : K))
          = (2 : K) ^ ky * ((2 : K) ^ kx * (x : K)) + (2 : K) ^ kx * ((2 : K) ^ ky * (y : K)) := by
            rw [pow_add]; ring
        _ = (2 : K) ^ ky * toK zx + (2 : K) ^ kx * toK zy := by rw [hx, hy]
    rw [evalSFun_spec inv2 s₀ h2 hs (x + y) (kx + ky) _ hxy,
      evalSFun_spec inv2 s₀ h2 hs x kx zx hx,
      evalSFun_spec inv2 s₀ h2 hs y ky zy hy]
    simp only [map_add, map_mul, map_pow, evalEta_two]
    have hc : ∀ n : ℕ, inv2 ^ n * (2 : R) ^ n = 1 := fun n => by
      rw [← mul_pow, mul_comm inv2, h2, one_pow]
    calc inv2 ^ (kx + ky) * ((2 : R) ^ ky * evalEta inv2 s₀ h2 hs zx +
            (2 : R) ^ kx * evalEta inv2 s₀ h2 hs zy)
        = (inv2 ^ ky * (2 : R) ^ ky) * (inv2 ^ kx * evalEta inv2 s₀ h2 hs zx) +
          (inv2 ^ kx * (2 : R) ^ kx) * (inv2 ^ ky * evalEta inv2 s₀ h2 hs zy) := by
          rw [pow_add]; ring
      _ = inv2 ^ kx * evalEta inv2 s₀ h2 hs zx + inv2 ^ ky * evalEta inv2 s₀ h2 hs zy := by
          rw [hc, hc, one_mul, one_mul]
  map_mul' x y := by
    obtain ⟨kx, zx, hx⟩ := x.2
    obtain ⟨ky, zy, hy⟩ := y.2
    have hxy : (2 : K) ^ (kx + ky) * ((x * y : S) : K) = toK (zx * zy) := by
      simp only [Subring.coe_mul, map_mul]
      calc (2 : K) ^ (kx + ky) * ((x : K) * (y : K))
          = ((2 : K) ^ kx * (x : K)) * ((2 : K) ^ ky * (y : K)) := by rw [pow_add]; ring
        _ = toK zx * toK zy := by rw [hx, hy]
    rw [evalSFun_spec inv2 s₀ h2 hs (x * y) (kx + ky) _ hxy,
      evalSFun_spec inv2 s₀ h2 hs x kx zx hx,
      evalSFun_spec inv2 s₀ h2 hs y ky zy hy, map_mul, pow_add]
    ring

lemma evalS_spec {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    (x : S) (k : ℕ) (z : EtaRing) (hz : (2 : K) ^ k * (x : K) = toK z) :
    evalS inv2 s₀ h2 hs x = inv2 ^ k * evalEta inv2 s₀ h2 hs z :=
  evalSFun_spec inv2 s₀ h2 hs x k z hz

lemma evalS_s {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨Quad7.s, ⟨0, ⟨-1, 2⟩, by ext <;> simp [toK]⟩⟩ = s₀ := by
  rw [evalS_spec inv2 s₀ h2 hs _ 0 ⟨-1, 2⟩ (by ext <;> simp [toK])]
  simp only [pow_zero, one_mul, evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  linear_combination (1 + s₀) * h2

end EtaRing

/- ### Module 2: Constants, Legendre Generating Function, and Formal Jacobi ODE -/

section Module2

open EtaRing

/-- `x₁ = (15 + 3s)/16 ∈ K`. -/
def x1K : K := ⟨15 / 16, 3 / 16⟩

/-- `u₁ = (1 - 3s)/32 ∈ K`, so `x₁ = 1 - 2 u₁`. -/
def u1K : K := ⟨1 / 32, -3 / 32⟩

lemma x1K_eq : x1K = 1 - 2 * u1K := by
  ext <;> norm_num [x1K, u1K]

lemma x1K_mem_S : x1K ∈ S :=
  ⟨4, ⟨12, 6⟩, by ext <;> norm_num [x1K, toK]⟩

lemma u1K_mem_S : u1K ∈ S :=
  ⟨5, ⟨4, -6⟩, by ext <;> norm_num [u1K, toK]⟩

lemma evalS_u1K {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨u1K, u1K_mem_S⟩ = (1 - 3 * s₀) * inv2 ^ 5 := by
  rw [evalS_spec inv2 s₀ h2 hs _ 5 ⟨4, -6⟩ (by ext <;> norm_num [u1K, toK])]
  simp only [evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_ofNat, Int.cast_neg]
  linear_combination -3 * (1 + s₀) * inv2 ^ 5 * h2

lemma evalS_x1K {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨x1K, x1K_mem_S⟩ = 1 - 2 * ((1 - 3 * s₀) * inv2 ^ 5) := by
  have hx : (⟨x1K, x1K_mem_S⟩ : S) = 1 - 2 * ⟨u1K, u1K_mem_S⟩ := by
    apply Subtype.ext
    change x1K = 1 - 2 * u1K
    exact x1K_eq
  rw [hx, map_sub, map_one, map_mul, map_ofNat, evalS_u1K]

/-- The Jacobi quartic polynomial `P(t) = 1 - 2 x₁ t² + t⁴ ∈ K[X]`. -/
noncomputable def P_K : K[X] := 1 - C (2 * x1K) * X ^ 2 + X ^ 4

lemma P_K_inS (i : ℕ) : P_K.coeff i ∈ S := by
  have h2S : (2 : K) ∈ S := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    exact S.add_mem S.one_mem S.one_mem
  have h2x : 2 * x1K ∈ S := S.mul_mem h2S x1K_mem_S
  simp only [P_K, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  refine S.add_mem (S.sub_mem ?_ (S.mul_mem h2x ?_)) ?_
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]

lemma P_K_eval_zero : P_K.eval 0 = 1 := by
  simp [P_K]

lemma P_K_natDegree : P_K.natDegree = 4 := by
  have h1 : (1 - C (2 * x1K) * X ^ 2 : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · simp
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  rw [P_K, natDegree_add_eq_right_of_natDegree_lt h1, natDegree_X_pow]

lemma P_K_coeff_four : P_K.coeff 4 = 1 := by
  simp only [P_K, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  norm_num

/- #### Lightweight formal derivative on `PowerSeries R` -/

lemma ps_coeff_mul_eq {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

noncomputable def psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f

@[simp] lemma coeff_psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

lemma psDeriv_zero {R : Type*} [CommRing R] : psDeriv (0 : PowerSeries R) = 0 := by
  refine PowerSeries.ext fun n => ?_; simp

lemma psDeriv_C {R : Type*} [CommRing R] (c : R) : psDeriv (PowerSeries.C c) = 0 := by
  refine PowerSeries.ext fun n => ?_; simp

lemma psDeriv_one {R : Type*} [CommRing R] : psDeriv (1 : PowerSeries R) = 0 := by
  rw [← map_one PowerSeries.C]; exact psDeriv_C 1

lemma psDeriv_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  refine PowerSeries.ext fun n => ?_; simp [mul_add]

lemma psDeriv_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    psDeriv (-f) = -psDeriv f := by
  refine PowerSeries.ext fun n => ?_; simp

lemma psDeriv_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  refine PowerSeries.ext fun n => ?_; simp [mul_sub]

lemma psDeriv_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_psDeriv, map_add, ps_coeff_mul_eq, ps_coeff_mul_eq, ps_coeff_mul_eq, Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : R) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) =
      (k : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
      PowerSeries.coeff k f * (((n + 1 - k : ℕ) : R) * PowerSeries.coeff (n + 1 - k) g) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hadd : (k : R) + ((n + 1 - k : ℕ) : R) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : k ≤ n + 1)]
    rw [← hadd]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff_psDeriv, Nat.succ_sub_succ]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub, coeff_psDeriv]

lemma psDeriv_C_mul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psDeriv (PowerSeries.C c * f) = PowerSeries.C c * psDeriv f := by
  rw [psDeriv_mul, psDeriv_C, zero_mul, zero_add]

lemma psDeriv_pow {R : Type*} [CommRing R] (f : PowerSeries R) :
    ∀ k : ℕ, psDeriv (f ^ k) = PowerSeries.C (k : R) * f ^ (k - 1) * psDeriv f
  | 0 => by simp [psDeriv_one]
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, psDeriv_mul, psDeriv_pow f (k + 1)]
    have h1 : (k + 2 - 1 : ℕ) = k + 1 := by omega
    have h2 : (k + 1 - 1 : ℕ) = k := by omega
    rw [h1, h2]
    have hC : PowerSeries.C ((k + 2 : ℕ) : R) = PowerSeries.C ((k + 1 : ℕ) : R) + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      congr 1; push_cast; ring
    rw [hC, pow_succ]
    ring

lemma ps_rescale_C {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  refine PowerSeries.ext fun n => ?_
  cases n <;> simp

lemma ps_constantCoeff_rescale {R : Type*} [CommRing R] (a : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp

lemma psDeriv_rescale {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psDeriv (PowerSeries.rescale c f) = PowerSeries.C c * PowerSeries.rescale c (psDeriv f) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_psDeriv, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, pow_succ']
  ring

lemma psDeriv_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (f : PowerSeries R)
    (hd : psDeriv f = 0) : f = PowerSeries.C (PowerSeries.coeff 0 f) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m)]
    have h := congr_arg (PowerSeries.coeff m) hd
    simp only [coeff_psDeriv, map_zero] at h
    have hne : ((m + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (mul_eq_zero.mp h).resolve_left hne

lemma psDeriv_aeval {R : Type*} [CommRing R] (f : R[X]) (g : PowerSeries R) :
    psDeriv (Polynomial.aeval g f) = Polynomial.aeval g (Polynomial.derivative f) * psDeriv g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, psDeriv_add, hp, hq, add_mul]
  | monomial n a =>
    have hsmul : ∀ (c : R) (h : PowerSeries R), c • h = PowerSeries.C c * h := fun c h => by
      refine PowerSeries.ext fun k => ?_; simp
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Algebra.algebraMap_eq_smul_one, hsmul, mul_one]
    rw [psDeriv_C_mul, psDeriv_pow]
    cases n with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.succ_sub_one, map_mul, map_natCast]
      ring

/- #### Legendre polynomial 3-term recurrence and generating function -/

lemma nat_choose_succ_right_eq (m j : ℕ) :
    (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
  by_cases h : j ≤ m
  · have h1 := Nat.choose_mul_succ_eq m (j + 1)
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, Nat.choose_succ_succ, add_mul] at h1
    have hadd : (j + 1) + (m - j) = m + 1 := by omega
    nlinarith
  · have h1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma nat_choose_succ_succ_mul (m j : ℕ) :
    (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
  by_cases h : j ≤ m
  · rw [Nat.choose_succ_succ, mul_add, nat_choose_succ_right_eq]
    have hadd : (j + 1) + (m - j) = m + 1 := by omega
    calc (j + 1) * m.choose j + (m - j) * m.choose j
        = ((j + 1) + (m - j)) * m.choose j := by ring
      _ = (m + 1) * m.choose j := by rw [hadd]
  · have h1 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma rat_choose_succ_right (m j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) = ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := by
  by_cases h : j ≤ m
  · have hcast : ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) =
        ((m - j : ℕ) : ℚ) * (m.choose j : ℚ) := by exact_mod_cast nat_choose_succ_right_eq m j
    rw [Nat.cast_sub h] at hcast
    exact hcast
  · have h1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma rat_choose_succ_left (m j : ℕ) :
    (((m + 1 : ℕ) : ℚ) - (j : ℚ)) * ((m + 1).choose j : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by
  by_cases h : j ≤ m + 1
  · have hnat : (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
      by_cases hj : j = 0
      · subst hj; simp
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hsub : m + 1 - (j' + 1) = m - j' := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add, ← nat_choose_succ_right_eq]
        have hadd : (j' + 1) + (m - j') = m + 1 := by omega
        calc (j' + 1) * m.choose (j' + 1) + (m - j') * m.choose (j' + 1)
            = ((j' + 1) + (m - j')) * m.choose (j' + 1) := by ring
          _ = (m + 1) * m.choose (j' + 1) := by rw [hadd]
    have hcast : ((m + 1 - j : ℕ) : ℚ) * ((m + 1).choose j : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub h] at hcast
    exact hcast
  · have h1 : (m + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma legPoly_coeff_rat (n k : ℕ) :
    (legPoly ℚ n).coeff k =
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((n + k).choose k : ℚ) := by
  unfold legPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [if_pos hk]
  · rw [if_neg hk]
    rw [Finset.mem_range] at hk
    have h0 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

lemma legPoly_zero (R : Type*) [CommRing R] : legPoly R 0 = 1 := by
  simp [legPoly]

lemma legPoly_one (R : Type*) [CommRing R] : legPoly R 1 = 1 - C 2 * X := by
  simp only [legPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.add_zero, show (1 + 1).choose 1 = 2 from rfl, Nat.cast_ofNat, neg_one_mul, map_one,
    map_neg, map_ofNat]
  ring

lemma legPoly_recurrence_rat (n : ℕ) :
    C ((n + 2 : ℕ) : ℚ) * legPoly ℚ (n + 2) -
      C ((2 * (n + 1) + 1 : ℕ) : ℚ) * (1 - C 2 * X) * legPoly ℚ (n + 1) +
      C ((n + 1 : ℕ) : ℚ) * legPoly ℚ n = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, mul_assoc, coeff_C_mul,
    sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
  cases k with
  | zero =>
    simp only [mul_coeff_zero, coeff_X_zero, legPoly_coeff_rat,
      pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    push_cast; ring
  | succ j =>
    rw [coeff_X_mul]
    simp only [legPoly_coeff_rat]
    set m : ℕ := n + 1
    have hq_ne : ((j + 1 : ℕ) : ℚ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hq_ne
    rw [mul_zero]
    have h1a : ((j + 1 : ℕ) : ℚ) * ((m + 1).choose (j + 1) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by
      exact_mod_cast nat_choose_succ_succ_mul m j
    have h1b : ((j + 1 : ℕ) : ℚ) * ((m + 1 + (j + 1)).choose (j + 1) : ℚ) =
        ((m + j + 2 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ) := by
      have hidx : m + 1 + (j + 1) = (m + j + 1) + 1 := by omega
      rw [hidx]
      exact_mod_cast nat_choose_succ_succ_mul (m + j + 1) j
    have h1c : ((m + 1 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ) =
        ((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ) := by
      have h := rat_choose_succ_left (m + j) j
      have heq : (((m + j + 1 : ℕ) : ℚ) - (j : ℚ)) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [heq] at h; exact h
    have h2a : ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) =
        ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := rat_choose_succ_right m j
    have h2b : ((j + 1 : ℕ) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) =
        ((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ) := by
      have hidx : m + (j + 1) = (m + j) + 1 := by omega
      rw [hidx]
      exact_mod_cast nat_choose_succ_succ_mul (m + j) j
    have h3a : ((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ) =
        ((n : ℚ) - (j : ℚ)) * (n.choose j : ℚ) := rat_choose_succ_right n j
    have h3b : ((j + 1 : ℕ) : ℚ) * ((n + (j + 1)).choose (j + 1) : ℚ) =
        ((m : ℚ)) * ((m + j).choose j : ℚ) := by
      have hidx : n + (j + 1) = m + j := by omega
      rw [hidx]
      have h := rat_choose_succ_right (m + j) j
      have heq : ((m + j : ℕ) : ℚ) - (j : ℚ) = (m : ℚ) := by push_cast; ring
      rw [heq] at h; exact h
    have h3c : ((m : ℚ)) * (n.choose j : ℚ) = ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := by
      have h := rat_choose_succ_left n j
      simpa [m] using h.symm
    have hm1 : n + 2 = m + 1 := rfl
    rw [hm1]
    have hterm1 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
          ((m + 1 + (j + 1)).choose (j + 1) : ℚ))) =
        (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
          ((m + j + 1 : ℕ) : ℚ) * (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
              ((m + 1 + (j + 1)).choose (j + 1) : ℚ)))
          = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) *
            (((j + 1 : ℕ) : ℚ) * ((m + 1).choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) *
            (((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ)) *
            (((m + j + 2 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ)) := by rw [h1a, h1b]
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
            (m.choose j : ℚ) * (((m + 1 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
            (m.choose j : ℚ) * (((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ)) := by rw [h1c]
        _ = _ := by ring
    have hterm2 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ)) =
        (-1 : ℚ) ^ (j + 1) * ((m : ℚ) - (j : ℚ)) * ((m + j + 1 : ℕ) : ℚ) *
          (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ))
          = (-1 : ℚ) ^ (j + 1) * (((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ)) *
            (((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ)) := by rw [h2a, h2b]
        _ = _ := by ring
    have hterm3 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
          ((n + (j + 1)).choose (j + 1) : ℚ))) =
        (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) * ((m : ℚ) - (j : ℚ)) *
          (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
              ((n + (j + 1)).choose (j + 1) : ℚ)))
          = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((n + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * (((n : ℚ) - (j : ℚ)) * (n.choose j : ℚ)) *
            ((m : ℚ) * ((m + j).choose j : ℚ)) := by rw [h3a, h3b]
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) *
            ((m : ℚ) * (n.choose j : ℚ)) * ((m + j).choose j : ℚ) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) *
            (((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ)) * ((m + j).choose j : ℚ) := by rw [h3c]
        _ = _ := by ring
    have hm_cast : (m : ℚ) = (n : ℚ) + 1 := by simp [m]
    have hpow : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by rw [pow_succ]; ring
    have hmul_goal : ((j + 1 : ℕ) : ℚ) ^ 2 *
        (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
          ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) -
        ((2 * m + 1 : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) -
            2 * ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ))) +
        (m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
          ((n + (j + 1)).choose (j + 1) : ℚ))) = 0 := by
      have hexp : ((j + 1 : ℕ) : ℚ) ^ 2 *
          (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
            ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) -
          ((2 * m + 1 : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) -
              2 * ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ))) +
          (m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
            ((n + (j + 1)).choose (j + 1) : ℚ))) =
          ((j + 1 : ℕ) : ℚ) ^ 2 *
            (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
              ((m + 1 + (j + 1)).choose (j + 1) : ℚ))) -
          ((2 * m + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ))) +
          ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
              ((n + (j + 1)).choose (j + 1) : ℚ))) +
          2 * ((2 * m + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ)) := by ring
      rw [hexp, hterm1, hterm2, hterm3, hpow]
      push_cast [m]
      ring
    exact hmul_goal

/-- The Legendre generating series `∑ P_n(u) z^n ∈ (ℚ[u])[[z]]`. -/
noncomputable def legSeriesQ : PowerSeries (ℚ[X]) :=
  PowerSeries.mk fun n => legPoly ℚ n

lemma legSeriesQ_sq :
    (1 - PowerSeries.C (2 * (1 - C 2 * X : ℚ[X])) * PowerSeries.X + PowerSeries.X ^ 2) *
      legSeriesQ ^ 2 = 1 := by
  set xP : ℚ[X] := 1 - C 2 * X
  set Q : PowerSeries (ℚ[X]) := 1 - PowerSeries.C (2 * xP) * PowerSeries.X + PowerSeries.X ^ 2
  have hX_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
      PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := fun f k => by
    rw [ps_coeff_mul_eq, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro b _ hb; simp [PowerSeries.coeff_X, hb]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  have hX_mul0 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := fun f => by
    rw [ps_coeff_mul_eq]; simp [PowerSeries.coeff_X]
  have hX2_mul0 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
    rw [pow_two, mul_assoc, hX_mul0]
  have hX2_mul1 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
    rw [pow_two, mul_assoc, hX_mul, hX_mul0]
  have hX2_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
      PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := fun f k => by
    rw [pow_two, mul_assoc, hX_mul, hX_mul]
  have hode : Q * psDeriv legSeriesQ = (PowerSeries.C xP - PowerSeries.X) * legSeriesQ := by
    refine PowerSeries.ext fun n => ?_
    simp only [Q, sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      rw [hX_mul0, hX2_mul0, hX_mul0]
      simp [coeff_psDeriv, legSeriesQ, legPoly_zero, legPoly_one, xP]
    | succ k =>
      cases k with
      | zero =>
        rw [hX_mul, hX2_mul1, hX_mul]
        simp only [coeff_psDeriv, legSeriesQ, PowerSeries.coeff_mk, add_zero]
        have hrec := legPoly_recurrence_rat 0
        have hC : ∀ a : ℕ, (C (a : ℚ) : ℚ[X]) = (a : ℚ[X]) := fun a => by rw [map_natCast]
        simp only [hC] at hrec
        have hxP : (1 - C 2 * X : ℚ[X]) = xP := rfl
        rw [hxP] at hrec
        push_cast at hrec ⊢
        linear_combination hrec
      | succ j =>
        rw [hX_mul, hX2_mul, hX_mul]
        simp only [coeff_psDeriv, legSeriesQ, PowerSeries.coeff_mk]
        have hrec := legPoly_recurrence_rat (j + 1)
        have hC : ∀ a : ℕ, (C (a : ℚ) : ℚ[X]) = (a : ℚ[X]) := fun a => by rw [map_natCast]
        simp only [hC] at hrec
        have hxP : (1 - C 2 * X : ℚ[X]) = xP := rfl
        rw [hxP] at hrec
        push_cast at hrec ⊢
        linear_combination hrec
  have hd : psDeriv (Q * legSeriesQ ^ 2) = 0 := by
    have hQ' : psDeriv Q = PowerSeries.C (-2 * xP) + PowerSeries.C 2 * PowerSeries.X := by
      have hX' : psDeriv (PowerSeries.X : PowerSeries (ℚ[X])) = 1 := by
        refine PowerSeries.ext fun n => ?_
        rw [coeff_psDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]
        cases n with
        | zero => simp
        | succ m => simp
      simp only [Q, psDeriv_add, psDeriv_sub, psDeriv_one, psDeriv_C_mul, psDeriv_pow, hX',
        Nat.cast_ofNat, mul_one, zero_sub]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← map_neg PowerSeries.C, neg_mul]
    rw [psDeriv_mul, psDeriv_pow, hQ']
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have h2 : PowerSeries.C (-2 * xP) + PowerSeries.C 2 * PowerSeries.X =
        -(PowerSeries.C 2 * (PowerSeries.C xP - PowerSeries.X)) := by
      have hmul : PowerSeries.C (-2 * xP) = -(PowerSeries.C 2 * PowerSeries.C xP) := by
        rw [← map_mul, ← map_neg]; ring_nf
      rw [hmul]; ring
    rw [h2, show PowerSeries.C ((2 : ℕ) : ℚ[X]) = PowerSeries.C (2 : ℚ[X]) by simp]
    have hfactor : -(PowerSeries.C 2 * (PowerSeries.C xP - PowerSeries.X)) * legSeriesQ ^ 2 +
        Q * (PowerSeries.C 2 * legSeriesQ * psDeriv legSeriesQ) =
        PowerSeries.C 2 * legSeriesQ *
          (Q * psDeriv legSeriesQ - (PowerSeries.C xP - PowerSeries.X) * legSeriesQ) := by
      rw [pow_two]; ring
    rw [hfactor, hode, sub_self, mul_zero]
  have h0 := psDeriv_eq_zero_iff (Q * legSeriesQ ^ 2) hd
  rw [h0]
  have hc0 : PowerSeries.coeff 0 (Q * legSeriesQ ^ 2) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Q, legSeriesQ, pow_two, legPoly_zero]
  rw [hc0, map_one]

lemma legPoly_map_intCast (R : Type*) [CommRing R] (n : ℕ) :
    (legPoly ℤ n).map (Int.castRingHom R) = legPoly R n := by
  unfold legPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- In ANY commutative ring `R`, `L_m(X) = ∑_{n=0}^m P_n(u) X^{2n}` satisfies
    `X^{2m+2} ∣ (1 - 2(1-2u)X^2 + X^4) * L_m(X)^2 - 1`. -/
lemma legPoly_sq_mod_pow {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (X ^ (2 * m + 2) : R[X]) ∣
      ((1 - C (2 * (1 - 2 * u)) * X ^ 2 + X ^ 4) *
        (∑ n ∈ Finset.range (m + 1), C ((legPoly R n).eval u) * X ^ (2 * n)) ^ 2 - 1) := by
  let sZ : ℕ → ℤ[X] := fun k => ∑ i ∈ Finset.range (k + 1), legPoly ℤ i * legPoly ℤ (k - i)
  have hsQ : ∀ k : ℕ, (sZ k).map (Int.castRingHom ℚ) = PowerSeries.coeff k (legSeriesQ ^ 2) := by
    intro k
    rw [pow_two, ps_coeff_mul_eq]
    simp only [sZ, Polynomial.map_sum, Polynomial.map_mul, legPoly_map_intCast, legSeriesQ,
      PowerSeries.coeff_mk]
  have hsZ_id : ∀ k : ℕ,
      (sZ k - (if k = 0 then 0 else C 2 * (1 - C 2 * X) * sZ (k - 1)) +
        (if k < 2 then 0 else sZ (k - 2))) = (if k = 0 then 1 else 0) := by
    have hX_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
        PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := fun f k => by
      rw [ps_coeff_mul_eq, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro b _ hb; simp [PowerSeries.coeff_X, hb]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    have hX_mul0 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := fun f => by
      rw [ps_coeff_mul_eq]; simp [PowerSeries.coeff_X]
    have hX2_mul0 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
      rw [pow_two, mul_assoc, hX_mul0]
    have hX2_mul1 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
      rw [pow_two, mul_assoc, hX_mul, hX_mul0]
    have hX2_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
        PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := fun f k => by
      rw [pow_two, mul_assoc, hX_mul, hX_mul]
    intro k
    have hcoeff := congr_arg (PowerSeries.coeff k) legSeriesQ_sq
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul] at hcoeff
    refine Polynomial.ext fun j => ?_
    apply Int.cast_injective (α := ℚ)
    have hmap_eq : (sZ k - (if k = 0 then 0 else C 2 * (1 - C 2 * X) * sZ (k - 1)) +
        (if k < 2 then 0 else sZ (k - 2))).map (Int.castRingHom ℚ) =
        (if k = 0 then (1 : ℤ[X]) else 0).map (Int.castRingHom ℚ) := by
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.zero_lt_two, sub_zero, add_zero, Polynomial.map_one, hsQ]
        rw [hX_mul0, hX2_mul0] at hcoeff
        simpa using hcoeff
      | succ k' =>
        cases k' with
        | zero =>
          have h1lt2 : 0 + 1 < 2 := by omega
          rw [if_neg (Nat.succ_ne_zero 0), if_pos h1lt2, if_neg (Nat.succ_ne_zero 0)]
          simp only [add_zero, Nat.add_sub_cancel, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_X, Polynomial.map_zero, Polynomial.map_ofNat,
            eq_intCast, Int.cast_ofNat, hsQ]
          rw [hX_mul, hX2_mul1] at hcoeff
          simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, add_zero] at hcoeff
          have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
          rw [hC2] at hcoeff
          linear_combination hcoeff
        | succ m' =>
          have hnot2 : ¬ (m' + 1 + 1 < 2) := by omega
          rw [if_neg (Nat.succ_ne_zero _), if_neg hnot2, if_neg (Nat.succ_ne_zero _)]
          simp only [Nat.add_sub_cancel, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_X, Polynomial.map_zero, Polynomial.map_ofNat,
            eq_intCast, Int.cast_ofNat, hsQ]
          rw [hX_mul, hX2_mul] at hcoeff
          simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at hcoeff
          have hsub : m' + 1 + 1 - 2 = m' := by omega
          have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
          rw [hC2] at hcoeff
          rw [hsub]
          linear_combination hcoeff
    have := congr_arg (fun p : ℚ[X] => p.coeff j) hmap_eq
    simpa [Polynomial.coeff_map] using this
  -- Evaluate the `ℤ[X]` convolution identity at `u : R`.
  let pR : ℕ → R := fun n => (legPoly R n).eval u
  let sR : ℕ → R := fun k => ∑ i ∈ Finset.range (k + 1), pR i * pR (k - i)
  have hsR_eval : ∀ k : ℕ, (sZ k).eval₂ (Int.castRingHom R) u = sR k := by
    intro k
    simp only [sZ, sR, pR, eval₂_finsetSum, eval₂_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.eval_map, ← Polynomial.eval_map, legPoly_map_intCast, legPoly_map_intCast]
  have hsR_id : ∀ k : ℕ,
      sR k - (if k = 0 then 0 else 2 * (1 - 2 * u) * sR (k - 1)) +
        (if k < 2 then 0 else sR (k - 2)) = (if k = 0 then 1 else 0) := by
    intro k
    have h := congr_arg (Polynomial.eval₂ (Int.castRingHom R) u) (hsZ_id k)
    cases k with
    | zero => simpa [hsR_eval] using h
    | succ k' =>
      cases k' with
      | zero => simpa [hsR_eval] using h
      | succ m' =>
        have hnot2 : ¬ (m' + 2 < 2) := by omega
        simpa [hnot2, hsR_eval] using h
  -- Compute coefficients of `L ^ 2` below `2 * m + 2`.
  set L : R[X] := ∑ n ∈ Finset.range (m + 1), C (pR n) * X ^ (2 * n)
  have hL_coeff : ∀ j : ℕ, L.coeff j =
      if j % 2 = 0 ∧ j / 2 ≤ m then pR (j / 2) else 0 := by
    intro j
    simp only [L, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j % 2 = 0 ∧ j / 2 ≤ m
    · rw [if_pos hj]
      rw [Finset.sum_eq_single (j / 2)]
      · rw [if_pos (by omega)]
      · intro n _ hne; rw [if_neg (by omega)]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [if_neg (by omega)]
  have hL2_coeff : ∀ r < 2 * m + 2,
      (L ^ 2).coeff r = if r % 2 = 0 then sR (r / 2) else 0 := by
    intro r hr
    rw [pow_two, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => L.coeff i * L.coeff j) r]
    by_cases hpar : r % 2 = 0
    · rw [if_pos hpar]
      set k := r / 2
      have hrk : r = 2 * k := by omega
      have hkm : k ≤ m := by omega
      -- Sum over `j ∈ range (2*k + 1)` matches `∑ i ∈ range (k + 1), pR i * pR (k - i)`.
      have hbij : ∑ j ∈ Finset.range (2 * k + 1), L.coeff j * L.coeff (2 * k - j) =
          ∑ i ∈ Finset.range (k + 1), pR i * pR (k - i) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1)) (fun j => j % 2 = 0)]
        have hodd : ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j => ¬ j % 2 = 0),
            L.coeff j * L.coeff (2 * k - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [hL_coeff j, if_neg (by tauto), zero_mul]
        rw [hodd, add_zero]
        refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
          dsimp only at hab
          omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_range] at hi
          refine ⟨2 * i, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [hL_coeff j, hL_coeff (2 * k - j), if_pos (by omega), if_pos (by omega)]
          have hsub : (2 * k - j) / 2 = k - j / 2 := by omega
          rw [hsub]
      rw [hrk]; exact hbij
    · rw [if_neg hpar]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hL_coeff j, hL_coeff (r - j)]
      by_cases h1 : j % 2 = 0
      · have h2 : ¬ ((r - j) % 2 = 0 ∧ (r - j) / 2 ≤ m) := by omega
        rw [if_neg h2, mul_zero]
      · have h2 : ¬ (j % 2 = 0 ∧ j / 2 ≤ m) := fun h => h1 h.1
        rw [if_neg h2, zero_mul]
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  have h1 : ((1 - C (2 * (1 - 2 * u)) * X ^ 2 + X ^ 4) * L ^ 2 - 1).coeff r =
      (L ^ 2).coeff r - (if r < 2 then 0 else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) +
        (if r < 4 then 0 else (L ^ 2).coeff (r - 4)) - (if r = 0 then 1 else 0) := by
    rw [coeff_sub, add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_one]
    have hX2 : (C (2 * (1 - 2 * u)) * X ^ 2 * L ^ 2).coeff r =
        if r < 2 then 0 else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2) := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases hlt : r < 2
      · rw [if_neg (by omega), mul_zero, if_pos hlt]
      · rw [if_pos (by omega), if_neg hlt]
    have hX4 : (X ^ 4 * L ^ 2).coeff r = if r < 4 then 0 else (L ^ 2).coeff (r - 4) := by
      rw [coeff_X_pow_mul']
      split_ifs <;> first | rfl | omega
    rw [hX2, hX4]
  rw [h1]
  by_cases hpar : r % 2 = 0
  · set k := r / 2
    have hrk : r = 2 * k := by omega
    rw [hL2_coeff r hr, if_pos hpar]
    have hsub2 : (if r < 2 then (0 : R) else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) =
        if k = 0 then 0 else 2 * (1 - 2 * u) * sR (k - 1) := by
      by_cases hk0 : k = 0
      · rw [if_pos (by omega), if_pos hk0]
      · rw [if_neg (by omega), if_neg hk0, hL2_coeff (r - 2) (by omega), if_pos (by omega)]
        have : (r - 2) / 2 = k - 1 := by omega
        rw [this]
    have hsub4 : (if r < 4 then (0 : R) else (L ^ 2).coeff (r - 4)) =
        if k < 2 then 0 else sR (k - 2) := by
      by_cases hk2 : k < 2
      · rw [if_pos (by omega), if_pos hk2]
      · rw [if_neg (by omega), if_neg hk2, hL2_coeff (r - 4) (by omega), if_pos (by omega)]
        have : (r - 4) / 2 = k - 2 := by omega
        rw [this]
    have hr0 : (if r = 0 then (1 : R) else 0) = if k = 0 then 1 else 0 := by
      by_cases hk0 : k = 0 <;> [rw [if_pos (by omega), if_pos hk0]; rw [if_neg (by omega), if_neg hk0]]
    rw [hsub2, hsub4, hr0, hsR_id k, sub_self]
  · rw [hL2_coeff r hr, if_neg hpar]
    have h2z : (if r < 2 then (0 : R) else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) = 0 := by
      split_ifs with hlt
      · rfl
      · rw [hL2_coeff (r - 2) (by omega), if_neg (by omega), mul_zero]
    have h4z : (if r < 4 then (0 : R) else (L ^ 2).coeff (r - 4)) = 0 := by
      split_ifs with hlt
      · rfl
      · rw [hL2_coeff (r - 4) (by omega), if_neg (by omega)]
    rw [h2z, h4z, if_neg (by omega)]
    ring

/- #### Formal Jacobi ODE solution `T, V : PowerSeries K` -/

noncomputable def TV : ℕ → K × K
  | 0 => (0, 1)
  | n + 1 =>
    let tNext : K := (TV n).2 / ((n + 1 : ℕ) : K)
    let T2 : (m : ℕ) → m ≤ n + 1 → K := fun m hm =>
      ∑ i : Fin (m - 1),
        (TV (i.1 + 1)).1 * (TV (m - 1 - i.1)).1
    let T4 : K :=
      ∑ j : Fin n, T2 (j.1 + 1) (by omega) * T2 (n - j.1) (by omega)
    let V2rest : K :=
      ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2
    let vNext : K := (-2 * x1K * T2 (n + 1) (le_refl _) + T4 - V2rest) / 2
    (tNext, vNext)
termination_by n => n

noncomputable def T_ps : PowerSeries K := PowerSeries.mk fun n => (TV n).1
noncomputable def V_ps : PowerSeries K := PowerSeries.mk fun n => (TV n).2

lemma TV_zero : TV 0 = (0, 1) := by rw [TV]

lemma TV_succ (n : ℕ) : (TV (n + 1)).1 = (TV n).2 / ((n + 1 : ℕ) : K) := by
  rw [TV]

@[simp] lemma T_ps_coeff_zero : PowerSeries.coeff 0 T_ps = 0 := by
  simp [T_ps, TV_zero]

@[simp] lemma T_ps_constantCoeff : PowerSeries.constantCoeff T_ps = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact T_ps_coeff_zero

@[simp] lemma V_ps_coeff_zero : PowerSeries.coeff 0 V_ps = 1 := by
  simp [V_ps, TV_zero]

@[simp] lemma V_ps_constantCoeff : PowerSeries.constantCoeff V_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact V_ps_coeff_zero

@[simp] lemma T_ps_coeff_one : PowerSeries.coeff 1 T_ps = 1 := by
  simp [T_ps, TV_succ 0, TV_zero]

lemma psDeriv_T_ps : psDeriv T_ps = V_ps := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_psDeriv, T_ps, V_ps, PowerSeries.coeff_mk]
  rw [TV_succ n]
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact mul_div_cancel₀ _ hne

lemma V_ps_sq :
    V_ps ^ 2 = 1 - PowerSeries.C (2 * x1K) * T_ps ^ 2 + T_ps ^ 4 := by
  have hT2 : ∀ m : ℕ, PowerSeries.coeff m (T_ps ^ 2) =
      ∑ i : Fin (m - 1), (TV (i.1 + 1)).1 * (TV (m - 1 - i.1)).1 := by
    intro m
    rw [pow_two, ps_coeff_mul_eq]
    cases m with
    | zero => simp [T_ps_coeff_zero]
    | succ m' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [T_ps_coeff_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.succ_sub_succ,
        Nat.sub_zero]
      have hfn : ∑ x ∈ Finset.range m',
          PowerSeries.coeff (x + 1) T_ps * PowerSeries.coeff (m' - x) T_ps =
          ∑ x ∈ Finset.range m', (TV (x + 1)).1 * (TV (m' - x)).1 :=
        Finset.sum_congr rfl fun x _ => by simp [T_ps]
      rw [hfn]
      exact (Fin.sum_univ_eq_sum_range (fun i => (TV (i + 1)).1 * (TV (m' - i)).1) m').symm
  have hT2_zero : PowerSeries.coeff 0 (T_ps ^ 2) = 0 := by
    rw [hT2 0]; simp
  have hT4 : ∀ n : ℕ, PowerSeries.coeff (n + 1) (T_ps ^ 4) =
      ∑ j : Fin n, PowerSeries.coeff (j.1 + 1) (T_ps ^ 2) *
        PowerSeries.coeff (n - j.1) (T_ps ^ 2) := by
    intro n
    have h4 : T_ps ^ 4 = T_ps ^ 2 * T_ps ^ 2 := by ring
    rw [h4, ps_coeff_mul_eq, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [hT2_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.succ_sub_succ]
    symm
    exact Fin.sum_univ_eq_sum_range
      (fun j => PowerSeries.coeff (j + 1) (T_ps ^ 2) * PowerSeries.coeff (n - j) (T_ps ^ 2)) n
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, T_ps_constantCoeff, V_ps_constantCoeff]
  | succ n =>
    rw [pow_two, ps_coeff_mul_eq, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ, V_ps_coeff_zero, one_mul, mul_one]
    have hsumV : ∑ x ∈ Finset.range n,
        PowerSeries.coeff (x + 1) V_ps * PowerSeries.coeff (n - x) V_ps =
        ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2 := by
      have hfn : ∑ x ∈ Finset.range n,
          PowerSeries.coeff (x + 1) V_ps * PowerSeries.coeff (n - x) V_ps =
          ∑ x ∈ Finset.range n, (TV (x + 1)).2 * (TV (n - x)).2 :=
        Finset.sum_congr rfl fun x _ => by simp [V_ps]
      rw [hfn]
      exact (Fin.sum_univ_eq_sum_range (fun j => (TV (j + 1)).2 * (TV (n - j)).2) n).symm
    rw [hsumV]
    simp only [map_add, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_sub,
      PowerSeries.coeff_C_mul, hT4 n]
    simp only [hT2]
    have hVn : PowerSeries.coeff (n + 1) V_ps = (TV (n + 1)).2 := by simp [V_ps]
    rw [hVn, TV]
    dsimp only
    set A : K := (-2 * x1K * (∑ i : Fin (n + 1 - 1), (TV (i.1 + 1)).1 * (TV (n + 1 - 1 - i.1)).1) +
      ∑ j : Fin n,
        (∑ i : Fin (j.1 + 1 - 1), (TV (i.1 + 1)).1 * (TV (j.1 + 1 - 1 - i.1)).1) *
        (∑ i : Fin (n - j.1 - 1), (TV (i.1 + 1)).1 * (TV (n - j.1 - 1 - i.1)).1) -
      ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2)
    have h2ne : (2 : K) ≠ 0 := by
      intro h; have := congr_arg Quad7.re h; norm_num at this
    have h2div : A / 2 + A / 2 = A := by
      calc A / 2 + A / 2 = 2 * (A / 2) := by ring
        _ = A := mul_div_cancel₀ A h2ne
    linear_combination h2div

lemma psDeriv_V_ps :
    psDeriv V_ps = -(PowerSeries.C (2 * x1K) * T_ps) + PowerSeries.C 2 * T_ps ^ 3 := by
  have h := congr_arg psDeriv V_ps_sq
  rw [psDeriv_pow, psDeriv_add, psDeriv_sub, psDeriv_one, psDeriv_C_mul, psDeriv_pow,
    psDeriv_pow, psDeriv_T_ps] at h
  simp only [Nat.cast_ofNat, zero_sub] at h
  rw [show (2 - 1 : ℕ) = 1 from rfl, show (4 - 1 : ℕ) = 3 from rfl, pow_one] at h
  have h2V : IsUnit (PowerSeries.C (2 : K) * V_ps) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
      V_ps_constantCoeff, mul_one]
    exact isUnit_iff_ne_zero.mpr (by intro h0; have := congr_arg Quad7.re h0; norm_num at this)
  apply h2V.mul_left_cancel
  have h4 : PowerSeries.C (4 : K) = PowerSeries.C (2 : K) * PowerSeries.C (2 : K) := by
    rw [← map_mul]; norm_num
  rw [h4] at h
  linear_combination h

/-- Uniqueness of solutions to the formal Jacobi ODE in `PowerSeries K`. -/
lemma jacobi_ode_unique (γ : K) (H W : PowerSeries K)
    (hH0 : PowerSeries.coeff 0 H = 0) (hW0 : PowerSeries.coeff 0 W = 1)
    (hcurve : W ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4)
    (hderiv : psDeriv H = PowerSeries.C γ * W) :
    H = PowerSeries.rescale γ T_ps ∧ W = PowerSeries.rescale γ V_ps := by
  set Tγ := PowerSeries.rescale γ T_ps
  set Vγ := PowerSeries.rescale γ V_ps
  have hTγ0 : PowerSeries.coeff 0 Tγ = 0 := by simp [Tγ]
  have hVγ0 : PowerSeries.coeff 0 Vγ = 1 := by simp [Vγ]
  have hTγ_deriv : psDeriv Tγ = PowerSeries.C γ * Vγ := by
    rw [psDeriv_rescale, psDeriv_T_ps]
  have hVγ_sq : Vγ ^ 2 = 1 - PowerSeries.C (2 * x1K) * Tγ ^ 2 + Tγ ^ 4 := by
    have h := congr_arg (PowerSeries.rescale γ) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have hboth : ∀ n : ℕ, PowerSeries.coeff n H = PowerSeries.coeff n Tγ ∧
      PowerSeries.coeff n W = PowerSeries.coeff n Vγ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨by rw [hH0, hTγ0], by rw [hW0, hVγ0]⟩
      | succ m =>
        have hHm : PowerSeries.coeff (m + 1) H = PowerSeries.coeff (m + 1) Tγ := by
          have h1 := congr_arg (PowerSeries.coeff m) hderiv
          have h2 := congr_arg (PowerSeries.coeff m) hTγ_deriv
          simp only [coeff_psDeriv, PowerSeries.coeff_C_mul] at h1 h2
          have hWm : PowerSeries.coeff m W = PowerSeries.coeff m Vγ := (ih m (by omega)).2
          rw [hWm, ← h2] at h1
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h1
        have hHle : ∀ j ≤ m + 1, PowerSeries.coeff j H = PowerSeries.coeff j Tγ := fun j hj => by
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact (ih j hlt).1
          · exact hHm
        have hH2 : ∀ k ≤ m + 1, PowerSeries.coeff k (H ^ 2) = PowerSeries.coeff k (Tγ ^ 2) := by
          intro k hk
          rw [pow_two, pow_two, ps_coeff_mul_eq, ps_coeff_mul_eq]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hHle i (by omega), hHle (k - i) (by omega)]
        have hH4 : PowerSeries.coeff (m + 1) (H ^ 4) = PowerSeries.coeff (m + 1) (Tγ ^ 4) := by
          have h4H : H ^ 4 = H ^ 2 * H ^ 2 := by ring
          have h4T : Tγ ^ 4 = Tγ ^ 2 * Tγ ^ 2 := by ring
          rw [h4H, h4T, ps_coeff_mul_eq, ps_coeff_mul_eq]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hH2 i (by omega), hH2 (m + 1 - i) (by omega)]
        have hWsq : PowerSeries.coeff (m + 1) (W ^ 2) = PowerSeries.coeff (m + 1) (Vγ ^ 2) := by
          rw [hcurve, hVγ_sq]
          simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
          rw [hH2 (m + 1) (le_refl _), hH4]
        rw [pow_two, pow_two, ps_coeff_mul_eq, ps_coeff_mul_eq,
          Finset.sum_range_succ', Finset.sum_range_succ,
          Finset.sum_range_succ', Finset.sum_range_succ] at hWsq
        simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ, hW0, hVγ0, one_mul, mul_one] at hWsq
        have hrest : ∑ x ∈ Finset.range m,
            PowerSeries.coeff (x + 1) W * PowerSeries.coeff (m - x) W =
            ∑ x ∈ Finset.range m,
            PowerSeries.coeff (x + 1) Vγ * PowerSeries.coeff (m - x) Vγ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [(ih (x + 1) (by omega)).2, (ih (m - x) (by omega)).2]
        rw [hrest] at hWsq
        have h2W : (2 : K) * PowerSeries.coeff (m + 1) W = (2 : K) * PowerSeries.coeff (m + 1) Vγ := by
          linear_combination hWsq
        have h2ne : (2 : K) ≠ 0 := fun h => by have := congr_arg Quad7.re h; norm_num at this
        exact ⟨hHm, mul_left_cancel₀ h2ne h2W⟩
  exact ⟨PowerSeries.ext fun n => (hboth n).1, PowerSeries.ext fun n => (hboth n).2⟩

/-- Injectivity of `Polynomial.aeval T_ps : K[X] →ₐ[K] PowerSeries K`. -/
lemma aeval_T_ps_injective : Function.Injective (Polynomial.aeval T_ps : K[X] →ₐ[K] PowerSeries K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hex : ∃ n : ℕ, f.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Polynomial.ext fun n => by rw [hall n, coeff_zero])
  classical
  let k := Nat.find hex
  have hk : f.coeff k ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k, f.coeff j = 0 := fun j hj => by_contra fun h => Nat.find_min hex hj h
  have hTpow : ∀ n : ℕ, (∀ r < n, PowerSeries.coeff r (T_ps ^ n) = 0) ∧
      PowerSeries.coeff n (T_ps ^ n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      constructor
      · intro r hr
        rw [pow_succ, ps_coeff_mul_eq]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases him : i < m
        · rw [ihm.1 i him, zero_mul]
        · have hsub : r - i = 0 := by omega
          rw [hsub, T_ps_coeff_zero, mul_zero]
      · rw [pow_succ, ps_coeff_mul_eq,
          Finset.sum_range_succ, Nat.sub_self, T_ps_coeff_zero, mul_zero, add_zero,
          Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range m,
            PowerSeries.coeff i (T_ps ^ m) * PowerSeries.coeff (m + 1 - i) T_ps = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ihm.1 i (Finset.mem_range.mp hi), zero_mul]
        rw [hzero, zero_add, Nat.add_sub_cancel_left, ihm.2, T_ps_coeff_one, mul_one]
  have hcoeff : PowerSeries.coeff k (Polynomial.aeval T_ps f) = f.coeff k := by
    rw [Polynomial.aeval_eq_sum_range' (show f.natDegree < max f.natDegree k + 1 by omega)]
    rw [map_sum]
    have hterm : ∀ i : ℕ, PowerSeries.coeff k (f.coeff i • T_ps ^ i) =
        f.coeff i * PowerSeries.coeff k (T_ps ^ i) := fun i => by
      simp [smul_eq_mul]
    simp only [hterm]
    rw [Finset.sum_eq_single k]
    · rw [(hTpow k).2, mul_one]
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with hil | hih
      · rw [hlt i hil, zero_mul]
      · rw [(hTpow i).1 k hih, mul_zero]
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_range]; omega
  rw [hf, map_zero] at hcoeff
  exact hk hcoeff.symm

/-- Formal Jacobi addition law for `rescale α T_ps` and `rescale β T_ps` in `PowerSeries K`. -/
lemma jacobi_add_law (α β : K) :
    let t1 := PowerSeries.rescale α T_ps
    let v1 := PowerSeries.rescale α V_ps
    let t2 := PowerSeries.rescale β T_ps
    let v2 := PowerSeries.rescale β V_ps
    let D := 1 - t1 ^ 2 * t2 ^ 2
    let N := t1 * v2 + t2 * v1
    let W := (v1 * v2 - PowerSeries.C (2 * x1K) * t1 * t2) * (1 + t1 ^ 2 * t2 ^ 2) +
      PowerSeries.C 2 * t1 * t2 * (t1 ^ 2 + t2 ^ 2)
    N = PowerSeries.rescale (α + β) T_ps * D ∧
      W = PowerSeries.rescale (α + β) V_ps * D ^ 2 := by
  intro t1 v1 t2 v2 D N W
  have ht1_0 : PowerSeries.constantCoeff t1 = 0 := by simp [t1, ps_constantCoeff_rescale]
  have hv1_0 : PowerSeries.constantCoeff v1 = 1 := by simp [v1, ps_constantCoeff_rescale]
  have ht2_0 : PowerSeries.constantCoeff t2 = 0 := by simp [t2, ps_constantCoeff_rescale]
  have hv2_0 : PowerSeries.constantCoeff v2 = 1 := by simp [v2, ps_constantCoeff_rescale]
  have hv1_sq : v1 ^ 2 = 1 - PowerSeries.C (2 * x1K) * t1 ^ 2 + t1 ^ 4 := by
    have h := congr_arg (PowerSeries.rescale α) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have hv2_sq : v2 ^ 2 = 1 - PowerSeries.C (2 * x1K) * t2 ^ 2 + t2 ^ 4 := by
    have h := congr_arg (PowerSeries.rescale β) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have ht1' : psDeriv t1 = PowerSeries.C α * v1 := by rw [psDeriv_rescale, psDeriv_T_ps]
  have ht2' : psDeriv t2 = PowerSeries.C β * v2 := by rw [psDeriv_rescale, psDeriv_T_ps]
  have hv1' : psDeriv v1 = PowerSeries.C α * (-(PowerSeries.C (2 * x1K) * t1) + PowerSeries.C 2 * t1 ^ 3) := by
    rw [psDeriv_rescale, psDeriv_V_ps]
    simp only [t1, map_add, map_neg, map_mul, map_pow, ps_rescale_C]
  have hv2' : psDeriv v2 = PowerSeries.C β * (-(PowerSeries.C (2 * x1K) * t2) + PowerSeries.C 2 * t2 ^ 3) := by
    rw [psDeriv_rescale, psDeriv_V_ps]
    simp only [t2, map_add, map_neg, map_mul, map_pow, ps_rescale_C]
  have hD0 : PowerSeries.constantCoeff D = 1 := by
    simp [D, ht1_0]
  have hDu : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hD0]
    exact isUnit_one
  obtain ⟨uD, huD⟩ := hDu
  let invD : PowerSeries K := (uD⁻¹ : (PowerSeries K)ˣ)
  have hD_inv : D * invD = 1 := by rw [← huD]; exact Units.mul_inv uD
  have hinv_D : invD * D = 1 := by rw [mul_comm, hD_inv]
  have hinv0 : PowerSeries.constantCoeff invD = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hD_inv
    simp only [map_mul, hD0, one_mul, map_one] at h0
    exact h0
  let H := N * invD
  let Vw := W * invD ^ 2
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H, N, ht1_0, ht2_0]
  have hVw0 : PowerSeries.coeff 0 Vw = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Vw, W, ht1_0, ht2_0, hv1_0, hv2_0, hinv0]
  have hcurve_num : W ^ 2 = D ^ 4 - PowerSeries.C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4 := by
    set c := PowerSeries.C (2 * x1K)
    have h2 : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
    simp only [W, D, N, h2]
    linear_combination
      (v2 ^ 2 + t2 ^ 2 * c - t2 ^ 4 - t2 ^ 4 * v1 ^ 2 - 4 * t1 * t2 ^ 3 * v1 * v2 -
        4 * t1 ^ 2 * t2 ^ 2 * v2 ^ 2 - t1 ^ 2 * t2 ^ 4 * c - t1 ^ 4 * t2 ^ 4 +
        t1 ^ 4 * t2 ^ 4 * v2 ^ 2 + t1 ^ 4 * t2 ^ 6 * c) * hv1_sq +
      (1 - 4 * t1 ^ 2 * t2 ^ 2 - 4 * t1 ^ 3 * t2 * v1 * v2 - t1 ^ 4 * v2 ^ 2 +
        3 * t1 ^ 4 * t2 ^ 2 * c - 4 * t1 ^ 6 * t2 ^ 2 + t1 ^ 8 * t2 ^ 4) * hv2_sq
  have hcurve : Vw ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by
    have h4 : invD ^ 4 * W ^ 2 = invD ^ 4 * (D ^ 4 - PowerSeries.C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4) :=
      congr_arg (invD ^ 4 * ·) hcurve_num
    calc Vw ^ 2 = invD ^ 4 * W ^ 2 := by simp only [Vw]; ring
      _ = (invD * D) ^ 4 - PowerSeries.C (2 * x1K) * (N * invD) ^ 2 * (invD * D) ^ 2 +
          (N * invD) ^ 4 := by rw [h4]; ring
      _ = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by rw [hinv_D]; simp only [H]; ring
  have hderiv_num : psDeriv N * D - N * psDeriv D = PowerSeries.C (α + β) * W := by
    have hN' : psDeriv N = psDeriv t1 * v2 + t1 * psDeriv v2 + psDeriv t2 * v1 + t2 * psDeriv v1 := by
      simp only [N, psDeriv_add, psDeriv_mul]; ring
    have hD' : psDeriv D = -(PowerSeries.C 2 * t1 * psDeriv t1 * t2 ^ 2 +
        t1 ^ 2 * (PowerSeries.C 2 * t2 * psDeriv t2)) := by
      simp only [D, psDeriv_sub, psDeriv_one, psDeriv_mul, psDeriv_pow, Nat.cast_ofNat]
      ring
    rw [hN', hD', ht1', ht2', hv1', hv2', map_add]
    have h2 : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
    simp only [W, D, N, h2]
    linear_combination
      2 * PowerSeries.C α * t1 * t2 ^ 3 * hv1_sq +
      2 * PowerSeries.C β * t1 ^ 3 * t2 * hv2_sq
  have hderiv : psDeriv H = PowerSeries.C (α + β) * Vw := by
    have hinv' : psDeriv invD = -(psDeriv D * invD ^ 2) := by
      have h0 := congr_arg psDeriv hD_inv
      rw [psDeriv_mul, psDeriv_one] at h0
      have h1 : D * (psDeriv invD + psDeriv D * invD ^ 2) = 0 := by
        calc D * (psDeriv invD + psDeriv D * invD ^ 2)
            = psDeriv D * invD + D * psDeriv invD + psDeriv D * invD * (D * invD - 1) := by ring
          _ = 0 := by rw [h0, hD_inv]; ring
      have h2 := congr_arg (invD * ·) h1
      rw [mul_zero, ← mul_assoc, hinv_D, one_mul] at h2
      linear_combination h2
    rw [show H = N * invD from rfl, psDeriv_mul, hinv']
    calc psDeriv N * invD + N * -(psDeriv D * invD ^ 2)
        = (psDeriv N * (D * invD) - N * psDeriv D * invD) * invD := by rw [hD_inv]; ring
      _ = (psDeriv N * D - N * psDeriv D) * invD ^ 2 := by ring
      _ = PowerSeries.C (α + β) * W * invD ^ 2 := by rw [hderiv_num]
      _ = PowerSeries.C (α + β) * Vw := by simp only [Vw]; ring
  obtain ⟨hHT, hWV⟩ := jacobi_ode_unique (α + β) H Vw hH0 hVw0 hcurve hderiv
  constructor
  · calc N = N * (invD * D) := by rw [hinv_D, mul_one]
      _ = H * D := by simp only [H]; ring
      _ = PowerSeries.rescale (α + β) T_ps * D := by rw [hHT]
  · calc W = W * (invD * D) ^ 2 := by rw [hinv_D, one_pow, mul_one]
      _ = Vw * D ^ 2 := by simp only [Vw]; ring
      _ = PowerSeries.rescale (α + β) V_ps * D ^ 2 := by rw [hWV]

end Module2

end SplitCase

end Conjecture1Proof

end OeisA190969
