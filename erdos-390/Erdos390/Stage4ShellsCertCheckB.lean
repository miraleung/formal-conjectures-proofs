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
public import Erdos390.Stage4ShellsCertCheckA

/-!
# Stage 4.2 Certificate Soundness Part B (`Erdos390Stage4ShellsCertCheckB`)

Section 3: Windowed `S3`, `checkFinLo`, and Half-Cell SWAR `H34` soundness.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open scoped BigOperators
open Finset
open Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertAlgo Erdos390Stage4ShellsCertOp Erdos390Stage4ShellsCertDec

/-! ### Section 3: Windowed `S3`, `checkFinLo`, and Half-Cell SWAR `H34` Soundness -/

lemma S3_bspline_nonneg (c2 c3 c4 : ℕ → ℕ) (y : ℝ) :
    0 ≤ S3_bspline (fun t => (c2 t : ℝ) / 10 ^ 8) (fun t => (c3 t : ℝ) / 10 ^ 12)
      (fun t => (c4 t : ℝ) / 10 ^ 16) y := by
  unfold S3_bspline
  have h1 : 0 ≤ ∑ t ∈ Finset.range 1000, ((c2 t : ℝ) / 10 ^ 8) * cardinalBSpline 2 (y - 144 - (t : ℝ)) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (cardinalBSpline_nonneg (by omega) _)
  have h2 : 0 ≤ ∑ t ∈ Finset.range 1000, ((c3 t : ℝ) / 10 ^ 12) * cardinalBSpline 3 (y - 216 - (t : ℝ)) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (cardinalBSpline_nonneg (by omega) _)
  have h3 : 0 ≤ ∑ t ∈ Finset.range 1000, ((c4 t : ℝ) / 10 ^ 16) * cardinalBSpline 4 (y - 288 - (t : ℝ)) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (cardinalBSpline_nonneg (by omega) _)
  exact add_nonneg
    (add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2))
    (mul_nonneg (by norm_num) h3)

lemma sliceWin12_eq_packPoly (f : ℕ → ℕ) (hf : ∀ t < 1000, f t < 2 ^ W_POLY) (base : ℕ) :
    sliceWin12 (packPoly W_POLY 1000 f) base =
      packPoly W_POLY 12 (fun k => if base + k < 1000 then f (base + k) else 0) := by
  unfold sliceWin12 MASK12_POLY
  rw [land_mask_eq_mod]
  have hlt : (packPoly W_POLY 1000 f >>> (W_POLY * base)) % 2 ^ (12 * W_POLY) < 2 ^ (W_POLY * 12) := by
    rw [Nat.mul_comm W_POLY 12]
    generalize 12 * W_POLY = W
    exact Nat.mod_lt _ (Nat.two_pow_pos W)
  rw [packPoly_eq_of_lt W_POLY 12 _ hlt]
  change ∑ k ∈ Finset.range 12,
      lane W_POLY ((packPoly W_POLY 1000 f >>> (W_POLY * base)) % 2 ^ (12 * W_POLY)) k * 2 ^ (W_POLY * k) =
    ∑ k ∈ Finset.range 12, (if base + k < 1000 then f (base + k) else 0) * 2 ^ (W_POLY * k)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk12 := Finset.mem_range.mp hk
  have hlane : lane W_POLY ((packPoly W_POLY 1000 f >>> (W_POLY * base)) % 2 ^ (12 * W_POLY)) k =
      lane W_POLY (packPoly W_POLY 1000 f) (k + base) := by
    rw [← lane_shiftRight W_POLY (packPoly W_POLY 1000 f) base k]
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane_testBit]
    by_cases hb : b < W_POLY
    · simp only [decide_eq_true hb, Bool.true_and]
      have hlt_bit : W_POLY * k + b < 12 * W_POLY := by
        have : k + 1 ≤ 12 := by omega
        have : W_POLY * (k + 1) ≤ W_POLY * 12 := Nat.mul_le_mul_left W_POLY this
        linarith [Nat.mul_add W_POLY k 1, Nat.mul_comm 12 W_POLY]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt_bit, Bool.true_and]
    · simp only [decide_eq_false hb, Bool.false_and]
  rw [hlane, lane_packPoly W_POLY 1000 f hf (k + base), Nat.add_comm k base]

private lemma hpoly_sub1_aux (s : ℕ) (hs : s ≤ 16) : 96 * (s * s) ≤ 3 * (s * s * s) + 16384 := by
  have : ∀ x : Fin 17, 96 * (x.1 * x.1) ≤ 3 * (x.1 * x.1 * x.1) + 16384 := by decide
  exact this ⟨s, by omega⟩

private lemma hpoly_sub2_aux (s : ℕ) (hs : s ≤ 16) : 3 * (s * s * s) ≤ 4096 + 768 * s + 48 * (s * s) := by
  have : ∀ x : Fin 17, 3 * (x.1 * x.1 * x.1) ≤ 4096 + 768 * x.1 + 48 * (x.1 * x.1) := by decide
  exact this ⟨s, by omega⟩

private lemma hpoly1_z (s : ℤ) :
    3 * (s * s * s) + 16384 - 96 * (s * s) = 3 * s * s * s - 96 * s * s + 16384 := by ring

private lemma hpoly2_z (s : ℤ) :
    4096 + 768 * s + 48 * (s * s) - 3 * (s * s * s) = -3 * s * s * s + 48 * s * s + 768 * s + 4096 := by ring

private lemma habs_nat_aux (a b : ℕ) : absDiffN a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  unfold absDiffN; cases h : Nat.ble a b with
  | true => dsimp only; have := Nat.le_of_ble_eq_true h; omega
  | false => dsimp only; have := lt_of_ble_eq_false h; omega

private lemma hD_S3_eq : D_S3 = D_S3_S6 * 1000000 := by unfold D_S3 D_S3_S6; norm_num

private lemma hdivFloor_s3_aux (m e : ℕ) (hle : e ≤ m) :
    (((m - e) / D_S3_S6 : ℕ) : ℤ) = divFloorZ (((m : ℤ) - (e : ℤ)) * 1000000) D_S3 := by
  unfold divFloorZ
  rw [hD_S3_eq, Nat.cast_mul]
  have hsub : (m : ℤ) - (e : ℤ) = ((m - e : ℕ) : ℤ) := by omega
  rw [hsub]
  norm_cast
  exact (Nat.mul_div_mul_right _ _ (by norm_num)).symm

private lemma hdivCeil_s3_aux (x : ℕ) :
    divCeilZ ((x : ℤ) * 1000000) D_S3 ≤ (divCeilN x D_S3_S6 : ℤ) := by
  unfold divCeilZ divCeilN
  rw [hD_S3_eq]
  have hDpos : 0 < D_S3_S6 := by unfold D_S3_S6; omega
  have hm : x ≤ ((x + D_S3_S6 - 1) / D_S3_S6) * D_S3_S6 := by
    have hrem : (x + D_S3_S6 - 1) % D_S3_S6 ≤ D_S3_S6 - 1 := by
      have := Nat.mod_lt (x + D_S3_S6 - 1) hDpos; omega
    have heq := Nat.div_add_mod (x + D_S3_S6 - 1) D_S3_S6
    have hcomm : D_S3_S6 * ((x + D_S3_S6 - 1) / D_S3_S6) =
        ((x + D_S3_S6 - 1) / D_S3_S6) * D_S3_S6 := Nat.mul_comm _ _
    omega
  have hm_z : (x : ℤ) * 1000000 + ((D_S3_S6 * 1000000 : ℕ) : ℤ) - 1 <
      (((x + D_S3_S6 - 1) / D_S3_S6 : ℕ) + 1 : ℤ) * ((D_S3_S6 * 1000000 : ℕ) : ℤ) := by
    have hm' : (x : ℤ) ≤ (((x + D_S3_S6 - 1) / D_S3_S6 : ℕ) : ℤ) * (D_S3_S6 : ℤ) := by
      exact_mod_cast hm
    have hmul := mul_le_mul_of_nonneg_right hm' (by norm_num : (0 : ℤ) ≤ 1000000)
    rw [Nat.cast_mul]; norm_num at hmul ⊢
    linarith only [hmul]
  have hd_z : (0 : ℤ) < ((D_S3_S6 * 1000000 : ℕ) : ℤ) := by unfold D_S3_S6; norm_num
  have hdiv_lt := (Int.ediv_lt_iff_lt_mul hd_z).mpr hm_z
  omega

lemma evalS3WinCell_sound (c2 c3 c4 : ℕ → ℕ)
    (hc2 : ∀ t < 1000, c2 t < 2 ^ W_POLY) (hc3 : ∀ t < 1000, c3 t < 2 ^ W_POLY)
    (hc4 : ∀ t < 1000, c4 t < 2 ^ W_POLY)
    {n_lo n_hi n u v : ℕ} {y : ℝ}
    (hn_lo : n_lo ≤ n) (hn_hi : n ≤ n_hi) (hspan : n_hi - n_lo ≤ 8)
    (hnu : 16 * n ≤ u) (huv : u ≤ v) (hvn : v ≤ 16 * (n + 1))
    (hy_lo : (u : ℝ) / 16 ≤ y) (hy_hi : y ≤ (v : ℝ) / 16) :
    let b2 := n_lo - 145
    let b3 := n_lo - 218
    let b4 := n_lo - 291
    let w2 := packPoly W_POLY 12 (fun k => if b2 + k < 1000 then c2 (b2 + k) else 0)
    let w3 := packPoly W_POLY 12 (fun k => if b3 + k < 1000 then c3 (b3 + k) else 0)
    let w4 := packPoly W_POLY 12 (fun k => if b4 + k < 1000 then c4 (b4 + k) else 0)
    let res := evalS3WinCell w2 w3 w4 b2 b3 b4 n u v
    let S := S3_bspline (fun t => (c2 t : ℝ) / 10 ^ 8) (fun t => (c3 t : ℝ) / 10 ^ 12)
      (fun t => (c4 t : ℝ) / 10 ^ 16) y
    (res.1 : ℝ) / 1000000 ≤ S ∧ S ≤ (res.2 : ℝ) / 1000000 := by
  intro b2 b3 b4 w2 w3 w4 res S
  have hcell := evalS3CellInt_sound c2 c3 c4 (n : ℤ) (u : ℤ) (v : ℤ)
    (by exact_mod_cast hnu) (by exact_mod_cast huv) (by exact_mod_cast hvn)
    (by simpa using hy_lo) (by simpa using hy_hi)
  have hlookup : ∀ (f : ℕ → ℕ) (hf : ∀ t < 1000, f t < 2 ^ W_POLY) (off base : ℕ),
      (off ≤ n → n - off < 1000 → base ≤ n - off ∧ n - off - base < 12) →
      ((match Nat.ble off n && Nat.ble (n + 1) (off + 1000) with
        | true => getCoeffFast (packPoly W_POLY 12 (fun k => if base + k < 1000 then f (base + k) else 0)) (n - off - base)
        | false => 0 : ℕ) : ℤ) = coeffZInt f ((n : ℤ) - (off : ℤ)) := by
    intro f hf off base hwin
    unfold coeffZInt
    cases h : (Nat.ble off n && Nat.ble (n + 1) (off + 1000)) with
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      have hcond : (0 : ℤ) ≤ (n : ℤ) - (off : ℤ) ∧ (n : ℤ) - (off : ℤ) < 1000 := by omega
      rw [ite_eq_left hcond, getCoeffFast_eq,
        lane_packPoly W_POLY 12 _ (fun k _ => by split_ifs with hk; exact hf _ hk; exact Nat.two_pow_pos _)]
      have ⟨hb1, hb2⟩ := hwin h.1 (by omega)
      rw [ite_eq_left hb2, ite_eq_left (by omega)]
      have heq : base + (n - off - base) = ((n : ℤ) - (off : ℤ)).toNat := by omega
      rw [heq]
    | false =>
      have hnot : ¬((0 : ℤ) ≤ (n : ℤ) - (off : ℤ) ∧ (n : ℤ) - (off : ℤ) < 1000) := by
        intro hc
        have : (Nat.ble off n && Nat.ble (n + 1) (off + 1000)) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; omega
        rw [this] at h; exact Bool.noConfusion h
      rw [ite_eq_right hnot]; rfl
  have hc20 : ((match Nat.ble 145 n && Nat.ble (n + 1) 1145 with
      | true => getCoeffFast w2 (n - 145 - b2) | false => 0 : ℕ) : ℤ) = coeffZInt c2 ((n : ℤ) - 145) :=
    hlookup c2 hc2 145 b2 (fun _ _ => by dsimp only [b2]; omega)
  have hc21 : ((match Nat.ble 144 n && Nat.ble (n + 1) 1144 with
      | true => getCoeffFast w2 (n - 144 - b2) | false => 0 : ℕ) : ℤ) = coeffZInt c2 ((n : ℤ) - 144) :=
    hlookup c2 hc2 144 b2 (fun _ _ => by dsimp only [b2]; omega)
  have hc30 : ((match Nat.ble 218 n && Nat.ble (n + 1) 1218 with
      | true => getCoeffFast w3 (n - 218 - b3) | false => 0 : ℕ) : ℤ) = coeffZInt c3 ((n : ℤ) - 218) :=
    hlookup c3 hc3 218 b3 (fun _ _ => by dsimp only [b3]; omega)
  have hc31 : ((match Nat.ble 217 n && Nat.ble (n + 1) 1217 with
      | true => getCoeffFast w3 (n - 217 - b3) | false => 0 : ℕ) : ℤ) = coeffZInt c3 ((n : ℤ) - 217) :=
    hlookup c3 hc3 217 b3 (fun _ _ => by dsimp only [b3]; omega)
  have hc32 : ((match Nat.ble 216 n && Nat.ble (n + 1) 1216 with
      | true => getCoeffFast w3 (n - 216 - b3) | false => 0 : ℕ) : ℤ) = coeffZInt c3 ((n : ℤ) - 216) :=
    hlookup c3 hc3 216 b3 (fun _ _ => by dsimp only [b3]; omega)
  have hc40 : ((match Nat.ble 291 n && Nat.ble (n + 1) 1291 with
      | true => getCoeffFast w4 (n - 291 - b4) | false => 0 : ℕ) : ℤ) = coeffZInt c4 ((n : ℤ) - 291) :=
    hlookup c4 hc4 291 b4 (fun _ _ => by dsimp only [b4]; omega)
  have hc41 : ((match Nat.ble 290 n && Nat.ble (n + 1) 1290 with
      | true => getCoeffFast w4 (n - 290 - b4) | false => 0 : ℕ) : ℤ) = coeffZInt c4 ((n : ℤ) - 290) :=
    hlookup c4 hc4 290 b4 (fun _ _ => by dsimp only [b4]; omega)
  have hc42 : ((match Nat.ble 289 n && Nat.ble (n + 1) 1289 with
      | true => getCoeffFast w4 (n - 289 - b4) | false => 0 : ℕ) : ℤ) = coeffZInt c4 ((n : ℤ) - 289) :=
    hlookup c4 hc4 289 b4 (fun _ _ => by dsimp only [b4]; omega)
  have hc43 : ((match Nat.ble 288 n && Nat.ble (n + 1) 1288 with
      | true => getCoeffFast w4 (n - 288 - b4) | false => 0 : ℕ) : ℤ) = coeffZInt c4 ((n : ℤ) - 288) :=
    hlookup c4 hc4 288 b4 (fun _ _ => by dsimp only [b4]; omega)
  have hsu_le : u - 16 * n ≤ 16 := by omega
  have hsv_le : v - 16 * n ≤ 16 := by omega
  have hpoly_sub1 : ∀ s ≤ 16, 96 * (s * s) ≤ 3 * (s * s * s) + 16384 := hpoly_sub1_aux
  have hpoly_sub2 : ∀ s ≤ 16, 3 * (s * s * s) ≤ 4096 + 768 * s + 48 * (s * s) := hpoly_sub2_aux
  -- Name the `ℕ` quantities inside `evalS3WinCell` and show their `ℤ`-casts match `evalS3CellInt`.
  set su := u - 16 * n
  set sv := v - 16 * n
  set du := 16 - su
  set dv := 16 - sv
  set c20n := match Nat.ble 145 n && Nat.ble (n + 1) 1145 with | true => getCoeffFast w2 (n - 145 - b2) | false => 0
  set c21n := match Nat.ble 144 n && Nat.ble (n + 1) 1144 with | true => getCoeffFast w2 (n - 144 - b2) | false => 0
  set c30n := match Nat.ble 218 n && Nat.ble (n + 1) 1218 with | true => getCoeffFast w3 (n - 218 - b3) | false => 0
  set c31n := match Nat.ble 217 n && Nat.ble (n + 1) 1217 with | true => getCoeffFast w3 (n - 217 - b3) | false => 0
  set c32n := match Nat.ble 216 n && Nat.ble (n + 1) 1216 with | true => getCoeffFast w3 (n - 216 - b3) | false => 0
  set c40n := match Nat.ble 291 n && Nat.ble (n + 1) 1291 with | true => getCoeffFast w4 (n - 291 - b4) | false => 0
  set c41n := match Nat.ble 290 n && Nat.ble (n + 1) 1290 with | true => getCoeffFast w4 (n - 290 - b4) | false => 0
  set c42n := match Nat.ble 289 n && Nat.ble (n + 1) 1289 with | true => getCoeffFast w4 (n - 289 - b4) | false => 0
  set c43n := match Nat.ble 288 n && Nat.ble (n + 1) 1288 with | true => getCoeffFast w4 (n - 288 - b4) | false => 0
  set fu_n := (c20n * du + c21n * su) * C2_MUL_S3 +
    (c30n * du * du + c31n * (256 + 2 * su * du) + c32n * su * su) * (4 * C3_MUL_S3) +
    (c40n * du * du * du + c41n * (3 * (su * su * su) + 16384 - 96 * (su * su)) +
      c42n * (4096 + 768 * su + 48 * (su * su) - 3 * (su * su * su)) + c43n * (su * su * su)) * 4
  set fv_n := (c20n * dv + c21n * sv) * C2_MUL_S3 +
    (c30n * dv * dv + c31n * (256 + 2 * sv * dv) + c32n * sv * sv) * (4 * C3_MUL_S3) +
    (c40n * dv * dv * dv + c41n * (3 * (sv * sv * sv) + 16384 - 96 * (sv * sv)) +
      c42n * (4096 + 768 * sv + 48 * (sv * sv) - 3 * (sv * sv * sv)) + c43n * (sv * sv * sv)) * 4
  set err_n := absDiffN (c30n + c32n) (2 * c31n) * ((v - u) * (v - u)) * C3_MUL_S3 +
    48 * maxN (absDiffN (c40n + c42n) (2 * c41n)) (absDiffN (c41n + c43n) (2 * c42n)) * ((v - u) * (v - u))
  have hsu_z : (su : ℤ) = (u : ℤ) - 16 * (n : ℤ) := by dsimp only [su]; omega
  have hsv_z : (sv : ℤ) = (v : ℤ) - 16 * (n : ℤ) := by dsimp only [sv]; omega
  have hdu_z : (du : ℤ) = 16 - ((u : ℤ) - 16 * (n : ℤ)) := by dsimp only [du, su]; omega
  have hdv_z : (dv : ℤ) = 16 - ((v : ℤ) - 16 * (n : ℤ)) := by dsimp only [dv, sv]; omega
  have hvu_z : ((v - u : ℕ) : ℤ) = (v : ℤ) - (u : ℤ) := by omega
  have habs_nat : ∀ a b : ℕ, absDiffN a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := habs_nat_aux
  have hres_def : res = ((minN fu_n fv_n - err_n) / D_S3_S6, divCeilN (maxN fu_n fv_n + err_n) D_S3_S6) := rfl
  have hcell_eq : evalS3CellInt c2 c3 c4 (n : ℤ) (u : ℤ) (v : ℤ) =
      (divFloorZ (((min fu_n fv_n : ℕ) - (err_n : ℤ)) * 1000000) D_S3,
       divCeilZ ((((max fu_n fv_n : ℕ) + (err_n : ℕ) : ℕ) : ℤ) * 1000000) D_S3) := by
    unfold evalS3CellInt
    have hfu_eq : ((fu_n : ℕ) : ℤ) =
        (coeffZInt c2 (↑n - 145) * (16 - (↑u - 16 * ↑n)) + coeffZInt c2 (↑n - 144) * (↑u - 16 * ↑n)) * ↑C2_MUL_S3 +
        (coeffZInt c3 (↑n - 218) * (16 - (↑u - 16 * ↑n)) * (16 - (↑u - 16 * ↑n)) +
          coeffZInt c3 (↑n - 217) * (256 + 2 * (↑u - 16 * ↑n) * (16 - (↑u - 16 * ↑n))) +
          coeffZInt c3 (↑n - 216) * (↑u - 16 * ↑n) * (↑u - 16 * ↑n)) * (4 * ↑C3_MUL_S3) +
        (coeffZInt c4 (↑n - 291) * (16 - (↑u - 16 * ↑n)) * (16 - (↑u - 16 * ↑n)) * (16 - (↑u - 16 * ↑n)) +
          coeffZInt c4 (↑n - 290) * (3 * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) -
            96 * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) + 16384) +
          coeffZInt c4 (↑n - 289) * (-3 * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) +
            48 * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) + 768 * (↑u - 16 * ↑n) + 4096) +
          coeffZInt c4 (↑n - 288) * (↑u - 16 * ↑n) * (↑u - 16 * ↑n) * (↑u - 16 * ↑n)) * 4 := by
      dsimp only [fu_n]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hpoly_sub1 su hsu_le),
        Nat.cast_sub (hpoly_sub2 su hsu_le), Nat.cast_ofNat]
      rw [hc20, hc21, hc30, hc31, hc32, hc40, hc41, hc42, hc43, hsu_z, hdu_z]
      rw [hpoly1_z, hpoly2_z, ← mul_assoc (coeffZInt c4 _), ← mul_assoc (coeffZInt c4 _)]
    have hfv_eq : ((fv_n : ℕ) : ℤ) =
        (coeffZInt c2 (↑n - 145) * (16 - (↑v - 16 * ↑n)) + coeffZInt c2 (↑n - 144) * (↑v - 16 * ↑n)) * ↑C2_MUL_S3 +
        (coeffZInt c3 (↑n - 218) * (16 - (↑v - 16 * ↑n)) * (16 - (↑v - 16 * ↑n)) +
          coeffZInt c3 (↑n - 217) * (256 + 2 * (↑v - 16 * ↑n) * (16 - (↑v - 16 * ↑n))) +
          coeffZInt c3 (↑n - 216) * (↑v - 16 * ↑n) * (↑v - 16 * ↑n)) * (4 * ↑C3_MUL_S3) +
        (coeffZInt c4 (↑n - 291) * (16 - (↑v - 16 * ↑n)) * (16 - (↑v - 16 * ↑n)) * (16 - (↑v - 16 * ↑n)) +
          coeffZInt c4 (↑n - 290) * (3 * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) -
            96 * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) + 16384) +
          coeffZInt c4 (↑n - 289) * (-3 * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) +
            48 * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) + 768 * (↑v - 16 * ↑n) + 4096) +
          coeffZInt c4 (↑n - 288) * (↑v - 16 * ↑n) * (↑v - 16 * ↑n) * (↑v - 16 * ↑n)) * 4 := by
      dsimp only [fv_n]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hpoly_sub1 sv hsv_le),
        Nat.cast_sub (hpoly_sub2 sv hsv_le), Nat.cast_ofNat]
      rw [hc20, hc21, hc30, hc31, hc32, hc40, hc41, hc42, hc43, hsv_z, hdv_z]
      rw [hpoly1_z, hpoly2_z, ← mul_assoc (coeffZInt c4 _), ← mul_assoc (coeffZInt c4 _)]
    have herr_eq : ((err_n : ℕ) : ℤ) =
        (Int.natAbs (coeffZInt c3 (↑n - 218) - 2 * coeffZInt c3 (↑n - 217) + coeffZInt c3 (↑n - 216)) : ℤ) *
          (↑v - ↑u) * (↑v - ↑u) * ↑C3_MUL_S3 +
        48 * ((max (Int.natAbs (coeffZInt c4 (↑n - 291) - 2 * coeffZInt c4 (↑n - 290) + coeffZInt c4 (↑n - 289)))
          (Int.natAbs (coeffZInt c4 (↑n - 290) - 2 * coeffZInt c4 (↑n - 289) + coeffZInt c4 (↑n - 288))) : ℕ) : ℤ) *
          (↑v - ↑u) * (↑v - ↑u) := by
      dsimp only [err_n]
      rw [maxN_eq, habs_nat, habs_nat, habs_nat]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hvu_z, hc30, hc31, hc32, hc40, hc41, hc42, hc43]
      have e1 : (coeffZInt c3 (↑n - 218) + coeffZInt c3 (↑n - 216) - 2 * coeffZInt c3 (↑n - 217)) =
          coeffZInt c3 (↑n - 218) - 2 * coeffZInt c3 (↑n - 217) + coeffZInt c3 (↑n - 216) := by ring
      have e2 : (coeffZInt c4 (↑n - 291) + coeffZInt c4 (↑n - 289) - 2 * coeffZInt c4 (↑n - 290)) =
          coeffZInt c4 (↑n - 291) - 2 * coeffZInt c4 (↑n - 290) + coeffZInt c4 (↑n - 289) := by ring
      have e3 : (coeffZInt c4 (↑n - 290) + coeffZInt c4 (↑n - 288) - 2 * coeffZInt c4 (↑n - 289)) =
          coeffZInt c4 (↑n - 290) - 2 * coeffZInt c4 (↑n - 289) + coeffZInt c4 (↑n - 288) := by ring
      rw [e1, e2, e3]; simp only [mul_assoc]
    dsimp only
    rw [← hfu_eq, ← hfv_eq, ← herr_eq]
    have hmin_z : min (fu_n : ℤ) (fv_n : ℤ) = ((min fu_n fv_n : ℕ) : ℤ) := (Nat.cast_min fu_n fv_n).symm
    have hmax_z : max (fu_n : ℤ) (fv_n : ℤ) = ((max fu_n fv_n : ℕ) : ℤ) := (Nat.cast_max fu_n fv_n).symm
    rw [hmin_z, hmax_z]; simp only [Nat.cast_add]
  rw [hcell_eq] at hcell
  dsimp only at hcell
  rw [hres_def, minN_eq, maxN_eq]
  constructor
  · by_cases hle : err_n ≤ min fu_n fv_n
    · have hdiv_eq := hdivFloor_s3_aux (min fu_n fv_n) err_n hle
      have hR : (((min fu_n fv_n - err_n) / D_S3_S6 : ℕ) : ℝ) =
          ((divFloorZ (((min fu_n fv_n : ℕ) - (err_n : ℤ)) * 1000000) D_S3 : ℤ) : ℝ) := by
        rw [← hdiv_eq]; exact (Int.cast_natCast _).symm
      rw [hR]; exact hcell.1
    · have hzero : (min fu_n fv_n - err_n) / D_S3_S6 = 0 := by
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle), Nat.zero_div]
      rw [hzero]; simp only [Nat.cast_zero, zero_div]
      exact S3_bspline_nonneg c2 c3 c4 y
  · have hceil_le := hdivCeil_s3_aux (max fu_n fv_n + err_n)
    have hR : ((divCeilZ ((((max fu_n fv_n + err_n : ℕ) : ℤ)) * 1000000) D_S3 : ℤ) : ℝ) / 1000000 ≤
        ((divCeilN (max fu_n fv_n + err_n) D_S3_S6 : ℕ) : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hceil_le) (by norm_num)
    exact le_trans hcell.2 hR

lemma evalS3WinRange_spec (w2 w3 w4 b2 b3 b4 xlo xhi : ℕ) :
    ∀ k n0 acc,
      let res := evalS3WinRange w2 w3 w4 b2 b3 b4 xlo xhi k n0 acc
      (res.1 ≤ acc.1 ∧ acc.2 ≤ res.2) ∧
      ∀ n, n0 ≤ n → n < n0 + k →
        let u := max xlo (16 * n)
        let v := min xhi (16 * (n + 1))
        u ≤ v → res.1 ≤ (evalS3WinCell w2 w3 w4 b2 b3 b4 n u v).1 ∧
          (evalS3WinCell w2 w3 w4 b2 b3 b4 n u v).2 ≤ res.2 := by
  intro k
  induction k with
  | zero => intro n0 acc; exact ⟨⟨le_rfl, le_rfl⟩, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    intro n0 ⟨blo, bhi⟩
    unfold evalS3WinRange
    rw [maxN_eq, minN_eq]
    set u0 := max xlo (16 * n0)
    set v0 := min xhi (16 * (n0 + 1))
    set acc1 : ℕ × ℕ :=
      match Nat.ble u0 v0 with
      | true => (minN blo (evalS3WinCell w2 w3 w4 b2 b3 b4 n0 u0 v0).1,
                 maxN bhi (evalS3WinCell w2 w3 w4 b2 b3 b4 n0 u0 v0).2)
      | false => (blo, bhi)
    have hih := ih (n0 + 1) acc1
    have hacc1_le : acc1.1 ≤ blo ∧ bhi ≤ acc1.2 := by
      dsimp only [acc1]
      cases Nat.ble u0 v0 <;> simp [minN_eq, maxN_eq]
    refine ⟨⟨le_trans hih.1.1 hacc1_le.1, le_trans hacc1_le.2 hih.1.2⟩, fun n hn1 hn2 huv => ?_⟩
    by_cases hneq : n = n0
    · subst hneq
      have hble : Nat.ble u0 v0 = true := Nat.ble_eq.mpr huv
      have h1 : acc1.1 ≤ (evalS3WinCell w2 w3 w4 b2 b3 b4 n u0 v0).1 ∧
          (evalS3WinCell w2 w3 w4 b2 b3 b4 n u0 v0).2 ≤ acc1.2 := by
        dsimp only [acc1]; rw [hble]; simp [minN_eq, maxN_eq]
      exact ⟨le_trans hih.1.1 h1.1, le_trans h1.2 hih.1.2⟩
    · exact hih.2 n (by omega) (by omega) huv

lemma evalS3WinRange_sound (c2 c3 c4 : ℕ → ℕ)
    (hc2 : ∀ t < 1000, c2 t < 2 ^ W_POLY) (hc3 : ∀ t < 1000, c3 t < 2 ^ W_POLY)
    (hc4 : ∀ t < 1000, c4 t < 2 ^ W_POLY)
    {xlo xhi : ℕ} {y : ℝ}
    (hspan : xhi / 16 - xlo / 16 ≤ 8)
    (hy_lo : (xlo : ℝ) / 16 ≤ y) (hy_hi : y ≤ (xhi : ℝ) / 16) :
    let n_lo := xlo / 16
    let n_hi := xhi / 16
    let b2 := n_lo - 145
    let b3 := n_lo - 218
    let b4 := n_lo - 291
    let w2 := packPoly W_POLY 12 (fun k => if b2 + k < 1000 then c2 (b2 + k) else 0)
    let w3 := packPoly W_POLY 12 (fun k => if b3 + k < 1000 then c3 (b3 + k) else 0)
    let w4 := packPoly W_POLY 12 (fun k => if b4 + k < 1000 then c4 (b4 + k) else 0)
    let res := evalS3WinRange w2 w3 w4 b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo (1000000000000000000, 0)
    let S := S3_bspline (fun t => (c2 t : ℝ) / 10 ^ 8) (fun t => (c3 t : ℝ) / 10 ^ 12)
      (fun t => (c4 t : ℝ) / 10 ^ 16) y
    (res.1 : ℝ) / 1000000 ≤ S ∧ S ≤ (res.2 : ℝ) / 1000000 := by
  intro n_lo n_hi b2 b3 b4 w2 w3 w4 res S
  have hy_nn : (0 : ℝ) ≤ y := le_trans (by positivity) hy_lo
  have hfl_nn : 0 ≤ Int.floor y := Int.floor_nonneg.mpr hy_nn
  set n : ℕ := (Int.floor y).toNat
  have hn_cast : (n : ℝ) = (Int.floor y : ℝ) := by
    dsimp only [n]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hn_le : (n : ℝ) ≤ y := by rw [hn_cast]; exact Int.floor_le y
  have hy_lt : y < (n : ℝ) + 1 := by rw [hn_cast]; exact Int.lt_floor_add_one y
  have hn_lo_le : n_lo ≤ n := by
    have h1 : (n_lo : ℝ) ≤ (xlo : ℝ) / 16 := divFloorN_le xlo (by omega)
    have h2 : (n_lo : ℝ) < (n : ℝ) + 1 := by linarith
    have h3 : n_lo < n + 1 := by exact_mod_cast h2
    omega
  have hn_hi_ge : n ≤ n_hi := by
    have h1 : 16 * (n : ℝ) ≤ (xhi : ℝ) := by linarith
    have h2 : 16 * n ≤ xhi := by exact_mod_cast h1
    dsimp only [n_hi]; omega
  set u := max xlo (16 * n)
  set v := min xhi (16 * (n + 1))
  have hnu : 16 * n ≤ u := le_max_right _ _
  have hvn : v ≤ 16 * (n + 1) := min_le_right _ _
  have hy_u : (u : ℝ) / 16 ≤ y := by
    have : (u : ℝ) = max (xlo : ℝ) (16 * (n : ℝ)) := by dsimp only [u]; push_cast; rfl
    rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact max_le (by linarith) (by linarith)
  have hy_v : y ≤ (v : ℝ) / 16 := by
    have : (v : ℝ) = min (xhi : ℝ) (16 * ((n : ℝ) + 1)) := by dsimp only [v]; push_cast; rfl
    rw [this, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact le_min (by linarith) (by linarith)
  have huv : u ≤ v := by
    have : (u : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast this
  have hcell := evalS3WinCell_sound c2 c3 c4 hc2 hc3 hc4 hn_lo_le hn_hi_ge hspan hnu huv hvn hy_u hy_v
  have hrange := (evalS3WinRange_spec w2 w3 w4 b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
    (1000000000000000000, 0)).2 n hn_lo_le (by omega) huv
  have h1 : (res.1 : ℝ) / 1000000 ≤ ((evalS3WinCell w2 w3 w4 b2 b3 b4 n u v).1 : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.1) (by norm_num)
  have h2 : ((evalS3WinCell w2 w3 w4 b2 b3 b4 n u v).2 : ℝ) / 1000000 ≤ (res.2 : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.2) (by norm_num)
  exact ⟨le_trans h1 hcell.1, le_trans hcell.2 h2⟩

private lemma packS3Val_lt (a b : ℕ) (c : Bool) :
    minN a 1000000000 + (minN b 1000000000 <<< 32) +
      ((match c with | true => 1 | false => 0) <<< 64) < 2 ^ 66 := by
  simp only [minN_eq, Nat.shiftLeft_eq]
  have h1 : min a 1000000000 ≤ 1000000000 := min_le_right a 1000000000
  have h2 : min b 1000000000 ≤ 1000000000 := min_le_right b 1000000000
  cases c <;> dsimp only <;> omega

private lemma packS3Val_extract (span vlo vhi lo hi : ℕ)
    (hlo : lo = Nat.land (minN (vlo - 100) 1000000000 + (minN (vhi + 100) 1000000000 <<< 32) +
      ((match Nat.ble span 8 && Nat.ble (vlo - 100) (vhi + 100) && Nat.ble (vhi + 100) 1000000000 with
        | true => 1 | false => 0) <<< 64)) MASK32)
    (hhi : hi = Nat.land ((minN (vlo - 100) 1000000000 + (minN (vhi + 100) 1000000000 <<< 32) +
      ((match Nat.ble span 8 && Nat.ble (vlo - 100) (vhi + 100) && Nat.ble (vhi + 100) 1000000000 with
        | true => 1 | false => 0) <<< 64)) >>> 32) MASK32)
    (hok : Nat.beq (Nat.land ((minN (vlo - 100) 1000000000 + (minN (vhi + 100) 1000000000 <<< 32) +
      ((match Nat.ble span 8 && Nat.ble (vlo - 100) (vhi + 100) && Nat.ble (vhi + 100) 1000000000 with
        | true => 1 | false => 0) <<< 64)) >>> 64) 1) 1 = true) :
    span ≤ 8 ∧ lo = vlo - 100 ∧ hi = vhi + 100 ∧ lo ≤ hi ∧ hi ≤ 1000000000 := by
  have hbits : ∀ (a b c : ℕ), a ≤ 1000000000 → b ≤ 1000000000 → c ≤ 1 →
      let w := a + (b <<< 32) + (c <<< 64)
      Nat.land w MASK32 = a ∧ Nat.land (w >>> 32) MASK32 = b ∧ Nat.land (w >>> 64) 1 = c := by
    intro a b c ha hb hc w
    dsimp only [w, MASK32]
    have h1 : (1 : ℕ) = (1 <<< 1) - 1 := rfl
    rw [land_mask_eq_mod, land_mask_eq_mod, h1, land_mask_eq_mod]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  let okB := Nat.ble span 8 && Nat.ble (vlo - 100) (vhi + 100) && Nat.ble (vhi + 100) 1000000000
  have hb := hbits (minN (vlo - 100) 1000000000) (minN (vhi + 100) 1000000000)
    (match okB with | true => 1 | false => 0)
    (by rw [minN_eq]; exact min_le_right _ _)
    (by rw [minN_eq]; exact min_le_right _ _)
    (by cases okB <;> decide)
  dsimp only [okB] at hb
  rw [hb.2.2] at hok
  have hbool : okB = true := by
    cases hc : okB with
    | true => rfl
    | false => dsimp only [okB] at hc; rw [hc] at hok; simp at hok
  dsimp only [okB] at hbool
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbool
  rcases hbool with ⟨⟨hsp, hlh⟩, hcap⟩
  rw [hlo, hb.1, minN_eq, min_eq_left (by omega)]
  rw [hhi, hb.2.1, minN_eq, min_eq_left hcap]
  exact ⟨hsp, rfl, rfl, hlh, hcap⟩

private lemma s3_pack_ok_aux (tL tR : ℕ)
    (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ)) (qLoT qHiT : BTree (ℕ × ℕ × ℕ))
    (q : ℕ) (hq : q < 708)
    (hok1 : s3OkGet (mkS3P tL tR pLoT pHiT qLoT qHiT) q = true) :
    let s3P := mkS3P tL tR pLoT pHiT qLoT qHiT
    let xlo := 3 * tL - 16 * (73 + q)
    let xhi := 3 * tR - 16 * (72 + q)
    let n_lo := xlo / 16
    let n_hi := xhi / 16
    let b2 := n_lo - 145
    let b3 := n_lo - 218
    let b4 := n_lo - 291
    let pLo := BTree.get 10 pLoT q
    let qLo := BTree.get 10 qLoT (q + 1)
    let qGe228 := Nat.ble 228 q
    let w2l := (match qGe228 with | true => sliceWin12 pLo.2.1 b2 | false => 0) + 2 * sliceWin12 qLo.1 b2
    let w3l := (match qGe228 with | true => sliceWin12 pLo.2.2.1 b3 | false => 0) + 3 * sliceWin12 qLo.2.1 b3
    let w4l := (match qGe228 with | true => sliceWin12 pLo.2.2.2 b4 | false => 0) + 4 * sliceWin12 qLo.2.2 b4
    let vlo := (evalS3WinRange w2l w3l w4l b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo (1000000000000000000, 0)).1
    let pHi := BTree.get 10 pHiT (q + 1)
    let qHi := BTree.get 10 qHiT q
    let w2h := (match qGe228 with | true => sliceWin12 pHi.2.1 b2 | false => 0) + 2 * sliceWin12 qHi.1 b2
    let w3h := (match qGe228 with | true => sliceWin12 pHi.2.2.1 b3 | false => 0) + 3 * sliceWin12 qHi.2.1 b3
    let w4h := (match qGe228 with | true => sliceWin12 pHi.2.2.2 b4 | false => 0) + 4 * sliceWin12 qHi.2.2 b4
    let vhi := (evalS3WinRange w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo (1000000000000000000, 0)).2
    n_hi - n_lo ≤ 8 ∧ s3LoGet s3P q = vlo - 100 ∧ s3HiGet s3P q = vhi + 100 ∧
    s3LoGet s3P q ≤ s3HiGet s3P q ∧ s3HiGet s3P q ≤ 1000000000 := by
  let s3P := mkS3P tL tR pLoT pHiT qLoT qHiT
  have hval_lt : ∀ k < 708, packS3Val tL tR pLoT pHiT qLoT qHiT k < 2 ^ 66 := by
    intro k _
    unfold packS3Val; dsimp only
    exact packS3Val_lt _ _ _
  have hget : lane 66 s3P q = packS3Val tL tR pLoT pHiT qLoT qHiT q := by
    dsimp only [s3P, mkS3P]
    rw [lane_packStrictDC 66 708 _ 10 (by omega) hval_lt q, ite_eq_left hq]
  have heq_land : ∀ sh m, m ≤ 66 - sh → sh ≤ 66 →
      Nat.land (s3P >>> (66 * q + sh)) ((1 <<< m) - 1) =
      Nat.land ((lane 66 s3P q) >>> sh) ((1 <<< m) - 1) := by
    intro sh m hm hsh
    rw [land_mask_eq_mod, land_mask_eq_mod]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < m
    · simp only [decide_eq_true hj, Bool.true_and, lane_testBit]
      rw [decide_eq_true (by omega), Bool.true_and]
      have : 66 * q + sh + j = 66 * q + (sh + j) := by omega
      rw [this]
    · simp [hj]
  have hex1 : s3LoGet s3P q = Nat.land (packS3Val tL tR pLoT pHiT qLoT qHiT q) MASK32 := by
    unfold s3LoGet
    have := heq_land 0 32 (by omega) (by omega)
    simpa [MASK32, hget] using this
  have hex2 : s3HiGet s3P q = Nat.land ((packS3Val tL tR pLoT pHiT qLoT qHiT q) >>> 32) MASK32 := by
    unfold s3HiGet
    have := heq_land 32 32 (by omega) (by omega)
    simpa [MASK32, hget] using this
  have hex3 : s3OkGet s3P q = Nat.beq (Nat.land ((packS3Val tL tR pLoT pHiT qLoT qHiT q) >>> 64) 1) 1 := by
    unfold s3OkGet
    have := heq_land 64 1 (by omega) (by omega)
    simpa [hget] using congrArg (fun z => Nat.beq z 1) this
  change s3OkGet s3P q = true at hok1
  rw [hex3] at hok1
  unfold packS3Val at hex1 hex2 hok1
  dsimp only at hex1 hex2 hok1
  exact packS3Val_extract _ _ _ _ _ hex1 hex2 hok1

/-- Soundness of `mkS3P` and `checkS3Pos`: produces all `S3` fields of `CellRealBounds`. -/
lemma s3_bounds_of_check {tL tR aLoP aHiP pInfoP : ℕ}
    (htL : 4800 ≤ tL) (ht_le : tL ≤ tR)
    (ha_hi : ∀ q < 708, getPacked20 aLoP q ≤ 350000 ∧ getPacked20 aHiP q ≤ 350000)
    (hpInfo : PInfoSpec tL tR pInfoP)
    (hok :
      let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
      let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
      let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
      let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
      checkS3Pos tL tR pInfoP (mkS3P tL tR pLoT pHiT qLoT qHiT) = true) :
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
    let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
    let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
    let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
    let s3P := mkS3P tL tR pLoT pHiT qLoT qHiT
    let S3_lo := fun q => (s3LoGet s3P q : ℝ) / 1000000
    let S3_hi := fun q => (s3HiGet s3P q : ℝ) / 1000000
    let a_lo := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let a_hi := fun q => (getPacked20 aHiP q : ℝ) / 10000
    (∀ q < 708, s3LoGet s3P q ≤ s3HiGet s3P q ∧ s3HiGet s3P q ≤ 1000000000) ∧
    (∀ q < 708, 0 ≤ S3_lo q) ∧
    (∀ q < 708, ¬strictPartnerIn tL tR q → (1 / 10 ^ 9 : ℝ) ≤ S3_lo q) ∧
    (∀ q < 708, ∀ qp, isPartnerQ tL tR q qp → (1 / 10 ^ 9 : ℝ) ≤ S3_lo q + S3_lo qp) ∧
    (∀ q : ℕ, q < 708 → ∀ y : ℝ,
      ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
      y ≤ ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
      S3_lo q ≤ max 0 (S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 2 q)
        (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 3 q) (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 4 q) y - 1 / 10000)) ∧
    (∀ q : ℕ, q < 708 → ∀ y : ℝ,
      ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
      y ≤ ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
      S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 2 q)
        (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 3 q) (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 4 q) y + 1 / 10000 ≤ S3_hi q) := by
  intro pLoT qLoT pHiT qHiT s3P S3_lo S3_hi a_lo a_hi
  have hpLoT_def : pLoT = btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)) := rfl
  have hqLoT_def : qLoT = btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT) := rfl
  have hpHiT_def : pHiT = btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)) := rfl
  have hqHiT_def : qHiT = btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT) := rfl
  clear_value pLoT qLoT pHiT qHiT
  dsimp only at hok
  rw [← hpLoT_def, ← hqLoT_def, ← hpHiT_def, ← hqHiT_def] at hok
  have hall := (allRange_iff 708 _).mp hok
  have hok_q : ∀ q < 708, s3OkGet s3P q = true ∧
      (pInfoStrictP (getPacked40 pInfoP q) = true ∨ 1 ≤ s3LoGet s3P q) ∧
      (∀ qp, pInfoQpm (getPacked40 pInfoP q) ≤ qp → qp ≤ pInfoQpx (getPacked40 pInfoP q) →
        isPartnerN tL tR q qp = true → 1 ≤ s3LoGet s3P q + s3LoGet s3P qp) := by
    intro q hq
    have hq' := hall q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hq'
    rcases hq' with ⟨⟨h1, h2⟩, h3⟩
    rw [allIcc_iff] at h3
    refine ⟨h1, h2, fun qp hlo hhi hp => ?_⟩
    have hqp := h3 qp hlo hhi
    rw [hp] at hqp
    exact Nat.le_of_ble_eq_true hqp
  refine ⟨fun q hq => by
      have hpo := s3_pack_ok_aux tL tR pLoT pHiT qLoT qHiT q hq (hok_q q hq).1
      exact ⟨hpo.2.2.2.1, hpo.2.2.2.2⟩,
    fun q _ => by dsimp only [S3_lo]; positivity,
    fun q hq hns => ?_, fun q hq qp hqp => ?_, fun q hq y hy1 hy2 => ?_, fun q hq y hy1 hy2 => ?_⟩
  · have h2 := (hok_q q hq).2.1
    rcases h2 with hsp | h1
    · exact False.elim (hns ((hpInfo.hstrictP q hq).mp hsp))
    · dsimp only [S3_lo]
      have hR : (1 : ℝ) ≤ (s3LoGet s3P q : ℝ) := by exact_mod_cast h1
      linarith
  · have hbounds := hpInfo.hqpm_le q hq qp hqp
    have h1 := (hok_q q hq).2.2 qp hbounds.1 hbounds.2 ((isPartnerN_iff tL tR q qp).mpr hqp)
    dsimp only [S3_lo]
    have hR : (1 : ℝ) ≤ (s3LoGet s3P q : ℝ) + (s3LoGet s3P qp : ℝ) := by exact_mod_cast h1
    linarith
  · -- Lower bound `hS3_lo`
    have hpo := s3_pack_ok_aux tL tR pLoT pHiT qLoT qHiT q hq (hok_q q hq).1
    set xlo := 3 * tL - 16 * (73 + q)
    set xhi := 3 * tR - 16 * (72 + q)
    have hxlo_cast : ((xlo : ℕ) : ℝ) / 16 = ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (73 + q) ≤ 3 * tL := by omega
      dsimp only [xlo]; rw [Nat.cast_sub hge]; push_cast; ring
    have hxhi_cast : ((xhi : ℕ) : ℝ) / 16 = ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (72 + q) ≤ 3 * tR := by omega
      dsimp only [xhi]; rw [Nat.cast_sub hge]; push_cast; ring
    let cLo : ℕ → ℕ → ℕ := fun m t =>
      (if 228 ≤ q then polyP_nat (getPacked20 aLoP) m q t else 0) +
      m * polyQ_lo_nat (getPacked20 aLoP) m (q + 1) t
    have hcLo_lt : ∀ m, 2 ≤ m → m ≤ 4 → ∀ t < 1000, cLo m t < 2 ^ W_POLY := by
      intro m hm2 hm4 t _
      dsimp only [cLo]
      have h1 := polyP_nat_le (getPacked20 aLoP) (r := m) (u := q) (by omega) (fun k hk => (ha_hi k hk).1) t
      have h2 := polyQ_lo_nat_le (getPacked20 aLoP) (r := m) (by omega) (fun k hk => (ha_hi k hk).1) (q + 1) t
      have h3 : 20 * (708 * 350000) ^ m < 2 ^ W_POLY := by
        have hp : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h4 : 20 * (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      have h2m : m * polyQ_lo_nat (getPacked20 aLoP) m (q + 1) t ≤ 4 * (708 * 350000) ^ m :=
        Nat.mul_le_mul hm4 h2
      split_ifs <;> omega
    have hp_lo_spec := buildP_fast_spec (getPacked20 aLoP) (fun k hk => (ha_hi k hk).1) (u := q) (by omega)
    rw [← hpLoT_def] at hp_lo_spec
    have hq_lo_spec := buildQLo_fast_spec (getPacked20 aLoP) (fun k hk => (ha_hi k hk).1) (u0 := q + 1) (by omega)
    dsimp only at hq_lo_spec
    rw [← hpLoT_def, ← hqLoT_def] at hq_lo_spec
    have hwin_eq : ∀ m, 2 ≤ m → m ≤ 4 → ∀ b,
        (match Nat.ble 228 q with
          | true => sliceWin12 (packPoly W_POLY 1000 (polyP_nat (getPacked20 aLoP) m q)) b
          | false => 0) +
        m * sliceWin12 (packPoly W_POLY 1000 (polyQ_lo_nat (getPacked20 aLoP) m (q + 1))) b =
        packPoly W_POLY 12 (fun k => if b + k < 1000 then cLo m (b + k) else 0) := by
      intro m hm2 hm4 b
      have hp_lt : ∀ t < 1000, polyP_nat (getPacked20 aLoP) m q t < 2 ^ W_POLY := fun t _ => by
        have h1 := polyP_nat_le (getPacked20 aLoP) (r := m) (u := q) (by omega) (fun k hk => (ha_hi k hk).1) t
        have h2 : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h3 : (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      have hq_lt : ∀ t < 1000, polyQ_lo_nat (getPacked20 aLoP) m (q + 1) t < 2 ^ W_POLY := fun t _ => by
        have h1 := polyQ_lo_nat_le (getPacked20 aLoP) (r := m) (by omega) (fun k hk => (ha_hi k hk).1) (q + 1) t
        have h2 : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h3 : (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      rw [sliceWin12_eq_packPoly _ hp_lt b, sliceWin12_eq_packPoly _ hq_lt b, packPoly_smul]
      cases h228 : Nat.ble 228 q with
      | true =>
        have hge : 228 ≤ q := Nat.le_of_ble_eq_true h228
        rw [packPoly_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by dsimp only [cLo]; split_ifs <;> simp
      | false =>
        have hlt : ¬(228 ≤ q) := by have := lt_of_ble_eq_false h228; omega
        rw [zero_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by dsimp only [cLo]; split_ifs <;> simp
    have hsound := evalS3WinRange_sound (cLo 2) (cLo 3) (cLo 4) (y := y)
      (hcLo_lt 2 (by omega) (by omega)) (hcLo_lt 3 (by omega) (by omega)) (hcLo_lt 4 (by omega) (by omega))
      hpo.1 (by rwa [hxlo_cast]) (by rwa [hxhi_cast])
    dsimp only at hsound hpo
    rw [hp_lo_spec, hq_lo_spec] at hpo
    dsimp only at hpo
    rw [hwin_eq 2 (by omega) (by omega), hwin_eq 3 (by omega) (by omega), hwin_eq 4 (by omega) (by omega)] at hpo
    have hcast_c : ∀ m, 2 ≤ m → m ≤ 4 → ∀ t,
        ((cLo m t : ℕ) : ℝ) / 10 ^ (4 * m) = Erdos390Stage4ShellsCertEdge.polyC_lo a_lo m q t := by
      intro m hm2 hm4 t
      unfold cLo Erdos390Stage4ShellsCertEdge.polyC_lo
      have h10 : (10 : ℝ) ^ (4 * m) = (10000 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [h10, ← polyP_nat_cast (getPacked20 aLoP) m q t, ← polyQ_lo_nat_cast (getPacked20 aLoP) (by omega) (q + 1) t]
      split_ifs <;> push_cast <;> ring
    have hS3_eq : S3_bspline (fun t => (cLo 2 t : ℝ) / 10 ^ 8) (fun t => (cLo 3 t : ℝ) / 10 ^ 12)
        (fun t => (cLo 4 t : ℝ) / 10 ^ 16) y =
        S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 2 q)
          (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 3 q)
          (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 4 q) y := by
      have h2 : (fun t => (cLo 2 t : ℝ) / 10 ^ 8) = Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 2 q :=
        funext fun t => hcast_c 2 (by omega) (by omega) t
      have h3 : (fun t => (cLo 3 t : ℝ) / 10 ^ 12) = Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 3 q :=
        funext fun t => hcast_c 3 (by omega) (by omega) t
      have h4 : (fun t => (cLo 4 t : ℝ) / 10 ^ 16) = Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 4 q :=
        funext fun t => hcast_c 4 (by omega) (by omega) t
      rw [h2, h3, h4]
    rw [hS3_eq] at hsound
    dsimp only [S3_lo]
    rw [hpo.2.1]
    set vlo := (evalS3WinRange _ _ _ _ _ _ xlo xhi _ _ _).1
    by_cases hv : 100 ≤ vlo
    · have hsub : ((vlo - 100 : ℕ) : ℝ) / 1000000 = (vlo : ℝ) / 1000000 - 1 / 10000 := by
        rw [Nat.cast_sub hv]; push_cast; ring
      rw [hsub]
      exact le_trans (by linarith [hsound.1]) (le_max_right 0 _)
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero, zero_div]
      exact le_max_left 0 _
  · -- Upper bound `hS3_hi`
    have hpo := s3_pack_ok_aux tL tR pLoT pHiT qLoT qHiT q hq (hok_q q hq).1
    set xlo := 3 * tL - 16 * (73 + q)
    set xhi := 3 * tR - 16 * (72 + q)
    have hxlo_cast : ((xlo : ℕ) : ℝ) / 16 = ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (73 + q) ≤ 3 * tL := by omega
      dsimp only [xlo]; rw [Nat.cast_sub hge]; push_cast; ring
    have hxhi_cast : ((xhi : ℕ) : ℝ) / 16 = ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (72 + q) ≤ 3 * tR := by omega
      dsimp only [xhi]; rw [Nat.cast_sub hge]; push_cast; ring
    let cHi : ℕ → ℕ → ℕ := fun m t =>
      (if 228 ≤ q then polyP_nat (getPacked20 aHiP) m (q + 1) t else 0) +
      m * polyQ_hi_nat (getPacked20 aHiP) m q t
    have hcHi_lt : ∀ m, 2 ≤ m → m ≤ 4 → ∀ t < 1000, cHi m t < 2 ^ W_POLY := by
      intro m hm2 hm4 t _
      dsimp only [cHi]
      have h1 := polyP_nat_le (getPacked20 aHiP) (r := m) (u := q + 1) (by omega) (fun k hk => (ha_hi k hk).2) t
      have h2 := polyQ_hi_nat_le (getPacked20 aHiP) (r := m) (by omega) (fun k hk => (ha_hi k hk).2) q t
      have h3 : 20 * (708 * 350000) ^ m < 2 ^ W_POLY := by
        have hp : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h4 : 20 * (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      have h2m : m * polyQ_hi_nat (getPacked20 aHiP) m q t ≤ 4 * (708 * 350000) ^ m :=
        Nat.mul_le_mul hm4 h2
      split_ifs <;> omega
    have hp_hi_spec := buildP_fast_spec (getPacked20 aHiP) (fun k hk => (ha_hi k hk).2) (u := q + 1) (by omega)
    rw [← hpHiT_def] at hp_hi_spec
    have hq_hi_spec := buildQHi_fast_spec (getPacked20 aHiP) (fun k hk => (ha_hi k hk).2) (u0 := q) (by omega)
    dsimp only at hq_hi_spec
    rw [← hpHiT_def, ← hqHiT_def] at hq_hi_spec
    have hwin_eq : ∀ m, 2 ≤ m → m ≤ 4 → ∀ b,
        (match Nat.ble 228 q with
          | true => sliceWin12 (packPoly W_POLY 1000 (polyP_nat (getPacked20 aHiP) m (q + 1))) b
          | false => 0) +
        m * sliceWin12 (packPoly W_POLY 1000 (polyQ_hi_nat (getPacked20 aHiP) m q)) b =
        packPoly W_POLY 12 (fun k => if b + k < 1000 then cHi m (b + k) else 0) := by
      intro m hm2 hm4 b
      have hp_lt : ∀ t < 1000, polyP_nat (getPacked20 aHiP) m (q + 1) t < 2 ^ W_POLY := fun t _ => by
        have h1 := polyP_nat_le (getPacked20 aHiP) (r := m) (u := q + 1) (by omega) (fun k hk => (ha_hi k hk).2) t
        have h2 : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h3 : (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      have hq_lt : ∀ t < 1000, polyQ_hi_nat (getPacked20 aHiP) m q t < 2 ^ W_POLY := fun t _ => by
        have h1 := polyQ_hi_nat_le (getPacked20 aHiP) (r := m) (by omega) (fun k hk => (ha_hi k hk).2) q t
        have h2 : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
        have h3 : (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
        omega
      rw [sliceWin12_eq_packPoly _ hp_lt b, sliceWin12_eq_packPoly _ hq_lt b, packPoly_smul]
      cases h228 : Nat.ble 228 q with
      | true =>
        have hge : 228 ≤ q := Nat.le_of_ble_eq_true h228
        rw [packPoly_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by dsimp only [cHi]; split_ifs <;> simp
      | false =>
        have hlt : ¬(228 ≤ q) := by have := lt_of_ble_eq_false h228; omega
        rw [zero_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by dsimp only [cHi]; split_ifs <;> simp
    have hsound := evalS3WinRange_sound (cHi 2) (cHi 3) (cHi 4) (y := y)
      (hcHi_lt 2 (by omega) (by omega)) (hcHi_lt 3 (by omega) (by omega)) (hcHi_lt 4 (by omega) (by omega))
      hpo.1 (by rwa [hxlo_cast]) (by rwa [hxhi_cast])
    dsimp only at hsound hpo
    rw [hp_hi_spec, hq_hi_spec] at hpo
    dsimp only at hpo
    rw [hwin_eq 2 (by omega) (by omega), hwin_eq 3 (by omega) (by omega), hwin_eq 4 (by omega) (by omega)] at hpo
    have hcast_c : ∀ m, 2 ≤ m → m ≤ 4 → ∀ t,
        ((cHi m t : ℕ) : ℝ) / 10 ^ (4 * m) = Erdos390Stage4ShellsCertEdge.polyC_hi a_hi m q t := by
      intro m hm2 hm4 t
      unfold cHi Erdos390Stage4ShellsCertEdge.polyC_hi
      have h10 : (10 : ℝ) ^ (4 * m) = (10000 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [h10, ← polyP_nat_cast (getPacked20 aHiP) m (q + 1) t, ← polyQ_hi_nat_cast (getPacked20 aHiP) (by omega) q t]
      split_ifs <;> push_cast <;> ring
    have hS3_eq : S3_bspline (fun t => (cHi 2 t : ℝ) / 10 ^ 8) (fun t => (cHi 3 t : ℝ) / 10 ^ 12)
        (fun t => (cHi 4 t : ℝ) / 10 ^ 16) y =
        S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 2 q)
          (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 3 q)
          (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 4 q) y := by
      have h2 : (fun t => (cHi 2 t : ℝ) / 10 ^ 8) = Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 2 q :=
        funext fun t => hcast_c 2 (by omega) (by omega) t
      have h3 : (fun t => (cHi 3 t : ℝ) / 10 ^ 12) = Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 3 q :=
        funext fun t => hcast_c 3 (by omega) (by omega) t
      have h4 : (fun t => (cHi 4 t : ℝ) / 10 ^ 16) = Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 4 q :=
        funext fun t => hcast_c 4 (by omega) (by omega) t
      rw [h2, h3, h4]
    rw [hS3_eq] at hsound
    dsimp only [S3_hi]
    rw [hpo.2.2.1]; push_cast; linarith [hsound.2]

/-- Soundness of `m1FinNat` and `checkFinLo`: produces `hm1_fin_nn`, `hm1_fin_spec`, `hfin_lo`. -/
lemma fin_bounds_of_check {tL tR eta_num : ℕ} {brMRowT : BTree ℕ} {aLoP pInfoP : ℕ}
    (htL : 4800 ≤ tL) (ht_le : tL ≤ tR) (heta : eta_num ≤ 950)
    (ha_lo : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (hpInfo : PInfoSpec tL tR pInfoP)
    (hok :
      let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
      checkFinLo tL tR eta_num brMRowT aLoP pLoT pInfoP = true) :
    let m1_fin_lo := fun q => (m1FinNat tL tR brMRowT pInfoP q : ℝ) / 10000
    let a_lo := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    (∀ q, 228 ≤ q → q < 708 → 0 ≤ m1_fin_lo q) ∧
    (∀ q, 228 ≤ q → q < 708 →
      m1_fin_lo q = 0 ∨
      (16 * 72 < 3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) ∧
       3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) < 16 * (72 + (q : ℤ)) ∧
       ∀ qp, isPartnerQ tL tR q qp → qp < q → m1_fin_lo q ≤ brM (partnerRegOf q) qp)) ∧
    (∀ q : ℕ, 228 ≤ q → q < 708 → ∀ y : ℝ,
      ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
      y ≤ ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
      (1 / 1000 : ℝ) * (RstarQ q (losF q) + ErrFQ q) ≤
        (1 - (eta_num : ℝ) / 1000) * (a_lo q * (m1_fin_lo q +
          S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y) - 1 / 10000)) := by
  intro m1_fin_lo a_lo brM
  refine ⟨fun q _ _ => by dsimp only [m1_fin_lo]; positivity, ?_, ?_⟩
  · intro q hq228 hq708
    unfold m1_fin_lo m1FinNat
    cases hc : (Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (144 + 2 * q))) with
    | false => left; simp
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      set pw := getPacked40 pInfoP q
      set qpm := pInfoQpm pw
      set qpx := pInfoQpx pw
      set rk := partnerRegN q
      set rkRow := BTree.get 2 brMRowT rk
      let step := fun (st : Bool × ℕ) (qp : ℕ) =>
        match Nat.ble (qp + 1) q && isPartnerN tL tR q qp with
        | true =>
          let v := getPacked20 rkRow qp
          match st.1 with | true => (true, minN st.2 v) | false => (true, v)
        | false => (st.1, st.2)
      let P : ℕ → Bool × ℕ → Prop := fun cur st =>
        (st.1 = false → ∀ qp, qpm ≤ qp → qp < cur → qp < q → isPartnerQ tL tR q qp → False) ∧
        (st.1 = true → ∀ qp, qpm ≤ qp → qp < cur → qp < q → isPartnerQ tL tR q qp →
          st.2 ≤ getPacked20 rkRow qp)
      have h0 : P qpm (false, 350001) := ⟨fun _ _ h1 h2 => by omega, by simp⟩
      have hstep : ∀ i st, qpm ≤ i → i ≤ qpx → P i st → P (i + 1) (step st i) := by
        intro i ⟨fnd, acc⟩ h1 h2 ⟨hf0, hf1⟩
        dsimp only [step]
        cases hcond : (Nat.ble (i + 1) q && isPartnerN tL tR q i) with
        | false =>
          have hnot : ¬(i < q ∧ isPartnerQ tL tR q i) := by
            intro ⟨hiq, hip⟩
            have : (Nat.ble (i + 1) q && isPartnerN tL tR q i) = true := by
              simp only [Bool.and_eq_true, Nat.ble_eq]
              exact ⟨by omega, (isPartnerN_iff tL tR q i).mpr hip⟩
            rw [this] at hcond; exact Bool.noConfusion hcond
          refine ⟨fun h qp a b c d => ?_, fun h qp a b c d => ?_⟩
          · by_cases heq : qp = i
            · subst heq; exact hnot ⟨c, d⟩
            · exact hf0 h qp a (by omega) c d
          · by_cases heq : qp = i
            · subst heq; exact False.elim (hnot ⟨c, d⟩)
            · exact hf1 h qp a (by omega) c d
        | true =>
          simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
          cases fnd with
          | false =>
            refine ⟨by simp, fun _ qp a b c d => ?_⟩
            by_cases heq : qp = i
            · subst heq; exact le_rfl
            · exact False.elim (hf0 rfl qp a (by omega) c d)
          | true =>
            refine ⟨by simp, fun _ qp a b c d => ?_⟩
            rw [minN_eq]
            by_cases heq : qp = i
            · subst heq; exact min_le_right _ _
            · exact le_trans (min_le_left _ _) (hf1 rfl qp a (by omega) c d)
      have hind := foldIcc_ind qpm qpx (false, 350001) step P h0 hstep
      set res := foldIcc qpm qpx (false, 350001) step
      have hfold_eq : (foldIcc (pInfoQpm pw) (pInfoQpx pw) (false, 350001) fun (fnd, acc) qp =>
          match Nat.ble (qp + 1) q && isPartnerN tL tR q qp with
          | true =>
            let v := getPacked20 (BTree.get 2 brMRowT rk) qp
            match fnd with | true => (true, minN acc v) | false => (true, v)
          | false => (fnd, acc)) = res := rfl
      cases hres1 : res.1 with
      | false =>
        left
        dsimp only
        have hm1 : (match res.1 with | true => res.2 | false => 0) = 0 := by rw [hres1]
        change ((match res.1 with | true => res.2 | false => 0 : ℕ) : ℝ) / 10000 = 0
        rw [hm1]; simp
      | true =>
        right
        refine ⟨by omega, by omega, fun qp hqp hlt => ?_⟩
        have hqpb := hpInfo.hqpm_le q hq708 qp hqp
        have hle_res : res.2 ≤ getPacked20 rkRow qp := by
          have hpmx : qpm ≤ qpx := le_trans hqpb.1 hqpb.2
          exact (hind.2 hpmx).2 hres1 qp hqpb.1 (by dsimp only [qpx, pw]; omega) hlt hqp
        dsimp only [brM, brMGet]
        have hrk_eq : rk = (partnerRegOf q).1 := partnerRegN_eq q
        rw [← hrk_eq]
        change ((match res.1 with | true => res.2 | false => 0 : ℕ) : ℝ) / 10000 ≤ _
        rw [hres1]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_res) (by norm_num)
  · intro q hq228 hq708 y hy1 hy2
    have hq_ok := (allIcc_iff 228 707 _).mp hok q hq228 (by omega)
    simp only [Bool.and_eq_true, Nat.ble_eq] at hq_ok
    rcases hq_ok with ⟨⟨hspan, hprod_ge⟩, hineq⟩
    set ylo := 3 * tL - 16 * (73 + q)
    set yhi := 3 * tR - 16 * (72 + q)
    have hylo_cast : ((ylo : ℕ) : ℝ) / 16 = ((3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (73 + q) ≤ 3 * tL := by omega
      dsimp only [ylo]; rw [Nat.cast_sub hge]; push_cast; ring
    have hyhi_cast : ((yhi : ℕ) : ℝ) / 16 = ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 := by
      have hge : 16 * (72 + q) ≤ 3 * tR := by omega
      dsimp only [yhi]; rw [Nat.cast_sub hge]; push_cast; ring
    have hp_spec := buildP_fast_spec (getPacked20 aLoP) ha_lo (u := q) (by omega)
    have hp_lt : ∀ m, 2 ≤ m → m ≤ 4 → ∀ t < 1000, polyP_nat (getPacked20 aLoP) m q t < 2 ^ W_POLY := by
      intro m hm2 hm4 t _
      have h1 := polyP_nat_le (getPacked20 aLoP) (r := m) (u := q) (by omega) ha_lo t
      have h2 : (708 * 350000) ^ m ≤ (708 * 350000) ^ 4 := Nat.pow_le_pow_right (by norm_num) hm4
      have h3 : (708 * 350000) ^ 4 < 2 ^ W_POLY := by unfold W_POLY; norm_num
      omega
    have hsound := evalS3WinRange_sound
      (polyP_nat (getPacked20 aLoP) 2 q)
      (polyP_nat (getPacked20 aLoP) 3 q)
      (polyP_nat (getPacked20 aLoP) 4 q) (y := y)
      (hp_lt 2 (by omega) (by omega)) (hp_lt 3 (by omega) (by omega)) (hp_lt 4 (by omega) (by omega))
      hspan (by rwa [hylo_cast]) (by rwa [hyhi_cast])
    dsimp only at hsound hineq hprod_ge
    rw [hp_spec] at hineq hprod_ge
    dsimp only at hineq hprod_ge
    rw [sliceWin12_eq_packPoly _ (hp_lt 2 (by omega) (by omega)),
        sliceWin12_eq_packPoly _ (hp_lt 3 (by omega) (by omega)),
        sliceWin12_eq_packPoly _ (hp_lt 4 (by omega) (by omega))] at hineq hprod_ge
    have hS3_eq : S3_bspline (fun t => (polyP_nat (getPacked20 aLoP) 2 q t : ℝ) / 10 ^ 8)
        (fun t => (polyP_nat (getPacked20 aLoP) 3 q t : ℝ) / 10 ^ 12)
        (fun t => (polyP_nat (getPacked20 aLoP) 4 q t : ℝ) / 10 ^ 16) y =
        S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y := by
      have h2 : (fun t => (polyP_nat (getPacked20 aLoP) 2 q t : ℝ) / 10 ^ 8) = polyP a_lo 2 q :=
        funext fun t => by rw [← polyP_nat_cast (getPacked20 aLoP) 2 q t]; norm_num
      have h3 : (fun t => (polyP_nat (getPacked20 aLoP) 3 q t : ℝ) / 10 ^ 12) = polyP a_lo 3 q :=
        funext fun t => by rw [← polyP_nat_cast (getPacked20 aLoP) 3 q t]; norm_num
      have h4 : (fun t => (polyP_nat (getPacked20 aLoP) 4 q t : ℝ) / 10 ^ 16) = polyP a_lo 4 q :=
        funext fun t => by rw [← polyP_nat_cast (getPacked20 aLoP) 4 q t]; norm_num
      rw [h2, h3, h4]
    rw [hS3_eq] at hsound
    have hrstar := (rstarBoundsN_sound (q := q) (m := 2 * (72 + q)) (by omega) (by omega) (by omega)).2
    have hlos_eq : ((2 * (72 + q) : ℕ) : ℝ) / 2400 = losF q := by unfold losF; push_cast; ring
    rw [hlos_eq] at hrstar
    have herr := errFQHiN_sound hq708
    set vlo := (evalS3WinRange _ _ _ _ _ _ ylo yhi _ _ _).1
    set m1 := m1FinNat tL tR brMRowT pInfoP q
    set prod := (getPacked20 aLoP q * (m1 * 100 + vlo)) / 10000
    have hprod_le : (prod : ℝ) / 1000000 ≤ a_lo q * (m1_fin_lo q + (vlo : ℝ) / 1000000) := by
      have hfl := divFloorN_le (getPacked20 aLoP q * (m1 * 100 + vlo)) (by norm_num : 0 < 10000)
      have hfl' := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp only [a_lo, m1_fin_lo, prod, m1] at hfl' ⊢
      push_cast at hfl'
      linarith
    have hineq_R : ((rstarHiN q (2 * (72 + q)) + errFQHiN q : ℕ) : ℝ) ≤
        (((1000 - eta_num) * (prod - 100) : ℕ) : ℝ) := by exact_mod_cast hineq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hineq_R
    push_cast at hineq_R
    have ha_nn : 0 ≤ a_lo q := by dsimp only [a_lo]; positivity
    have h1me_nn : (0 : ℝ) ≤ 1 - (eta_num : ℝ) / 1000 := by
      have : (eta_num : ℝ) ≤ 950 := by exact_mod_cast heta
      linarith
    have hmul_S : a_lo q * (m1_fin_lo q + (vlo : ℝ) / 1000000) ≤
        a_lo q * (m1_fin_lo q + S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsound.1]) ha_nn
    nlinarith only [hrstar, herr, hineq_R, hprod_le, hmul_S, h1me_nn]

/-! #### Half-Cell SWAR `H34` Soundness -/

lemma packH34ColAux_spec :
    ∀ k cLo cHi ok accLo accHi,
      let res := packH34ColAux k cLo cHi ok accLo accHi
      res.1 = true →
      ok = true ∧
      (∀ s ≤ k,
        let dl := getPacked30 cLo s
        let dh := getPacked30 cHi s
        dl ≤ dh ∧ 100 ≤ dh ∧ dh ≤ 1000000000) ∧
      (let dl := getPacked30 cLo k
       let dh := getPacked30 cHi k
       res.2.2.2.1 = (if dl = 0 then 0 else (dl + 100) * D_H34_S6) ∧
       res.2.2.2.2 = (dh - 100) * D_H34_S6) ∧
      res.2.1 = (accLo <<< (6 * W_POLY * k)) +
        packPoly (6 * W_POLY) k (fun r =>
          let dl := getPacked30 cLo (k - 1 - r)
          if dl = 0 then 0 else (dl + 100) * D_H34_S6) ∧
      res.2.2.1 = (accHi <<< (6 * W_POLY * k)) +
        packPoly (6 * W_POLY) k (fun r => (getPacked30 cHi (k - 1 - r) - 100) * D_H34_S6) := by
  intro k
  induction k with
  | zero =>
    intro cLo cHi ok accLo accHi res hok
    dsimp only [res] at hok ⊢
    unfold packH34ColAux at hok ⊢
    dsimp only at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨hok0, hle⟩, h100⟩, hcap⟩
    have hdl : Nat.land cLo MASK30 = getPacked30 cLo 0 := by unfold getPacked30; simp
    have hdh : Nat.land cHi MASK30 = getPacked30 cHi 0 := by unfold getPacked30; simp
    refine ⟨hok0, fun s hs => by
      have hs0 : s = 0 := by omega
      subst hs0; rw [← hdl, ← hdh]; exact ⟨hle, h100, hcap⟩, ?_, by simp [packPoly], by simp [packPoly]⟩
    rw [← hdl, ← hdh]
    refine ⟨?_, rfl⟩
    cases h0 : Nat.beq (Nat.land cLo MASK30) 0 with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h0)]
    | false => rw [ite_eq_right (by intro heq; rw [heq] at h0; simp at h0)]
  | succ k ih =>
    intro cLo cHi ok accLo accHi res hok
    dsimp only [res] at hok ⊢
    unfold packH34ColAux at hok ⊢
    dsimp only at hok ⊢
    let vl := Nat.land cLo MASK30
    let vh := Nat.land cHi MASK30
    have hvl_eq : vl = getPacked30 cLo 0 := by dsimp only [vl]; unfold getPacked30; simp
    have hvh_eq : vh = getPacked30 cHi 0 := by dsimp only [vh]; unfold getPacked30; simp
    have hget_sh : ∀ x s, getPacked30 (x >>> 30) s = getPacked30 x (s + 1) := fun x s => by
      rw [getPacked30_eq, getPacked30_eq]
      have : 30 * 1 = 30 := rfl
      rw [← this, lane_shiftRight 30 x 1 s]
    have hstep_pack : ∀ (acc v : ℕ) (f : ℕ → ℕ),
        ((acc <<< (6 * W_POLY)) + v) <<< (6 * W_POLY * k) + packPoly (6 * W_POLY) k f =
        (acc <<< (6 * W_POLY * (k + 1))) +
          packPoly (6 * W_POLY) (k + 1) (fun r => if r = k then v else f r) := by
      intro acc v f
      unfold packPoly
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hsum : ∑ r ∈ Finset.range k, (if r = k then v else f r) * 2 ^ (6 * W_POLY * r) =
          ∑ r ∈ Finset.range k, f r * 2 ^ (6 * W_POLY * r) :=
        Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (by have := Finset.mem_range.mp hr; omega)]
      rw [hsum]
      simp only [Nat.shiftLeft_eq]
      rw [Nat.add_mul, Nat.mul_assoc, ← pow_add]
      have : 6 * W_POLY + 6 * W_POLY * k = 6 * W_POLY * (k + 1) := by ring
      rw [this]; ring
    cases h0 : Nat.beq (Nat.land cLo MASK30) 0 with
    | true =>
      rw [h0] at hok
      dsimp only at hok ⊢
      have hih := ih (cLo >>> 30) (cHi >>> 30)
        (ok && Nat.ble vl vh && Nat.ble 100 vh && Nat.ble vh 1000000000)
        ((accLo <<< (6 * W_POLY)) + 0) ((accHi <<< (6 * W_POLY)) + (vh - 100) * D_H34_S6) hok
      rcases hih with ⟨hok', hbounds, hdiag, hloV, hhiV⟩
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok'
      rcases hok' with ⟨⟨⟨hok0, hle0⟩, h1000⟩, hcap0⟩
      dsimp only [vl, vh] at hdiag hloV hhiV ⊢
      refine ⟨hok0, ?_, ?_, ?_, ?_⟩
      · intro s hs
        cases s with
        | zero => rw [← hvl_eq, ← hvh_eq]; exact ⟨hle0, h1000, hcap0⟩
        | succ s' => simpa only [hget_sh] using hbounds s' (by omega)
      · simpa only [hget_sh] using hdiag
      · rw [hloV, hstep_pack]
        congr 1; unfold packPoly
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp only
        have hrk := Finset.mem_range.mp hr
        by_cases hrek : r = k
        · subst hrek
          have h0' : getPacked30 cLo 0 = 0 := by rw [← hvl_eq]; exact Nat.eq_of_beq_eq_true h0
          rw [ite_eq_left rfl, show r + 1 - 1 - r = 0 by omega, ite_eq_left h0']
        · rw [ite_eq_right hrek, hget_sh]
          have : k - 1 - r + 1 = k + 1 - 1 - r := by omega
          rw [this]
      · rw [hhiV, hstep_pack]
        congr 1; unfold packPoly
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp only
        have hrk := Finset.mem_range.mp hr
        by_cases hrek : r = k
        · subst hrek
          rw [ite_eq_left rfl, show r + 1 - 1 - r = 0 by omega, show Nat.land cHi MASK30 = getPacked30 cHi 0 from hvh_eq]
        · rw [ite_eq_right hrek, hget_sh]
          have : k - 1 - r + 1 = k + 1 - 1 - r := by omega
          rw [this]
    | false =>
      rw [h0] at hok
      dsimp only at hok ⊢
      have hih := ih (cLo >>> 30) (cHi >>> 30)
        (ok && Nat.ble vl vh && Nat.ble 100 vh && Nat.ble vh 1000000000)
        ((accLo <<< (6 * W_POLY)) + (vl + 100) * D_H34_S6) ((accHi <<< (6 * W_POLY)) + (vh - 100) * D_H34_S6) hok
      rcases hih with ⟨hok', hbounds, hdiag, hloV, hhiV⟩
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok'
      rcases hok' with ⟨⟨⟨hok0, hle0⟩, h1000⟩, hcap0⟩
      dsimp only [vl, vh] at hdiag hloV hhiV ⊢
      refine ⟨hok0, ?_, ?_, ?_, ?_⟩
      · intro s hs
        cases s with
        | zero => rw [← hvl_eq, ← hvh_eq]; exact ⟨hle0, h1000, hcap0⟩
        | succ s' => simpa only [hget_sh] using hbounds s' (by omega)
      · simpa only [hget_sh] using hdiag
      · rw [hloV, hstep_pack]
        congr 1; unfold packPoly
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp only
        have hrk := Finset.mem_range.mp hr
        by_cases hrek : r = k
        · subst hrek
          have hne0 : getPacked30 cLo 0 ≠ 0 := by
            intro heq; rw [← hvl_eq] at heq; dsimp only [vl] at heq; rw [heq] at h0; simp at h0
          rw [ite_eq_left rfl, show r + 1 - 1 - r = 0 by omega, ite_eq_right hne0,
            show Nat.land cLo MASK30 = getPacked30 cLo 0 from hvl_eq]
        · rw [ite_eq_right hrek, hget_sh]
          have : k - 1 - r + 1 = k + 1 - 1 - r := by omega
          rw [this]
      · rw [hhiV, hstep_pack]
        congr 1; unfold packPoly
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp only
        have hrk := Finset.mem_range.mp hr
        by_cases hrek : r = k
        · subst hrek
          rw [ite_eq_left rfl, show r + 1 - 1 - r = 0 by omega, show Nat.land cHi MASK30 = getPacked30 cHi 0 from hvh_eq]
        · rw [ite_eq_right hrek, hget_sh]
          have : k - 1 - r + 1 = k + 1 - 1 - r := by omega
          rw [this]

lemma checkH34Chunks_sound (chk : ℕ → Bool) :
    ∀ fuel off last, checkH34Chunks fuel off last chk = true →
      ∀ n, off ≤ n → n ≤ last + 5 → ∃ o, chk o = true ∧ o ≤ n ∧ n < o + 6 := by
  intro fuel
  induction fuel with
  | zero => intro off last h; simp [checkH34Chunks] at h
  | succ fuel ih =>
    intro off last h n hn1 hn2
    unfold checkH34Chunks at h
    cases hle : Nat.ble last off with
    | true =>
      have hlo : last ≤ off := Nat.le_of_ble_eq_true hle
      rw [hle] at h
      exact ⟨last, h, by omega, by omega⟩
    | false =>
      have hlt : off < last := lt_of_ble_eq_false hle
      rw [hle] at h
      cases hc : chk off with
      | false => rw [hc] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [hc] at h
        by_cases hsmall : n < off + 6
        · exact ⟨off, hc, hn1, hsmall⟩
        · exact ih (off + 6) last h n (by omega) hn2

lemma lane_add_of_lt {W N x y : ℕ} (hx_lt : x < 2 ^ (W * N))
    (hsum : ∀ k < N, lane W x k + lane W y k < 2 ^ W) :
    ∀ k < N, lane W (x + y) k = lane W x k + lane W y k := by
  set y_lo := y % 2 ^ (W * N)
  set y_hi := y / 2 ^ (W * N)
  have hy_eq : y = y_lo + y_hi * 2 ^ (W * N) := by
    have := Nat.div_add_mod y (2 ^ (W * N))
    have hcomm := Nat.mul_comm (2 ^ (W * N)) (y / 2 ^ (W * N))
    dsimp only [y_lo, y_hi]; omega
  have hy_lo_lane : ∀ k < N, lane W y_lo k = lane W y k := by
    intro k hk
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane_testBit]
    by_cases hb : b < W
    · simp only [decide_eq_true hb, Bool.true_and]
      have hlt : W * k + b < W * N := by
        have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W (by omega)
        linarith [Nat.mul_add W k 1]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    · simp [hb]
  have hx_pack : x = packPoly W N (lane W x) := packPoly_eq_of_lt W N x hx_lt
  have hy_pack : y_lo = packPoly W N (lane W y) := by
    rw [packPoly_eq_of_lt W N y_lo (Nat.mod_lt y (Nat.two_pow_pos _))]
    unfold packPoly
    exact Finset.sum_congr rfl fun k hk => by rw [hy_lo_lane k (Finset.mem_range.mp hk)]
  have hxy_lo : x + y_lo = packPoly W N (fun k => lane W x k + lane W y k) := by
    calc x + y_lo = packPoly W N (lane W x) + packPoly W N (lane W y) := by rw [← hx_pack, ← hy_pack]
      _ = packPoly W N (fun k => lane W x k + lane W y k) := packPoly_add W N _ _
  have hxy_lt : x + y_lo < 2 ^ (W * N) := by
    rw [hxy_lo]; exact packPoly_lt W N _ hsum
  intro k hk
  have hmod : (x + y) % 2 ^ (W * N) = x + y_lo := by
    rw [hy_eq, ← Nat.add_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxy_lt]
  have hlane_mod : lane W (x + y) k = lane W (x + y_lo) k := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane_testBit]
    by_cases hb : b < W
    · simp only [decide_eq_true hb, Bool.true_and]
      have hlt : W * k + b < W * N := by
        have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W (by omega)
        linarith [Nat.mul_add W k 1]
      have htb := Nat.testBit_mod_two_pow (x + y) (W * N) (W * k + b)
      rw [hmod, decide_eq_true hlt, Bool.true_and] at htb
      exact htb.symm
    · simp [hb]
  rw [hlane_mod, hxy_lo, lane_packPoly W N _ hsum k, ite_eq_left hk]

lemma packPoly_stride6_eq (W cnt : ℕ) (f : ℕ → ℕ) (_hf : ∀ r < cnt, f r < 2 ^ W) :
    packPoly (6 * W) cnt f = packPoly W (6 * cnt) (fun k => if k % 6 = 0 then f (k / 6) else 0) := by
  unfold packPoly
  rw [show (∑ k ∈ Finset.range (6 * cnt), (if k % 6 = 0 then f (k / 6) else 0) * 2 ^ (W * k)) =
      ∑ k ∈ (Finset.range (6 * cnt)).filter (fun k => k % 6 = 0), f (k / 6) * 2 ^ (W * k) from by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp]
  refine Finset.sum_bij (fun r _ => 6 * r)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
    (fun r1 _ r2 _ h => by omega)
    (fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨h1, h2⟩
      have := Finset.mem_range.mp h1
      exact ⟨k / 6, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun r _ => by
      have hdiv : 6 * r / 6 = r := by omega
      have hmul : 6 * W * r = W * (6 * r) := by ring
      rw [hdiv, hmul])

lemma land_packPoly_prefix {W N M : ℕ} (hNM : N ≤ M) (f : ℕ → ℕ)
    (hf : ∀ k < M, f k < 2 ^ W) :
    Nat.land (packPoly W M f) ((1 <<< (W * N)) - 1) = packPoly W N f := by
  rw [land_mask_eq_mod]
  have hlt : packPoly W M f % 2 ^ (W * N) < 2 ^ (W * N) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [packPoly_eq_of_lt W N _ hlt]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN := Finset.mem_range.mp hk
  have hl : lane W (packPoly W M f % 2 ^ (W * N)) k = lane W (packPoly W M f) k := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane_testBit]
    by_cases hb : b < W
    · simp only [decide_eq_true hb, Bool.true_and]
      have hlt2 : W * k + b < W * N := by
        have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W (by omega)
        linarith [Nat.mul_add W k 1]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
    · simp [hb]
  rw [hl, lane_packPoly W M f hf k, ite_eq_left (by omega)]

private lemma hW_poly_ge2 : 2 ≤ W_POLY := by unfold W_POLY; omega
private lemma hW_poly_pos : 0 < W_POLY := by unfold W_POLY; omega
private lemma h6W_poly_pos : 0 < 6 * W_POLY := by unfold W_POLY; omega
private lemma h2_pow_W_sub1_lt : 2 ^ (W_POLY - 1) < 2 ^ W_POLY := by unfold W_POLY; norm_num
private lemma h2_pow_W_sub1_of_lt {x : ℕ} (hx : x < 2 ^ (W_POLY - 1)) : x < 2 ^ W_POLY :=
  lt_trans hx h2_pow_W_sub1_lt
private lemma h2_pow_W_sub_one_lt : 2 ^ W_POLY - 1 < 2 ^ W_POLY :=
  Nat.sub_lt (Nat.two_pow_pos W_POLY) (by decide)
private lemma h10_32_lt_Wsub1 : 10 ^ 32 < 2 ^ (W_POLY - 1) := by unfold W_POLY; norm_num
private lemma hlt_Wsub1_of_le29 {x : ℕ} (hx : x ≤ 10 ^ 31) : x < 2 ^ (W_POLY - 1) :=
  lt_of_le_of_lt (le_trans hx (by norm_num : 10 ^ 31 ≤ 10 ^ 32)) h10_32_lt_Wsub1
private lemma hlt_W_of_le29 {x : ℕ} (hx : x ≤ 10 ^ 31) : x < 2 ^ W_POLY :=
  h2_pow_W_sub1_of_lt (hlt_Wsub1_of_le29 hx)
private lemma hadd_lt_Wsub1 {a b : ℕ} (ha : a ≤ 10 ^ 31) (hb : b ≤ 10 ^ 31) :
    a + b < 2 ^ (W_POLY - 1) :=
  lt_of_le_of_lt (le_trans (Nat.add_le_add ha hb) (by norm_num : 10 ^ 31 + 10 ^ 31 ≤ 10 ^ 32))
    h10_32_lt_Wsub1
private lemma hadd_lt_W {a b : ℕ} (ha : a ≤ 10 ^ 31) (hb : b ≤ 10 ^ 31) :
    a + b < 2 ^ W_POLY :=
  h2_pow_W_sub1_of_lt (hadd_lt_Wsub1 ha hb)
private lemma h27_le_29 {x : ℕ} (hx : x ≤ 10 ^ 29) : x ≤ 10 ^ 31 :=
  le_trans hx (by norm_num : 10 ^ 29 ≤ 10 ^ 31)
private lemma hvF_bound_le29 {n : ℕ} (hn : n ≤ 1000000100) : n * D_H34_S6 ≤ 10 ^ 31 := by
  have h1 : n * D_H34_S6 ≤ 1000000100 * D_H34_S6 := Nat.mul_le_mul_right _ hn
  have h2 : 1000000100 * D_H34_S6 ≤ 10 ^ 31 := by unfold D_H34_S6; norm_num
  exact le_trans h1 h2
private lemma hg2_bound_le29 {x : ℕ} (hx : x ≤ 12 * (708 * 350000) ^ 2) : x ≤ 10 ^ 31 :=
  le_trans hx (by norm_num)
private lemma hg3_bound_le29 {x : ℕ} (hx : x ≤ 20 * (708 * 350000) ^ 3) : x ≤ 10 ^ 31 :=
  le_trans hx (by norm_num)

private lemma checkH34HalfSwar_half_to_H34 (g2 g3 vNat : ℕ → ℕ) (isHi : Bool) (r nb : ℕ) (isUpper : Bool) :
    let cg2 : ℕ → ℕ := fun nb => if 865 ≤ nb ∧ nb - 865 < 1000 then g2 (nb - 865) else 0
    let cg2' : ℕ → ℕ := fun nb => if 864 ≤ nb ∧ nb - 864 < 1000 then g2 (nb - 864) else 0
    let cg3_0 : ℕ → ℕ := fun nb => if 938 ≤ nb ∧ nb - 938 < 1000 then g3 (nb - 938) else 0
    let cg3_1 : ℕ → ℕ := fun nb => if 937 ≤ nb ∧ nb - 937 < 1000 then g3 (nb - 937) else 0
    let cg3_2 : ℕ → ℕ := fun nb => if 936 ≤ nb ∧ nb - 936 < 1000 then g3 (nb - 936) else 0
    let f0F : ℕ → ℕ := fun nb => (16 * C2_MUL_H34) * cg2 nb + 1024 * (cg3_0 nb + cg3_1 nb)
    let fhF : ℕ → ℕ := fun nb => (8 * C2_MUL_H34) * (cg2 nb + cg2' nb) + 256 * (cg3_0 nb + 6 * cg3_1 nb + cg3_2 nb)
    let f1F : ℕ → ℕ := fun nb => f0F (nb + 1)
    let epF : ℕ → ℕ := fun nb => 64 * (cg3_0 nb + cg3_2 nb)
    let enF : ℕ → ℕ := fun nb => 128 * cg3_1 nb
    let vF : ℕ → ℕ := fun r => vNat r * D_H34_S6
    (match (generalizing := false) isHi with
     | false =>
       match isUpper with
       | false =>
         vF r + epF nb ≤ f0F nb + enF nb ∧ vF r + enF nb ≤ f0F nb + epF nb ∧
         vF r + epF nb ≤ fhF nb + enF nb ∧ vF r + enF nb ≤ fhF nb + epF nb
       | true =>
         vF r + epF nb ≤ fhF nb + enF nb ∧ vF r + enF nb ≤ fhF nb + epF nb ∧
         vF r + epF nb ≤ f1F nb + enF nb ∧ vF r + enF nb ≤ f1F nb + epF nb
     | true =>
       match isUpper with
       | false =>
         f0F nb + epF nb ≤ vF r + enF nb ∧ f0F nb + enF nb ≤ vF r + epF nb ∧
         fhF nb + epF nb ≤ vF r + enF nb ∧ fhF nb + enF nb ≤ vF r + epF nb
       | true =>
         fhF nb + epF nb ≤ vF r + enF nb ∧ fhF nb + enF nb ≤ vF r + epF nb ∧
         f1F nb + epF nb ≤ vF r + enF nb ∧ f1F nb + enF nb ≤ vF r + epF nb) →
    let n : ℤ := (nb : ℤ) - 720
    let u : ℤ := if isUpper then 16 * n + 8 else 16 * n
    let v : ℤ := if isUpper then 16 * n + 16 else 16 * n + 8
    ∀ y : ℝ, (u : ℝ) / 16 ≤ y → y ≤ (v : ℝ) / 16 →
      let H := H34_bspline (fun t => (g2 t : ℝ) / 10 ^ 8) (fun t => (g3 t : ℝ) / 10 ^ 12) y
      match (generalizing := false) isHi with
      | false => (vNat r : ℝ) / 1000000 ≤ H
      | true => H ≤ (vNat r : ℝ) / 1000000 := by
  intro cg2 cg2' cg3_0 cg3_1 cg3_2 f0F fhF f1F epF enF vF hineqs n u v y hy1 hy2 H
  have hcell := evalH34CellInt_sound g2 g3 n u v
    (by dsimp only [u]; cases isUpper <;> omega)
    (by dsimp only [u, v]; cases isUpper <;> omega)
    (by dsimp only [v]; cases isUpper <;> omega) hy1 hy2
  have hc20_z : (cg2 nb : ℤ) = coeffZInt g2 (n - 145) := by
    dsimp only [cg2, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g2 k : ℤ)) (by omega)
  have hc21_z : (cg2' nb : ℤ) = coeffZInt g2 (n - 144) := by
    dsimp only [cg2', coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g2 k : ℤ)) (by omega)
  have hc30_z : (cg3_0 nb : ℤ) = coeffZInt g3 (n - 218) := by
    dsimp only [cg3_0, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g3 k : ℤ)) (by omega)
  have hc31_z : (cg3_1 nb : ℤ) = coeffZInt g3 (n - 217) := by
    dsimp only [cg3_1, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g3 k : ℤ)) (by omega)
  have hc32_z : (cg3_2 nb : ℤ) = coeffZInt g3 (n - 216) := by
    dsimp only [cg3_2, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g3 k : ℤ)) (by omega)
  have hc20p_z : (cg2 (nb + 1) : ℤ) = coeffZInt g2 (n - 144) := by
    dsimp only [cg2, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g2 k : ℤ)) (by omega)
  have hc30p_z : (cg3_0 (nb + 1) : ℤ) = coeffZInt g3 (n - 217) := by
    dsimp only [cg3_0, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g3 k : ℤ)) (by omega)
  have hc31p_z : (cg3_1 (nb + 1) : ℤ) = coeffZInt g3 (n - 216) := by
    dsimp only [cg3_1, coeffZInt, n]; split_ifs with h1 h2 <;> try omega
    · exact congrArg (fun k => (g3 k : ℤ)) (by omega)
  have herr_z : ((Int.natAbs (coeffZInt g3 (n - 218) - 2 * coeffZInt g3 (n - 217) + coeffZInt g3 (n - 216)) : ℤ) *
      (v - u) * (v - u)) = |(epF nb : ℤ) - (enF nb : ℤ)| := by
    have hvu : v - u = 8 := by dsimp only [u, v]; cases isUpper <;> simp
    rw [hvu, ← hc30_z, ← hc31_z, ← hc32_z, Int.natCast_natAbs]
    dsimp only [epF, enF]; push_cast
    have : ((cg3_0 nb : ℤ) - 2 * (cg3_1 nb : ℤ) + (cg3_2 nb : ℤ)) * 8 * 8 =
        64 * ((cg3_0 nb : ℤ) + (cg3_2 nb : ℤ)) - 128 * (cg3_1 nb : ℤ) := by ring
    rw [← abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 8), ← abs_mul, ← abs_mul, this]
  have hDH_eq : (D_H34 : ℤ) = (D_H34_S6 : ℤ) * 1000000 := by unfold D_H34 D_H34_S6; norm_num
  have hDH_pos : (0 : ℤ) < (D_H34 : ℤ) := by unfold D_H34; norm_num
  set su := u - 16 * n
  set sv := v - 16 * n
  set du := 16 - su
  set dv := 16 - sv
  set fu := (coeffZInt g2 (n - 145) * du + coeffZInt g2 (n - 144) * su) * (C2_MUL_H34 : ℤ) +
    (coeffZInt g3 (n - 218) * du * du + coeffZInt g3 (n - 217) * (256 + 2 * su * du) +
      coeffZInt g3 (n - 216) * su * su) * 4
  set fv := (coeffZInt g2 (n - 145) * dv + coeffZInt g2 (n - 144) * sv) * (C2_MUL_H34 : ℤ) +
    (coeffZInt g3 (n - 218) * dv * dv + coeffZInt g3 (n - 217) * (256 + 2 * sv * dv) +
      coeffZInt g3 (n - 216) * sv * sv) * 4
  set err := (Int.natAbs (coeffZInt g3 (n - 218) - 2 * coeffZInt g3 (n - 217) +
    coeffZInt g3 (n - 216)) : ℤ) * (v - u) * (v - u)
  have hfu_fv :
      (isUpper = false → fu = (f0F nb : ℤ) ∧ fv = (fhF nb : ℤ)) ∧
      (isUpper = true → fu = (fhF nb : ℤ) ∧ fv = (f1F nb : ℤ)) := by
    constructor
    · intro hU
      have hsu : su = 0 := by dsimp only [su, u]; rw [hU]; simp
      have hsv : sv = 8 := by dsimp only [sv, v]; rw [hU]; simp
      have hdu : du = 16 := by dsimp only [du]; omega
      have hdv : dv = 8 := by dsimp only [dv]; omega
      constructor
      · dsimp only [fu, f0F]; rw [hsu, hdu, ← hc20_z, ← hc30_z, ← hc31_z]; push_cast; ring
      · dsimp only [fv, fhF]; rw [hsv, hdv, ← hc20_z, ← hc21_z, ← hc30_z, ← hc31_z, ← hc32_z]; push_cast; ring
    · intro hU
      have hsu : su = 8 := by dsimp only [su, u]; rw [hU]; simp
      have hsv : sv = 16 := by dsimp only [sv, v]; rw [hU]; simp
      have hdu : du = 8 := by dsimp only [du]; omega
      have hdv : dv = 0 := by dsimp only [dv]; omega
      constructor
      · dsimp only [fu, fhF]; rw [hsu, hdu, ← hc20_z, ← hc21_z, ← hc30_z, ← hc31_z, ← hc32_z]; push_cast; ring
      · dsimp only [fv, f1F, f0F]; rw [hsv, hdv, ← hc20p_z, ← hc30p_z, ← hc31p_z]; push_cast; ring
  have heval1 : (evalH34CellInt g2 g3 n u v).1 = divFloorZ ((min fu fv - err) * 1000000) D_H34 := rfl
  have heval2 : (evalH34CellInt g2 g3 n u v).2 = divCeilZ ((max fu fv + err) * 1000000) D_H34 := rfl
  cases isHi with
  | false =>
    have hle_Z : (vF r : ℤ) ≤ min fu fv - err := by
      rw [herr_z]
      cases isUpper with
      | false =>
        rcases hfu_fv.1 rfl with ⟨h1, h2⟩
        rw [h1, h2]
        rcases hineqs with ⟨a1, a2, a3, a4⟩
        have : (vF r : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (f0F nb : ℤ) ∧
            (vF r : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (fhF nb : ℤ) := by
          constructor <;> (rw [add_comm, ← le_sub_iff_add_le, abs_le]; constructor <;> omega)
        exact le_sub_iff_add_le.mpr (le_min this.1 this.2)
      | true =>
        rcases hfu_fv.2 rfl with ⟨h1, h2⟩
        rw [h1, h2]
        rcases hineqs with ⟨a1, a2, a3, a4⟩
        have : (vF r : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (fhF nb : ℤ) ∧
            (vF r : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (f1F nb : ℤ) := by
          constructor <;> (rw [add_comm, ← le_sub_iff_add_le, abs_le]; constructor <;> omega)
        exact le_sub_iff_add_le.mpr (le_min this.1 this.2)
    have hmul_Z : (vNat r : ℤ) * (D_H34 : ℤ) ≤ (min fu fv - err) * 1000000 := by
      rw [hDH_eq]
      have hvF_z : (vF r : ℤ) = (vNat r : ℤ) * (D_H34_S6 : ℤ) := by dsimp only [vF]; push_cast; rfl
      have h1 := mul_le_mul_of_nonneg_right hle_Z (by norm_num : (0 : ℤ) ≤ 1000000)
      rw [hvF_z] at h1
      linarith only [h1]
    have hfl_ge : (vNat r : ℤ) ≤ (evalH34CellInt g2 g3 n u v).1 := by
      rw [heval1]; unfold divFloorZ
      exact Int.le_ediv_of_mul_le hDH_pos hmul_Z
    have hR : (vNat r : ℝ) / 1000000 ≤ (((evalH34CellInt g2 g3 n u v).1 : ℤ) : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hfl_ge) (by norm_num)
    exact le_trans hR hcell.1
  | true =>
    have hle_Z : max fu fv + err ≤ (vF r : ℤ) := by
      rw [herr_z]
      cases isUpper with
      | false =>
        rcases hfu_fv.1 rfl with ⟨h1, h2⟩
        rw [h1, h2]
        rcases hineqs with ⟨a1, a2, a3, a4⟩
        have : (f0F nb : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (vF r : ℤ) ∧
            (fhF nb : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (vF r : ℤ) := by
          constructor <;> (rw [add_comm, ← le_sub_iff_add_le, abs_le]; constructor <;> omega)
        exact add_le_of_le_sub_right (max_le (le_sub_right_of_add_le this.1) (le_sub_right_of_add_le this.2))
      | true =>
        rcases hfu_fv.2 rfl with ⟨h1, h2⟩
        rw [h1, h2]
        rcases hineqs with ⟨a1, a2, a3, a4⟩
        have : (fhF nb : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (vF r : ℤ) ∧
            (f1F nb : ℤ) + |(epF nb : ℤ) - (enF nb : ℤ)| ≤ (vF r : ℤ) := by
          constructor <;> (rw [add_comm, ← le_sub_iff_add_le, abs_le]; constructor <;> omega)
        exact add_le_of_le_sub_right (max_le (le_sub_right_of_add_le this.1) (le_sub_right_of_add_le this.2))
    have hmul_Z : (max fu fv + err) * 1000000 ≤ (vNat r : ℤ) * (D_H34 : ℤ) := by
      rw [hDH_eq]
      have hvF_z : (vF r : ℤ) = (vNat r : ℤ) * (D_H34_S6 : ℤ) := by dsimp only [vF]; push_cast; rfl
      have h1 := mul_le_mul_of_nonneg_right hle_Z (by norm_num : (0 : ℤ) ≤ 1000000)
      rw [hvF_z] at h1
      linarith only [h1]
    have hcl_le : (evalH34CellInt g2 g3 n u v).2 ≤ (vNat r : ℤ) := by
      rw [heval2]; unfold divCeilZ
      have h1 : (max fu fv + err) * 1000000 + (D_H34 : ℤ) - 1 < ((vNat r : ℤ) + 1) * (D_H34 : ℤ) := by
        linarith only [hmul_Z, hDH_pos]
      have h2 := Int.ediv_lt_of_lt_mul hDH_pos h1
      omega
    have hR : (((evalH34CellInt g2 g3 n u v).2 : ℤ) : ℝ) / 1000000 ≤ (vNat r : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcl_le) (by norm_num)
    exact le_trans hcell.2 hR

private lemma checkH34HalfSwar_masks {count : ℕ} (hcnt : count ≤ 118) :
    let M_k := (1 <<< (6 * count * W_POLY)) - 1
    let G_k := Nat.land GUARD_ALL_708 M_k
    let M_sp := Nat.land MASK6_118 M_k
    let G_sp := Nat.land GUARD6_118 M_k
    M_k = (1 <<< (W_POLY * (6 * count))) - 1 ∧
    G_k = packPoly W_POLY (6 * count) (fun _ => if true then 2 ^ (W_POLY - 1) else 0) ∧
    G_sp = packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then 2 ^ (W_POLY - 1) else 0) ∧
    M_sp = packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then 2 ^ W_POLY - 1 else 0) := by
  intro M_k G_k M_sp G_sp
  have hMk_eq : M_k = (1 <<< (W_POLY * (6 * count))) - 1 := by
    dsimp only [M_k]; rw [show 6 * count * W_POLY = W_POLY * (6 * count) by ring]
  refine ⟨hMk_eq, ?_, ?_, ?_⟩
  · dsimp only [G_k]; rw [hMk_eq]; unfold GUARD_ALL_708
    rw [guardMask_eq_packPoly W_POLY 708 hW_poly_pos]
    rw [land_packPoly_prefix (by omega) _ (fun _ _ => h2_pow_W_sub1_lt)]
    exact congrArg (packPoly W_POLY (6 * count)) (funext fun _ => rfl)
  · dsimp only [G_sp]; rw [hMk_eq]; unfold GUARD6_118 UNIT6_118
    have hU : unitMask (6 * W_POLY) 118 <<< (W_POLY - 1) =
        packPoly W_POLY 708 (fun k => if k % 6 == 0 then 2 ^ (W_POLY - 1) else 0) := by
      rw [unitMask_eq_packPoly (6 * W_POLY) 118 h6W_poly_pos]
      have hmul : packPoly (6 * W_POLY) 118 (fun _ => 1) <<< (W_POLY - 1) =
          packPoly (6 * W_POLY) 118 (fun _ => 2 ^ (W_POLY - 1)) := by
        rw [Nat.shiftLeft_eq]; unfold packPoly
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hmul, packPoly_stride6_eq W_POLY 118 _ (fun _ _ => h2_pow_W_sub1_lt)]
      unfold packPoly; refine Finset.sum_congr rfl fun k _ => by
        by_cases h0 : k % 6 = 0 <;> simp [h0]
    rw [hU, land_packPoly_prefix (by omega) _ (fun _ _ => by split_ifs; exact h2_pow_W_sub1_lt; exact Nat.two_pow_pos _)]
  · dsimp only [M_sp]; rw [hMk_eq]; unfold MASK6_118 UNIT6_118 MASK_POLY B_POLY
    have hM : unitMask (6 * W_POLY) 118 * ((1 <<< W_POLY) - 1) =
        packPoly W_POLY 708 (fun k => if k % 6 == 0 then 2 ^ W_POLY - 1 else 0) := by
      have hMP : (1 <<< W_POLY) - 1 = 2 ^ W_POLY - 1 := by rw [one_shiftLeft_eq]
      rw [hMP, unitMask_eq_packPoly (6 * W_POLY) 118 h6W_poly_pos]
      have hmul : packPoly (6 * W_POLY) 118 (fun _ => 1) * (2 ^ W_POLY - 1) =
          packPoly (6 * W_POLY) 118 (fun _ => 2 ^ W_POLY - 1) := by
        unfold packPoly; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hmul, packPoly_stride6_eq W_POLY 118 _ (fun _ _ => h2_pow_W_sub_one_lt)]
      unfold packPoly; refine Finset.sum_congr rfl fun k _ => by
        by_cases h0 : k % 6 = 0 <;> simp [h0]
    rw [hM, land_packPoly_prefix (by omega) _ (fun _ _ => by split_ifs; exact h2_pow_W_sub_one_lt; exact Nat.two_pow_pos _)]

lemma checkH34HalfSwar_sound (g2 g3 : ℕ → ℕ)
    (hg2 : ∀ t < 1000, g2 t ≤ 12 * (708 * 350000) ^ 2)
    (hg3 : ∀ t < 1000, g3 t ≤ 20 * (708 * 350000) ^ 3)
    {isHi : Bool} {count : ℕ} (hcnt : count ≤ 118)
    (vNat : ℕ → ℕ) (hvNat : ∀ r < count, vNat r ≤ 1000000100)
    {kLoB kHiB : ℕ} (hkLo_ge : 1 ≤ kLoB) (hk_le : kLoB ≤ kHiB)
    (hkHi_lt : kHiB / 2 + 6 * count ≤ 2000)
    (hok : checkH34HalfSwar (packPoly W_POLY 1000 g2) (packPoly W_POLY 1000 g3) isHi count
      (packPoly (6 * W_POLY) count (fun r => vNat r * D_H34_S6)) kLoB kHiB = true) :
    ∀ r < count, ∀ k, kLoB + 12 * r ≤ k → k ≤ kHiB + 12 * r →
      let n : ℤ := ((k / 2 : ℕ) : ℤ) - 720
      let u : ℤ := if k % 2 = 0 then 16 * n else 16 * n + 8
      let v : ℤ := if k % 2 = 0 then 16 * n + 8 else 16 * n + 16
      ∀ y : ℝ, (u : ℝ) / 16 ≤ y → y ≤ (v : ℝ) / 16 →
        let H := H34_bspline (fun t => (g2 t : ℝ) / 10 ^ 8) (fun t => (g3 t : ℝ) / 10 ^ 12) y
        match isHi with
        | false => (vNat r : ℝ) / 1000000 ≤ H
        | true => H ≤ (vNat r : ℝ) / 1000000 := by
  let vF : ℕ → ℕ := fun r => vNat r * D_H34_S6
  let G2 := packPoly W_POLY 1000 g2
  let G3 := packPoly W_POLY 1000 g3
  let vCol := packPoly (6 * W_POLY) count vF
  have hok : checkH34HalfSwar G2 G3 isHi count vCol kLoB kHiB = true := hok
  have hg2_lt : ∀ t < 1000, g2 t < 2 ^ W_POLY := fun t ht =>
    hlt_W_of_le29 (hg2_bound_le29 (hg2 t ht))
  have hg3_lt : ∀ t < 1000, g3 t < 2 ^ W_POLY := fun t ht =>
    hlt_W_of_le29 (hg3_bound_le29 (hg3 t ht))
  have hvF_le29 : ∀ r < count, vF r ≤ 10 ^ 31 := fun r hr =>
    hvF_bound_le29 (hvNat r hr)
  have hvF_lt : ∀ r < count, vF r < 2 ^ (W_POLY - 1) := fun r hr =>
    hlt_Wsub1_of_le29 (hvF_le29 r hr)
  let c2_0 := G2 <<< (865 * W_POLY)
  let c2_1 := G2 <<< (864 * W_POLY)
  let c3_0 := G3 <<< (938 * W_POLY)
  let c3_1 := G3 <<< (937 * W_POLY)
  let c3_2 := G3 <<< (936 * W_POLY)
  let F0 := c2_0 * (16 * C2_MUL_H34) + (c3_0 + c3_1) * 1024
  let Fh := (c2_0 + c2_1) * (8 * C2_MUL_H34) + (c3_0 + c3_1 * 6 + c3_2) * 256
  let F1 := F0 >>> W_POLY
  let Epos := (c3_0 + c3_2) * 64
  let Eneg := c3_1 * 128
  let cg2 : ℕ → ℕ := fun nb => if 865 ≤ nb ∧ nb - 865 < 1000 then g2 (nb - 865) else 0
  let cg2' : ℕ → ℕ := fun nb => if 864 ≤ nb ∧ nb - 864 < 1000 then g2 (nb - 864) else 0
  let cg3_0 : ℕ → ℕ := fun nb => if 938 ≤ nb ∧ nb - 938 < 1000 then g3 (nb - 938) else 0
  let cg3_1 : ℕ → ℕ := fun nb => if 937 ≤ nb ∧ nb - 937 < 1000 then g3 (nb - 937) else 0
  let cg3_2 : ℕ → ℕ := fun nb => if 936 ≤ nb ∧ nb - 936 < 1000 then g3 (nb - 936) else 0
  have hsh_pack : ∀ (f : ℕ → ℕ) (hf : ∀ t < 1000, f t < 2 ^ W_POLY) (s : ℕ) (M : ℕ),
      s + 1000 ≤ M →
      packPoly W_POLY 1000 f <<< (s * W_POLY) =
        packPoly W_POLY M (fun nb => if s ≤ nb ∧ nb - s < 1000 then f (nb - s) else 0) := by
    intro f hf s M hM
    have hlt : packPoly W_POLY 1000 f <<< (s * W_POLY) < 2 ^ (W_POLY * M) := by
      rw [Nat.shiftLeft_eq]
      have h1 := packPoly_lt W_POLY 1000 f hf
      have h2 : 2 ^ (W_POLY * 1000) * 2 ^ (s * W_POLY) = 2 ^ (W_POLY * (1000 + s)) := by
        rw [← pow_add, Nat.mul_comm s W_POLY, ← Nat.mul_add]
      have h3 : 2 ^ (W_POLY * (1000 + s)) ≤ 2 ^ (W_POLY * M) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left W_POLY (by omega))
      calc packPoly W_POLY 1000 f * 2 ^ (s * W_POLY)
          < 2 ^ (W_POLY * 1000) * 2 ^ (s * W_POLY) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ ≤ 2 ^ (W_POLY * M) := by omega
    rw [packPoly_eq_of_lt W_POLY M _ hlt]
    refine Finset.sum_congr rfl fun nb _ => ?_
    have hcomm : s * W_POLY = W_POLY * s := Nat.mul_comm s W_POLY
    rw [hcomm, lane_shiftLeft W_POLY _ s nb, lane_packPoly W_POLY 1000 f hf (nb - s)]
    split_ifs <;> simp_all
  have hc20_p : c2_0 = packPoly W_POLY 2000 cg2 := hsh_pack g2 hg2_lt 865 2000 (by omega)
  have hc21_p : c2_1 = packPoly W_POLY 2000 cg2' := hsh_pack g2 hg2_lt 864 2000 (by omega)
  have hc30_p : c3_0 = packPoly W_POLY 2000 cg3_0 := hsh_pack g3 hg3_lt 938 2000 (by omega)
  have hc31_p : c3_1 = packPoly W_POLY 2000 cg3_1 := hsh_pack g3 hg3_lt 937 2000 (by omega)
  have hc32_p : c3_2 = packPoly W_POLY 2000 cg3_2 := hsh_pack g3 hg3_lt 936 2000 (by omega)
  let f0F : ℕ → ℕ := fun nb => (16 * C2_MUL_H34) * cg2 nb + 1024 * (cg3_0 nb + cg3_1 nb)
  let fhF : ℕ → ℕ := fun nb => (8 * C2_MUL_H34) * (cg2 nb + cg2' nb) + 256 * (cg3_0 nb + 6 * cg3_1 nb + cg3_2 nb)
  let f1F : ℕ → ℕ := fun nb => f0F (nb + 1)
  let epF : ℕ → ℕ := fun nb => 64 * (cg3_0 nb + cg3_2 nb)
  let enF : ℕ → ℕ := fun nb => 128 * cg3_1 nb
  have hbound_terms : ∀ nb,
      f0F nb ≤ 10 ^ 31 ∧ fhF nb ≤ 10 ^ 31 ∧ f1F nb ≤ 10 ^ 31 ∧ epF nb ≤ 10 ^ 29 ∧ enF nb ≤ 10 ^ 29 := by
    intro nb
    have h2 : ∀ x, cg2 x ≤ 12 * (708 * 350000) ^ 2 := fun x => by
      dsimp only [cg2]; split_ifs with h; exact hg2 _ h.2; exact Nat.zero_le _
    have h2' : ∀ x, cg2' x ≤ 12 * (708 * 350000) ^ 2 := fun x => by
      dsimp only [cg2']; split_ifs with h; exact hg2 _ h.2; exact Nat.zero_le _
    have h30 : ∀ x, cg3_0 x ≤ 20 * (708 * 350000) ^ 3 := fun x => by
      dsimp only [cg3_0]; split_ifs with h; exact hg3 _ h.2; exact Nat.zero_le _
    have h31 : ∀ x, cg3_1 x ≤ 20 * (708 * 350000) ^ 3 := fun x => by
      dsimp only [cg3_1]; split_ifs with h; exact hg3 _ h.2; exact Nat.zero_le _
    have h32 : ∀ x, cg3_2 x ≤ 20 * (708 * 350000) ^ 3 := fun x => by
      dsimp only [cg3_2]; split_ifs with h; exact hg3 _ h.2; exact Nat.zero_le _
    have h1 := h2 nb; have h1' := h2' nb; have h1p := h2 (nb + 1)
    have h3a := h30 nb; have h3b := h31 nb; have h3c := h32 nb
    have h3ap := h30 (nb + 1); have h3bp := h31 (nb + 1)
    dsimp only [f0F, fhF, f1F, epF, enF]
    unfold C2_MUL_H34
    norm_num at h1 h1' h1p h3a h3b h3c h3ap h3bp ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hF0_p : F0 = packPoly W_POLY 2000 f0F := by
    dsimp only [F0]
    rw [Nat.mul_comm c2_0, Nat.mul_comm (c3_0 + c3_1),
      hc20_p, hc30_p, hc31_p, packPoly_add, packPoly_smul, packPoly_smul, packPoly_add]
  have hFh_p : Fh = packPoly W_POLY 2000 fhF := by
    dsimp only [Fh]
    rw [Nat.mul_comm (c2_0 + c2_1), Nat.mul_comm c3_1 6, Nat.mul_comm (c3_0 + 6 * c3_1 + c3_2),
      hc20_p, hc21_p, hc30_p, hc31_p, hc32_p, packPoly_add, packPoly_smul, packPoly_smul,
      packPoly_add, packPoly_add, packPoly_smul, packPoly_add]
  have hEpos_p : Epos = packPoly W_POLY 2000 epF := by
    dsimp only [Epos]
    rw [Nat.mul_comm (c3_0 + c3_2), hc30_p, hc32_p, packPoly_add, packPoly_smul]
  have hEneg_p : Eneg = packPoly W_POLY 2000 enF := by
    dsimp only [Eneg]
    rw [Nat.mul_comm c3_1, hc31_p, packPoly_smul]
  have hlane_F0 : ∀ nb, lane W_POLY F0 nb = f0F nb := fun nb => by
    rw [hF0_p, lane_packPoly W_POLY 2000 f0F (fun j _ => hlt_W_of_le29 (hbound_terms j).1)]
    split_ifs with hlt
    · rfl
    · dsimp only [f0F, cg2, cg3_0, cg3_1]; split_ifs <;> omega
  have hlane_Fh : ∀ nb, lane W_POLY Fh nb = fhF nb := fun nb => by
    rw [hFh_p, lane_packPoly W_POLY 2000 fhF (fun j _ => hlt_W_of_le29 (hbound_terms j).2.1)]
    split_ifs with hlt
    · rfl
    · dsimp only [fhF, cg2, cg2', cg3_0, cg3_1, cg3_2]; split_ifs <;> omega
  have hlane_F1 : ∀ nb, lane W_POLY F1 nb = f1F nb := fun nb => by
    dsimp only [F1]
    rw [show F0 >>> W_POLY = F0 >>> (W_POLY * 1) from by rw [Nat.mul_one], lane_shiftRight W_POLY F0 1 nb]
    exact hlane_F0 (nb + 1)
  have hlane_Ep : ∀ nb, lane W_POLY Epos nb = epF nb := fun nb => by
    rw [hEpos_p, lane_packPoly W_POLY 2000 epF (fun j _ => hlt_W_of_le29 (h27_le_29 (hbound_terms j).2.2.2.1))]
    split_ifs with hlt
    · rfl
    · dsimp only [epF, cg3_0, cg3_2]; split_ifs <;> omega
  have hlane_En : ∀ nb, lane W_POLY Eneg nb = enF nb := fun nb => by
    rw [hEneg_p, lane_packPoly W_POLY 2000 enF (fun j _ => hlt_W_of_le29 (h27_le_29 (hbound_terms j).2.2.2.2))]
    split_ifs with hlt
    · rfl
    · dsimp only [enF, cg3_1]; split_ifs <;> omega
  have hF0_lt2000 : F0 < 2 ^ (W_POLY * 2000) := by
    rw [hF0_p]; exact packPoly_lt W_POLY 2000 f0F (fun j _ => hlt_W_of_le29 (hbound_terms j).1)
  have hFh_lt2000 : Fh < 2 ^ (W_POLY * 2000) := by
    rw [hFh_p]; exact packPoly_lt W_POLY 2000 fhF (fun j _ => hlt_W_of_le29 (hbound_terms j).2.1)
  have hF1_p : F1 = packPoly W_POLY 2000 f1F := by
    have hlt : F1 < 2 ^ (W_POLY * 2000) := by
      dsimp only [F1]; rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hF0_lt2000
    rw [packPoly_eq_of_lt W_POLY 2000 F1 hlt]
    unfold packPoly; exact Finset.sum_congr rfl fun nb _ => by rw [hlane_F1 nb]
  have hF1_lt2000 : F1 < 2 ^ (W_POLY * 2000) := by
    rw [hF1_p]; exact packPoly_lt W_POLY 2000 f1F (fun j _ => hlt_W_of_le29 (hbound_terms j).2.2.1)
  have hEpos_lt2000 : Epos < 2 ^ (W_POLY * 2000) := by
    rw [hEpos_p]; exact packPoly_lt W_POLY 2000 epF (fun j _ => hlt_W_of_le29 (h27_le_29 (hbound_terms j).2.2.2.1))
  have hEneg_lt2000 : Eneg < 2 ^ (W_POLY * 2000) := by
    rw [hEneg_p]; exact packPoly_lt W_POLY 2000 enF (fun j _ => hlt_W_of_le29 (h27_le_29 (hbound_terms j).2.2.2.2))
  -- Direct lane formulas for `F0_pN`, `F0_pP`, `Fh_pN`, `Fh_pP`, `F1_pN`, `F1_pP` shifted by `o * W_POLY`:
  have hlane_XY : ∀ (X Y : ℕ) (fx fy : ℕ → ℕ),
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, lane W_POLY Y nb = fy nb) →
      (∀ nb, fx nb + fy nb < 2 ^ W_POLY) →
      X < 2 ^ (W_POLY * 2000) →
      ∀ o j, o + j < 2000 → lane W_POLY ((X + Y) >>> (o * W_POLY)) j = fx (o + j) + fy (o + j) := by
    intro X Y fx fy hX hY hsum hX_lt o j hoj
    have hcomm : o * W_POLY = W_POLY * o := Nat.mul_comm o W_POLY
    rw [hcomm, lane_shiftRight W_POLY (X + Y) o j, Nat.add_comm j o]
    have hl := lane_add_of_lt (W := W_POLY) (N := 2000) (y := Y) hX_lt (fun k _ => by rw [hX k, hY k]; exact hsum k) (o + j) hoj
    rw [hl, hX, hY]
  have hXAdd_lane : ∀ (X Y : ℕ) (fx fy : ℕ → ℕ),
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, lane W_POLY Y nb = fy nb) →
      (∀ nb, fx nb + fy nb < 2 ^ W_POLY) →
      X < 2 ^ (W_POLY * 2000) → Y < 2 ^ (W_POLY * 2000) →
      ∀ nb, lane W_POLY (X + Y) nb = fx nb + fy nb := by
    intro X Y fx fy hX hY hsum hX_lt hY_lt nb
    by_cases h2000 : nb < 2000
    · have hl := lane_add_of_lt (W := W_POLY) (N := 2000) (y := Y) hX_lt (fun k _ => by rw [hX k, hY k]; exact hsum k) nb h2000
      rw [hl, hX, hY]
    · have hpack : X + Y = packPoly W_POLY 2000 (fun k => fx k + fy k) := by
        rw [packPoly_eq_of_lt W_POLY 2000 X hX_lt, packPoly_eq_of_lt W_POLY 2000 Y hY_lt, packPoly_add]
        exact congrArg (packPoly W_POLY 2000) (funext fun k => by rw [hX k, hY k])
      have hlt2000 : X + Y < 2 ^ (W_POLY * 2000) := by
        rw [hpack]; exact packPoly_lt W_POLY 2000 _ (fun k _ => hsum k)
      have hpow_le : 2 ^ (W_POLY * 2000) ≤ 2 ^ (W_POLY * nb) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left W_POLY (by omega))
      have hzero : lane W_POLY (X + Y) nb = 0 := by
        unfold lane; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hlt2000 hpow_le)]; simp
      have hX0 : fx nb = 0 := by
        rw [← hX nb]; unfold lane; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hX_lt hpow_le)]; simp
      have hY0 : fy nb = 0 := by
        rw [← hY nb]; unfold lane; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hY_lt hpow_le)]; simp
      omega
  -- Unpack `checkH34HalfSwar` checks (`okMain`, `okLoEdge`, `okHiEdge`).
  unfold checkH34HalfSwar at hok
  dsimp only at hok
  let M_k := (1 <<< (6 * count * W_POLY)) - 1
  let G_k := Nat.land GUARD_ALL_708 M_k
  let vSm := vCol * SMEAR6_POLY
  let nFullLo := (kLoB + 1) / 2
  let nFullHi := (kHiB - 1) / 2
  let M_sp := Nat.land MASK6_118 M_k
  let G_sp := Nat.land GUARD6_118 M_k
  have hmasks := checkH34HalfSwar_masks hcnt
  have hMk_eq : M_k = (1 <<< (W_POLY * (6 * count))) - 1 := hmasks.1
  have hGk_eq : G_k = packPoly W_POLY (6 * count) (fun _ => if true then 2 ^ (W_POLY - 1) else 0) := hmasks.2.1
  have hGsp_eq : G_sp = packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then 2 ^ (W_POLY - 1) else 0) := hmasks.2.2.1
  have hMsp_eq : M_sp = packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then 2 ^ W_POLY - 1 else 0) := hmasks.2.2.2
  have hvCol_eq : vCol = packPoly W_POLY (6 * count) (fun k => if k % 6 = 0 then vF (k / 6) else 0) := by
    dsimp only [vCol]
    exact packPoly_stride6_eq W_POLY count vF (fun r hr => h2_pow_W_sub1_of_lt (hvF_lt r hr))
  have hvSm_eq : vSm = packPoly W_POLY (6 * count) (fun k => vF (k / 6)) := by
    dsimp only [vSm, vCol, SMEAR6_POLY]
    exact smear6_eq_packPoly W_POLY count hW_poly_pos vF
  have hvCol_lt : vCol < 2 ^ (W_POLY * (6 * count)) := by
    rw [hvCol_eq]
    exact packPoly_lt W_POLY (6 * count) _ fun k hk => by
      split_ifs with h0
      · exact h2_pow_W_sub1_of_lt (hvF_lt (k / 6) (by omega))
      · exact Nat.two_pow_pos _
  have hvSm_lt : vSm < 2 ^ (W_POLY * (6 * count)) := by
    rw [hvSm_eq]
    exact packPoly_lt W_POLY (6 * count) _ fun k hk =>
      h2_pow_W_sub1_of_lt (hvF_lt (k / 6) (by omega))
  -- Helper for extracting `lane W_POLY (Nat.land (X >>> (o * W_POLY)) M_k) j` and `M_sp`:
  have hland_Mk : ∀ (X : ℕ) (fx : ℕ → ℕ) (hX : ∀ nb, lane W_POLY X nb = fx nb) (o : ℕ),
      Nat.land (X >>> (o * W_POLY)) M_k = packPoly W_POLY (6 * count) (fun j => fx (o + j)) := by
    intro X fx hX o
    rw [hMk_eq, land_mask_eq_mod, packPoly_eq_of_lt W_POLY (6 * count) _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold packPoly; refine Finset.sum_congr rfl fun j hj => ?_
    have hjN := Finset.mem_range.mp hj
    have hl : lane W_POLY ((X >>> (o * W_POLY)) % 2 ^ (W_POLY * (6 * count))) j =
        lane W_POLY (X >>> (o * W_POLY)) j := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane_testBit]
      by_cases hb : b < W_POLY
      · simp only [decide_eq_true hb, Bool.true_and]
        have hlt2 : W_POLY * j + b < W_POLY * (6 * count) := by
          have : W_POLY * (j + 1) ≤ W_POLY * (6 * count) := Nat.mul_le_mul_left W_POLY (by omega)
          linarith [Nat.mul_add W_POLY j 1]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
      · simp only [decide_eq_false hb, Bool.false_and]
    have hcomm : o * W_POLY = W_POLY * o := Nat.mul_comm o W_POLY
    rw [hl, hcomm, lane_shiftRight W_POLY X o j, Nat.add_comm j o, hX (o + j)]
  have hland_Msp : ∀ (X : ℕ) (fx : ℕ → ℕ) (hX : ∀ nb, lane W_POLY X nb = fx nb)
      (hfx_lt : ∀ nb, fx nb < 2 ^ W_POLY) (o : ℕ),
      Nat.land (X >>> (o * W_POLY)) M_sp =
        packPoly W_POLY (6 * count) (fun j => if j % 6 == 0 then fx (o + j) else 0) := by
    intro X fx hX hfx_lt o
    have hMsp_lt : M_sp < 2 ^ (W_POLY * (6 * count)) := by
      rw [hMsp_eq]; exact packPoly_lt W_POLY (6 * count) _ fun j _ => by
        split_ifs; exact h2_pow_W_sub_one_lt; exact Nat.two_pow_pos _
    have hlt : Nat.land (X >>> (o * W_POLY)) M_sp < 2 ^ (W_POLY * (6 * count)) :=
      lt_of_le_of_lt Nat.and_le_right hMsp_lt
    rw [packPoly_eq_of_lt W_POLY (6 * count) _ hlt]
    unfold packPoly; refine Finset.sum_congr rfl fun j hj => ?_
    have hjN := Finset.mem_range.mp hj
    have hcomm : o * W_POLY = W_POLY * o := Nat.mul_comm o W_POLY
    rw [lane_land, hcomm, lane_shiftRight W_POLY X o j, Nat.add_comm j o, hX (o + j), hMsp_eq,
      lane_packPoly W_POLY (6 * count) _ (fun k _ => by split_ifs; exact h2_pow_W_sub_one_lt; exact Nat.two_pow_pos _) j, ite_eq_left hjN]
    split_ifs with h0
    · dsimp only
      rw [ite_eq_left h0, show 2 ^ W_POLY - 1 = (1 <<< W_POLY) - 1 from by rw [one_shiftLeft_eq],
        land_mask_eq_mod, Nat.mod_eq_of_lt (hfx_lt (o + j))]
    · dsimp only; rw [ite_eq_right h0]; simp
  -- Extract the three boolean clauses from `hok`.
  have hok_split :
      (nFullLo + 5 ≤ nFullHi ∧
       checkH34Chunks 6 nFullLo (nFullHi - 5) (fun off =>
         let sh := off * W_POLY
         match (generalizing := false) isHi with
         | false =>
           let Lp := vSm + Nat.land (Epos >>> sh) M_k
           let Ln := vSm + Nat.land (Eneg >>> sh) M_k
           swarLe G_k Lp ((F0 + Eneg) >>> sh) && swarLe G_k Ln ((F0 + Epos) >>> sh) &&
           swarLe G_k Lp ((Fh + Eneg) >>> sh) && swarLe G_k Ln ((Fh + Epos) >>> sh) &&
           swarLe G_k Lp ((F1 + Eneg) >>> sh) && swarLe G_k Ln ((F1 + Epos) >>> sh)
         | true =>
           let Hp := vSm + (Epos >>> sh)
           let Hn := vSm + (Eneg >>> sh)
           swarLe G_k (Nat.land ((F0 + Epos) >>> sh) M_k) Hn && swarLe G_k (Nat.land ((F0 + Eneg) >>> sh) M_k) Hp &&
           swarLe G_k (Nat.land ((Fh + Epos) >>> sh) M_k) Hn && swarLe G_k (Nat.land ((Fh + Eneg) >>> sh) M_k) Hp &&
           swarLe G_k (Nat.land ((F1 + Epos) >>> sh) M_k) Hn && swarLe G_k (Nat.land ((F1 + Eneg) >>> sh) M_k) Hp) = true) ∧
      (kLoB % 2 = 1 →
        let sh := (kLoB / 2) * W_POLY
        (match (generalizing := false) isHi with
         | false =>
           let Lp := vCol + Nat.land (Epos >>> sh) M_sp
           let Ln := vCol + Nat.land (Eneg >>> sh) M_sp
           swarLe G_sp Lp ((Fh + Eneg) >>> sh) && swarLe G_sp Ln ((Fh + Epos) >>> sh) &&
           swarLe G_sp Lp ((F1 + Eneg) >>> sh) && swarLe G_sp Ln ((F1 + Epos) >>> sh)
         | true =>
           let Hp := vCol + (Epos >>> sh)
           let Hn := vCol + (Eneg >>> sh)
           swarLe G_sp (Nat.land ((Fh + Epos) >>> sh) M_sp) Hn && swarLe G_sp (Nat.land ((Fh + Eneg) >>> sh) M_sp) Hp &&
           swarLe G_sp (Nat.land ((F1 + Epos) >>> sh) M_sp) Hn && swarLe G_sp (Nat.land ((F1 + Eneg) >>> sh) M_sp) Hp) = true) ∧
      (kHiB % 2 = 0 →
        let sh := (kHiB / 2) * W_POLY
        (match (generalizing := false) isHi with
         | false =>
           let Lp := vCol + Nat.land (Epos >>> sh) M_sp
           let Ln := vCol + Nat.land (Eneg >>> sh) M_sp
           swarLe G_sp Lp ((F0 + Eneg) >>> sh) && swarLe G_sp Ln ((F0 + Epos) >>> sh) &&
           swarLe G_sp Lp ((Fh + Eneg) >>> sh) && swarLe G_sp Ln ((Fh + Epos) >>> sh)
         | true =>
           let Hp := vCol + (Epos >>> sh)
           let Hn := vCol + (Eneg >>> sh)
           swarLe G_sp (Nat.land ((F0 + Epos) >>> sh) M_sp) Hn && swarLe G_sp (Nat.land ((F0 + Eneg) >>> sh) M_sp) Hp &&
           swarLe G_sp (Nat.land ((Fh + Epos) >>> sh) M_sp) Hn && swarLe G_sp (Nat.land ((Fh + Eneg) >>> sh) M_sp) Hp) = true) := by
    -- Split the three nested `match`es in `hok`.
    split at hok
    · exact absurd hok Bool.false_ne_true
    · rename_i hmain
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmain
      split at hok
      · exact absurd hok Bool.false_ne_true
      · rename_i hloE
        refine ⟨hmain, ?_, ?_⟩
        · intro hodd
          have hbeq : Nat.beq (kLoB % 2) 1 = true := Nat.beq_eq.mpr hodd
          rw [hbeq] at hloE; dsimp only at hloE; exact hloE
        · intro heven
          have hbeq : Nat.beq (kHiB % 2) 0 = true := Nat.beq_eq.mpr heven
          rw [hbeq] at hok; dsimp only at hok; exact hok
  clear hok
  -- Helper: extract a single dense SWAR `≤` inequality at lane `j < 6 * count` for offset `o`.
  have hdense_le_false : ∀ (o j : ℕ) (X : ℕ) (fx : ℕ → ℕ),
      j < 6 * count → o + 6 * count ≤ 2000 →
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, fx nb ≤ 10 ^ 31) → X < 2 ^ (W_POLY * 2000) →
      (swarLe G_k (vSm + Nat.land (Epos >>> (o * W_POLY)) M_k) ((X + Eneg) >>> (o * W_POLY)) = true →
        vF (j / 6) + epF (o + j) ≤ fx (o + j) + enF (o + j)) ∧
      (swarLe G_k (vSm + Nat.land (Eneg >>> (o * W_POLY)) M_k) ((X + Epos) >>> (o * W_POLY)) = true →
        vF (j / 6) + enF (o + j) ≤ fx (o + j) + epF (o + j)) := by
    intro o j X fx hj ho_lt hX hfx hX_lt
    have hEp_p := hland_Mk Epos epF hlane_Ep o
    have hEn_p := hland_Mk Eneg enF hlane_En o
    constructor
    · intro hsw
      have hLp : vSm + Nat.land (Epos >>> (o * W_POLY)) M_k =
          packPoly W_POLY (6 * count) (fun k => vF (k / 6) + epF (o + k)) := by
        rw [hvSm_eq, hEp_p, packPoly_add]
      have hLp_lt115 : ∀ k < 6 * count, vF (k / 6) + epF (o + k) < 2 ^ (W_POLY - 1) := fun k hk =>
        hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1)
      have hLp_ltW : ∀ k < 6 * count, vF (k / 6) + epF (o + k) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hLp_lt115 k hk)
      have hEn_sum : ∀ nb, fx nb + enF nb < 2 ^ W_POLY := fun nb =>
        hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.2)
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun _ => true)
        hGk_eq (by rw [hLp]; exact packPoly_lt W_POLY _ _ hLp_ltW)
        (fun k hk => by rw [hLp, lane_packPoly W_POLY _ _ hLp_ltW k, ite_eq_left hk]; exact hLp_lt115 k hk)
        (fun _ _ h => by simp at h)
        (fun k hk => by
          rw [hlane_XY X Eneg fx enF hX hlane_En hEn_sum hX_lt o k (by omega)]
          exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2))
        hsw j hj rfl
      rw [hLp, lane_packPoly W_POLY _ _ hLp_ltW j, ite_eq_left hj,
        hlane_XY X Eneg fx enF hX hlane_En hEn_sum hX_lt o j (by omega)] at hle
      exact hle
    · intro hsw
      have hLn : vSm + Nat.land (Eneg >>> (o * W_POLY)) M_k =
          packPoly W_POLY (6 * count) (fun k => vF (k / 6) + enF (o + k)) := by
        rw [hvSm_eq, hEn_p, packPoly_add]
      have hLn_lt115 : ∀ k < 6 * count, vF (k / 6) + enF (o + k) < 2 ^ (W_POLY - 1) := fun k hk =>
        hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2)
      have hLn_ltW : ∀ k < 6 * count, vF (k / 6) + enF (o + k) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hLn_lt115 k hk)
      have hEp_sum : ∀ nb, fx nb + epF nb < 2 ^ W_POLY := fun nb =>
        hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.1)
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun _ => true)
        hGk_eq (by rw [hLn]; exact packPoly_lt W_POLY _ _ hLn_ltW)
        (fun k hk => by rw [hLn, lane_packPoly W_POLY _ _ hLn_ltW k, ite_eq_left hk]; exact hLn_lt115 k hk)
        (fun _ _ h => by simp at h)
        (fun k hk => by
          rw [hlane_XY X Epos fx epF hX hlane_Ep hEp_sum hX_lt o k (by omega)]
          exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1))
        hsw j hj rfl
      rw [hLn, lane_packPoly W_POLY _ _ hLn_ltW j, ite_eq_left hj,
        hlane_XY X Epos fx epF hX hlane_Ep hEp_sum hX_lt o j (by omega)] at hle
      exact hle
  have hdense_le_true : ∀ (o j : ℕ) (X : ℕ) (fx : ℕ → ℕ),
      j < 6 * count → o + 6 * count ≤ 2000 →
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, fx nb ≤ 10 ^ 31) → X < 2 ^ (W_POLY * 2000) →
      (swarLe G_k (Nat.land ((X + Epos) >>> (o * W_POLY)) M_k) (vSm + (Eneg >>> (o * W_POLY))) = true →
        fx (o + j) + epF (o + j) ≤ vF (j / 6) + enF (o + j)) ∧
      (swarLe G_k (Nat.land ((X + Eneg) >>> (o * W_POLY)) M_k) (vSm + (Epos >>> (o * W_POLY))) = true →
        fx (o + j) + enF (o + j) ≤ vF (j / 6) + epF (o + j)) := by
    intro o j X fx hj ho_lt hX hfx hX_lt
    have hcomm : o * W_POLY = W_POLY * o := Nat.mul_comm o W_POLY
    have hVSm_lane : ∀ k < 6 * count, lane W_POLY vSm k = vF (k / 6) := fun k hk => by
      rw [hvSm_eq, lane_packPoly W_POLY _ _ (fun m hm => h2_pow_W_sub1_of_lt (hvF_lt (m / 6) (by omega))) k, ite_eq_left hk]
    have hXEp_lane : ∀ nb, lane W_POLY (X + Epos) nb = fx nb + epF nb :=
      hXAdd_lane X Epos fx epF hX hlane_Ep
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.1)) hX_lt hEpos_lt2000
    have hXEn_lane : ∀ nb, lane W_POLY (X + Eneg) nb = fx nb + enF nb :=
      hXAdd_lane X Eneg fx enF hX hlane_En
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.2)) hX_lt hEneg_lt2000
    constructor
    · intro hsw
      have hA_p := hland_Mk (X + Epos) (fun nb => fx nb + epF nb) hXEp_lane o
      have hA_lt115 : ∀ k < 6 * count, fx (o + k) + epF (o + k) < 2 ^ (W_POLY - 1) := fun k _ =>
        hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1)
      have hA_ltW : ∀ k < 6 * count, fx (o + k) + epF (o + k) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hA_lt115 k hk)
      have hB_lane : ∀ k < 6 * count, lane W_POLY (vSm + (Eneg >>> (o * W_POLY))) k = vF (k / 6) + enF (o + k) := fun k hk => by
        rw [lane_add_of_lt (W := W_POLY) (N := 6 * count) hvSm_lt
          (fun m hm => by
            rw [hVSm_lane m hm, hcomm, lane_shiftRight W_POLY Eneg o m, Nat.add_comm m o, hlane_En]
            exact hadd_lt_W (hvF_le29 (m / 6) (by omega)) (h27_le_29 (hbound_terms (o + m)).2.2.2.2)) k hk,
          hVSm_lane k hk, hcomm, lane_shiftRight W_POLY Eneg o k, Nat.add_comm k o, hlane_En]
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun _ => true)
        hGk_eq (by rw [hA_p]; exact packPoly_lt W_POLY _ _ hA_ltW)
        (fun k hk => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk]; exact hA_lt115 k hk)
        (fun _ _ h => by simp at h)
        (fun k hk => by
          rw [hB_lane k hk]
          exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2))
        hsw j hj rfl
      rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW j, ite_eq_left hj, hB_lane j hj] at hle
      exact hle
    · intro hsw
      have hA_p := hland_Mk (X + Eneg) (fun nb => fx nb + enF nb) hXEn_lane o
      have hA_lt115 : ∀ k < 6 * count, fx (o + k) + enF (o + k) < 2 ^ (W_POLY - 1) := fun k _ =>
        hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2)
      have hA_ltW : ∀ k < 6 * count, fx (o + k) + enF (o + k) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hA_lt115 k hk)
      have hB_lane : ∀ k < 6 * count, lane W_POLY (vSm + (Epos >>> (o * W_POLY))) k = vF (k / 6) + epF (o + k) := fun k hk => by
        rw [lane_add_of_lt (W := W_POLY) (N := 6 * count) hvSm_lt
          (fun m hm => by
            rw [hVSm_lane m hm, hcomm, lane_shiftRight W_POLY Epos o m, Nat.add_comm m o, hlane_Ep]
            exact hadd_lt_W (hvF_le29 (m / 6) (by omega)) (h27_le_29 (hbound_terms (o + m)).2.2.2.1)) k hk,
          hVSm_lane k hk, hcomm, lane_shiftRight W_POLY Epos o k, Nat.add_comm k o, hlane_Ep]
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun _ => true)
        hGk_eq (by rw [hA_p]; exact packPoly_lt W_POLY _ _ hA_ltW)
        (fun k hk => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk]; exact hA_lt115 k hk)
        (fun _ _ h => by simp at h)
        (fun k hk => by
          rw [hB_lane k hk]
          exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1))
        hsw j hj rfl
      rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW j, ite_eq_left hj, hB_lane j hj] at hle
      exact hle
  -- Helper: extract a single sparse SWAR `≤` inequality at lane `6 * r` (`r < count`) for offset `o`.
  have hsparse_le_false : ∀ (o r : ℕ) (X : ℕ) (fx : ℕ → ℕ),
      r < count → o + 6 * count ≤ 2000 →
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, fx nb ≤ 10 ^ 31) → X < 2 ^ (W_POLY * 2000) →
      (swarLe G_sp (vCol + Nat.land (Epos >>> (o * W_POLY)) M_sp) ((X + Eneg) >>> (o * W_POLY)) = true →
        vF r + epF (o + 6 * r) ≤ fx (o + 6 * r) + enF (o + 6 * r)) ∧
      (swarLe G_sp (vCol + Nat.land (Eneg >>> (o * W_POLY)) M_sp) ((X + Epos) >>> (o * W_POLY)) = true →
        vF r + enF (o + 6 * r) ≤ fx (o + 6 * r) + epF (o + 6 * r)) := by
    intro o r X fx hr ho_lt hX hfx hX_lt
    have hEp_p := hland_Msp Epos epF hlane_Ep (fun nb => hlt_W_of_le29 (h27_le_29 (hbound_terms nb).2.2.2.1)) o
    have hEn_p := hland_Msp Eneg enF hlane_En (fun nb => hlt_W_of_le29 (h27_le_29 (hbound_terms nb).2.2.2.2)) o
    constructor
    · intro hsw
      have hLp : vCol + Nat.land (Epos >>> (o * W_POLY)) M_sp =
          packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then vF (k / 6) + epF (o + k) else 0) := by
        rw [hvCol_eq, hEp_p, packPoly_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by by_cases h0 : k % 6 = 0 <;> simp [h0]
      have hLp_lt115 : ∀ k < 6 * count, (if k % 6 == 0 then vF (k / 6) + epF (o + k) else 0) < 2 ^ (W_POLY - 1) := fun k hk => by
        split_ifs
        · exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1)
        · exact Nat.two_pow_pos _
      have hLp_ltW : ∀ k < 6 * count, (if k % 6 == 0 then vF (k / 6) + epF (o + k) else 0) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hLp_lt115 k hk)
      have hEn_sum : ∀ nb, fx nb + enF nb < 2 ^ W_POLY := fun nb =>
        hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.2)
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun k => k % 6 == 0)
        hGsp_eq (by rw [hLp]; exact packPoly_lt W_POLY _ _ hLp_ltW)
        (fun k hk => by rw [hLp, lane_packPoly W_POLY _ _ hLp_ltW k, ite_eq_left hk]; exact hLp_lt115 k hk)
        (fun k hk h0 => by rw [hLp, lane_packPoly W_POLY _ _ hLp_ltW k, ite_eq_left hk, h0]; rfl)
        (fun k hk => by
          rw [hlane_XY X Eneg fx enF hX hlane_En hEn_sum hX_lt o k (by omega)]
          exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2))
        hsw (6 * r) (by omega) (by simp)
      rw [hLp, lane_packPoly W_POLY _ _ hLp_ltW (6 * r),
        ite_eq_left (by omega), ite_eq_left (by simp), show 6 * r / 6 = r by omega,
        hlane_XY X Eneg fx enF hX hlane_En hEn_sum hX_lt o (6 * r) (by omega)] at hle
      exact hle
    · intro hsw
      have hLn : vCol + Nat.land (Eneg >>> (o * W_POLY)) M_sp =
          packPoly W_POLY (6 * count) (fun k => if k % 6 == 0 then vF (k / 6) + enF (o + k) else 0) := by
        rw [hvCol_eq, hEn_p, packPoly_add]; unfold packPoly
        refine Finset.sum_congr rfl fun k _ => by by_cases h0 : k % 6 = 0 <;> simp [h0]
      have hLn_lt115 : ∀ k < 6 * count, (if k % 6 == 0 then vF (k / 6) + enF (o + k) else 0) < 2 ^ (W_POLY - 1) := fun k hk => by
        split_ifs
        · exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2)
        · exact Nat.two_pow_pos _
      have hLn_ltW : ∀ k < 6 * count, (if k % 6 == 0 then vF (k / 6) + enF (o + k) else 0) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hLn_lt115 k hk)
      have hEp_sum : ∀ nb, fx nb + epF nb < 2 ^ W_POLY := fun nb =>
        hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.1)
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun k => k % 6 == 0)
        hGsp_eq (by rw [hLn]; exact packPoly_lt W_POLY _ _ hLn_ltW)
        (fun k hk => by rw [hLn, lane_packPoly W_POLY _ _ hLn_ltW k, ite_eq_left hk]; exact hLn_lt115 k hk)
        (fun k hk h0 => by rw [hLn, lane_packPoly W_POLY _ _ hLn_ltW k, ite_eq_left hk, h0]; rfl)
        (fun k hk => by
          rw [hlane_XY X Epos fx epF hX hlane_Ep hEp_sum hX_lt o k (by omega)]
          exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1))
        hsw (6 * r) (by omega) (by simp)
      rw [hLn, lane_packPoly W_POLY _ _ hLn_ltW (6 * r),
        ite_eq_left (by omega), ite_eq_left (by simp), show 6 * r / 6 = r by omega,
        hlane_XY X Epos fx epF hX hlane_Ep hEp_sum hX_lt o (6 * r) (by omega)] at hle
      exact hle
  have hsparse_le_true : ∀ (o r : ℕ) (X : ℕ) (fx : ℕ → ℕ),
      r < count → o + 6 * count ≤ 2000 →
      (∀ nb, lane W_POLY X nb = fx nb) → (∀ nb, fx nb ≤ 10 ^ 31) → X < 2 ^ (W_POLY * 2000) →
      (swarLe G_sp (Nat.land ((X + Epos) >>> (o * W_POLY)) M_sp) (vCol + (Eneg >>> (o * W_POLY))) = true →
        fx (o + 6 * r) + epF (o + 6 * r) ≤ vF r + enF (o + 6 * r)) ∧
      (swarLe G_sp (Nat.land ((X + Eneg) >>> (o * W_POLY)) M_sp) (vCol + (Epos >>> (o * W_POLY))) = true →
        fx (o + 6 * r) + enF (o + 6 * r) ≤ vF r + epF (o + 6 * r)) := by
    intro o r X fx hr ho_lt hX hfx hX_lt
    have hcomm : o * W_POLY = W_POLY * o := Nat.mul_comm o W_POLY
    have hVCol_lane : ∀ k < 6 * count, lane W_POLY vCol k = if k % 6 = 0 then vF (k / 6) else 0 := fun k hk => by
      rw [hvCol_eq, lane_packPoly W_POLY _ _ (fun m hm => by
        split_ifs; exact h2_pow_W_sub1_of_lt (hvF_lt (m / 6) (by omega)); exact Nat.two_pow_pos _) k, ite_eq_left hk]
    have hXEp_lane : ∀ nb, lane W_POLY (X + Epos) nb = fx nb + epF nb :=
      hXAdd_lane X Epos fx epF hX hlane_Ep
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.1)) hX_lt hEpos_lt2000
    have hXEn_lane : ∀ nb, lane W_POLY (X + Eneg) nb = fx nb + enF nb :=
      hXAdd_lane X Eneg fx enF hX hlane_En
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.2)) hX_lt hEneg_lt2000
    constructor
    · intro hsw
      have hA_p := hland_Msp (X + Epos) (fun nb => fx nb + epF nb) hXEp_lane
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.1)) o
      have hA_lt115 : ∀ k < 6 * count, (if k % 6 == 0 then fx (o + k) + epF (o + k) else 0) < 2 ^ (W_POLY - 1) := fun k _ => by
        split_ifs
        · exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1)
        · exact Nat.two_pow_pos _
      have hA_ltW : ∀ k < 6 * count, (if k % 6 == 0 then fx (o + k) + epF (o + k) else 0) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hA_lt115 k hk)
      have hB_lane : ∀ k < 6 * count, lane W_POLY (vCol + (Eneg >>> (o * W_POLY))) k =
          (if k % 6 = 0 then vF (k / 6) else 0) + enF (o + k) := fun k hk => by
        rw [lane_add_of_lt (W := W_POLY) (N := 6 * count) hvCol_lt
          (fun m hm => by
            rw [hVCol_lane m hm, hcomm, lane_shiftRight W_POLY Eneg o m, Nat.add_comm m o, hlane_En]
            split_ifs
            · exact hadd_lt_W (hvF_le29 (m / 6) (by omega)) (h27_le_29 (hbound_terms (o + m)).2.2.2.2)
            · rw [zero_add]; exact hlt_W_of_le29 (h27_le_29 (hbound_terms (o + m)).2.2.2.2)) k hk,
          hVCol_lane k hk, hcomm, lane_shiftRight W_POLY Eneg o k, Nat.add_comm k o, hlane_En]
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun k => k % 6 == 0)
        hGsp_eq (by rw [hA_p]; exact packPoly_lt W_POLY _ _ hA_ltW)
        (fun k hk => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk]; exact hA_lt115 k hk)
        (fun k hk h0 => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk, h0]; rfl)
        (fun k hk => by
          rw [hB_lane k hk]; split_ifs
          · exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2)
          · rw [zero_add]; exact hlt_Wsub1_of_le29 (h27_le_29 (hbound_terms (o + k)).2.2.2.2))
        hsw (6 * r) (by omega) (by simp)
      rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW (6 * r),
        ite_eq_left (by omega), ite_eq_left (by simp), hB_lane (6 * r) (by omega), ite_eq_left (by omega), show 6 * r / 6 = r by omega] at hle
      exact hle
    · intro hsw
      have hA_p := hland_Msp (X + Eneg) (fun nb => fx nb + enF nb) hXEn_lane
        (fun nb => hadd_lt_W (hfx nb) (h27_le_29 (hbound_terms nb).2.2.2.2)) o
      have hA_lt115 : ∀ k < 6 * count, (if k % 6 == 0 then fx (o + k) + enF (o + k) else 0) < 2 ^ (W_POLY - 1) := fun k _ => by
        split_ifs
        · exact hadd_lt_Wsub1 (hfx (o + k)) (h27_le_29 (hbound_terms (o + k)).2.2.2.2)
        · exact Nat.two_pow_pos _
      have hA_ltW : ∀ k < 6 * count, (if k % 6 == 0 then fx (o + k) + enF (o + k) else 0) < 2 ^ W_POLY := fun k hk =>
        h2_pow_W_sub1_of_lt (hA_lt115 k hk)
      have hB_lane : ∀ k < 6 * count, lane W_POLY (vCol + (Epos >>> (o * W_POLY))) k =
          (if k % 6 = 0 then vF (k / 6) else 0) + epF (o + k) := fun k hk => by
        rw [lane_add_of_lt (W := W_POLY) (N := 6 * count) hvCol_lt
          (fun m hm => by
            rw [hVCol_lane m hm, hcomm, lane_shiftRight W_POLY Epos o m, Nat.add_comm m o, hlane_Ep]
            split_ifs
            · exact hadd_lt_W (hvF_le29 (m / 6) (by omega)) (h27_le_29 (hbound_terms (o + m)).2.2.2.1)
            · rw [zero_add]; exact hlt_W_of_le29 (h27_le_29 (hbound_terms (o + m)).2.2.2.1)) k hk,
          hVCol_lane k hk, hcomm, lane_shiftRight W_POLY Epos o k, Nat.add_comm k o, hlane_Ep]
      have hle := swarLe_sound (W := W_POLY) (N := 6 * count) hW_poly_ge2 (fun k => k % 6 == 0)
        hGsp_eq (by rw [hA_p]; exact packPoly_lt W_POLY _ _ hA_ltW)
        (fun k hk => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk]; exact hA_lt115 k hk)
        (fun k hk h0 => by rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW k, ite_eq_left hk, h0]; rfl)
        (fun k hk => by
          rw [hB_lane k hk]; split_ifs
          · exact hadd_lt_Wsub1 (hvF_le29 (k / 6) (by omega)) (h27_le_29 (hbound_terms (o + k)).2.2.2.1)
          · rw [zero_add]; exact hlt_Wsub1_of_le29 (h27_le_29 (hbound_terms (o + k)).2.2.2.1))
        hsw (6 * r) (by omega) (by simp)
      rw [hA_p, lane_packPoly W_POLY _ _ hA_ltW (6 * r),
        ite_eq_left (by omega), ite_eq_left (by simp), hB_lane (6 * r) (by omega), ite_eq_left (by omega), show 6 * r / 6 = r by omega] at hle
      exact hle
  -- Now prove the bound for arbitrary `r < count`, `k ∈ [kLoB + 12*r, kHiB + 12*r]`.
  intro r hr k hk1 hk2 n u v y hy1 hy2 H
  let k0 := k - 12 * r
  have hk0_lo : kLoB ≤ k0 := by omega
  have hk0_hi : k0 ≤ kHiB := by omega
  have hnb_eq : k / 2 = k0 / 2 + 6 * r := by omega
  have hmod_eq : k % 2 = k0 % 2 := by omega
  have hnb_eq_z : n = ((k / 2 : ℕ) : ℤ) - 720 := rfl
  let isU : Bool := decide (k % 2 = 1)
  have hu_eq : u = if isU then 16 * n + 8 else 16 * n := by
    dsimp only [u, isU]; by_cases hm : k % 2 = 0 <;> simp [hm, show k % 2 = 1 ↔ k % 2 ≠ 0 by omega]
  have hv_eq : v = if isU then 16 * n + 16 else 16 * n + 8 := by
    dsimp only [v, isU]; by_cases hm : k % 2 = 0 <;> simp [hm, show k % 2 = 1 ↔ k % 2 ≠ 0 by omega]
  rw [hu_eq] at hy1; rw [hv_eq] at hy2
  suffices hcond :
      (match (generalizing := false) isHi with
       | false =>
         match (generalizing := false) isU with
         | false =>
           vF r + epF (k / 2) ≤ f0F (k / 2) + enF (k / 2) ∧ vF r + enF (k / 2) ≤ f0F (k / 2) + epF (k / 2) ∧
           vF r + epF (k / 2) ≤ fhF (k / 2) + enF (k / 2) ∧ vF r + enF (k / 2) ≤ fhF (k / 2) + epF (k / 2)
         | true =>
           vF r + epF (k / 2) ≤ fhF (k / 2) + enF (k / 2) ∧ vF r + enF (k / 2) ≤ fhF (k / 2) + epF (k / 2) ∧
           vF r + epF (k / 2) ≤ f1F (k / 2) + enF (k / 2) ∧ vF r + enF (k / 2) ≤ f1F (k / 2) + epF (k / 2)
       | true =>
         match (generalizing := false) isU with
         | false =>
           f0F (k / 2) + epF (k / 2) ≤ vF r + enF (k / 2) ∧ f0F (k / 2) + enF (k / 2) ≤ vF r + epF (k / 2) ∧
           fhF (k / 2) + epF (k / 2) ≤ vF r + enF (k / 2) ∧ fhF (k / 2) + enF (k / 2) ≤ vF r + epF (k / 2)
         | true =>
           fhF (k / 2) + epF (k / 2) ≤ vF r + enF (k / 2) ∧ fhF (k / 2) + enF (k / 2) ≤ vF r + epF (k / 2) ∧
           f1F (k / 2) + epF (k / 2) ≤ vF r + enF (k / 2) ∧ f1F (k / 2) + enF (k / 2) ≤ vF r + epF (k / 2)) by
    have hres := checkH34HalfSwar_half_to_H34 g2 g3 vNat isHi r (k / 2) isU hcond y hy1 hy2
    cases isHi <;> exact hres
  by_cases hlo_edge : k0 = kLoB ∧ kLoB % 2 = 1
  · rcases hlo_edge with ⟨hk0_eq, hodd⟩
    have hU : isU = true := by dsimp only [isU]; rw [decide_eq_true_eq]; omega
    have hnb_lo : k / 2 = kLoB / 2 + 6 * r := by omega
    have hsw := hok_split.2.1 hodd
    rw [hU, hnb_lo]
    have ho_lt : kLoB / 2 + 6 * count ≤ 2000 := by omega
    cases isHi with
    | false =>
      simp only [Bool.and_eq_true] at hsw
      rcases hsw with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨(hsparse_le_false (kLoB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h1,
             (hsparse_le_false (kLoB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h2,
             (hsparse_le_false (kLoB / 2) r F1 f1F hr ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).1 h3,
             (hsparse_le_false (kLoB / 2) r F1 f1F hr ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).2 h4⟩
    | true =>
      simp only [Bool.and_eq_true] at hsw
      rcases hsw with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨(hsparse_le_true (kLoB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h1,
             (hsparse_le_true (kLoB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h2,
             (hsparse_le_true (kLoB / 2) r F1 f1F hr ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).1 h3,
             (hsparse_le_true (kLoB / 2) r F1 f1F hr ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).2 h4⟩
  · by_cases hhi_edge : k0 = kHiB ∧ kHiB % 2 = 0
    · rcases hhi_edge with ⟨hk0_eq, heven⟩
      have hU : isU = false := by dsimp only [isU]; exact decide_eq_false_iff_not.mpr (by omega)
      have hnb_hi : k / 2 = kHiB / 2 + 6 * r := by omega
      have hsw := hok_split.2.2 heven
      rw [hU, hnb_hi]
      have ho_lt : kHiB / 2 + 6 * count ≤ 2000 := by omega
      cases isHi with
      | false =>
        simp only [Bool.and_eq_true] at hsw
        rcases hsw with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨(hsparse_le_false (kHiB / 2) r F0 f0F hr ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).1 h1,
               (hsparse_le_false (kHiB / 2) r F0 f0F hr ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).2 h2,
               (hsparse_le_false (kHiB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h3,
               (hsparse_le_false (kHiB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h4⟩
      | true =>
        simp only [Bool.and_eq_true] at hsw
        rcases hsw with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨(hsparse_le_true (kHiB / 2) r F0 f0F hr ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).1 h1,
               (hsparse_le_true (kHiB / 2) r F0 f0F hr ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).2 h2,
               (hsparse_le_true (kHiB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h3,
               (hsparse_le_true (kHiB / 2) r Fh fhF hr ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h4⟩
    · have hnb0_lo : nFullLo ≤ k0 / 2 := by dsimp only [nFullLo]; omega
      have hnb0_hi : k0 / 2 ≤ nFullHi - 5 + 5 := by dsimp only [nFullHi]; have := hok_split.1.1; omega
      rcases checkH34Chunks_sound _ 6 nFullLo (nFullHi - 5) hok_split.1.2 (k0 / 2) hnb0_lo hnb0_hi with
        ⟨o, hchk_o, ho_le, ho_lt6⟩
      let j := 6 * r + (k0 / 2 - o)
      have hj_lt : j < 6 * count := by dsimp only [j]; omega
      have hj_div : j / 6 = r := by dsimp only [j]; omega
      have hoj_eq : o + j = k / 2 := by dsimp only [j]; omega
      have ho_lt : o + 6 * count ≤ 2000 := by
        have : nFullHi ≤ kHiB / 2 := by dsimp only [nFullHi]; omega
        omega
      rw [← hoj_eq]
      cases isHi with
      | false =>
        simp only [Bool.and_eq_true] at hchk_o
        rcases hchk_o with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
        have a1 := (hdense_le_false o j F0 f0F hj_lt ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).1 h1
        have a2 := (hdense_le_false o j F0 f0F hj_lt ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).2 h2
        have a3 := (hdense_le_false o j Fh fhF hj_lt ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h3
        have a4 := (hdense_le_false o j Fh fhF hj_lt ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h4
        have a5 := (hdense_le_false o j F1 f1F hj_lt ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).1 h5
        have a6 := (hdense_le_false o j F1 f1F hj_lt ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).2 h6
        rw [hj_div] at a1 a2 a3 a4 a5 a6
        cases isU with
        | false => exact ⟨a1, a2, a3, a4⟩
        | true => exact ⟨a3, a4, a5, a6⟩
      | true =>
        simp only [Bool.and_eq_true] at hchk_o
        rcases hchk_o with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
        have a1 := (hdense_le_true o j F0 f0F hj_lt ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).1 h1
        have a2 := (hdense_le_true o j F0 f0F hj_lt ho_lt hlane_F0 (fun nb => (hbound_terms nb).1) hF0_lt2000).2 h2
        have a3 := (hdense_le_true o j Fh fhF hj_lt ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).1 h3
        have a4 := (hdense_le_true o j Fh fhF hj_lt ho_lt hlane_Fh (fun nb => (hbound_terms nb).2.1) hFh_lt2000).2 h4
        have a5 := (hdense_le_true o j F1 f1F hj_lt ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).1 h5
        have a6 := (hdense_le_true o j F1 f1F hj_lt ho_lt hlane_F1 (fun nb => (hbound_terms nb).2.2.1) hF1_lt2000).2 h6
        rw [hj_div] at a1 a2 a3 a4 a5 a6
        cases isU with
        | false => exact ⟨a1, a2, a3, a4⟩
        | true => exact ⟨a3, a4, a5, a6⟩

lemma exists_half_cell {xlo xhi : ℕ} (hxlo : 8 ≤ xlo) (hlt : xlo < xhi) {y : ℝ}
    (hy1 : (((xlo : ℤ) - 11520 : ℤ) : ℝ) / 16 ≤ y)
    (hy2 : y ≤ (((xhi : ℤ) - 11520 : ℤ) : ℝ) / 16) :
    ∃ k : ℕ, xlo / 8 ≤ k ∧ k ≤ (xhi - 1) / 8 ∧
      let n : ℤ := ((k / 2 : ℕ) : ℤ) - 720
      let u : ℤ := if k % 2 = 0 then 16 * n else 16 * n + 8
      let v : ℤ := if k % 2 = 0 then 16 * n + 8 else 16 * n + 16
      (u : ℝ) / 16 ≤ y ∧ y ≤ (v : ℝ) / 16 := by
  have hklo_le : xlo / 8 ≤ (xhi - 1) / 8 := by omega
  set z : ℝ := 2 * y + 1440
  set m : ℤ := Int.floor z
  have hm_le : (m : ℝ) ≤ z := Int.floor_le z
  have hz_lt : z < (m : ℝ) + 1 := Int.lt_floor_add_one z
  have hz_lo : ((xlo / 8 : ℕ) : ℝ) ≤ z := by
    have h1 : 8 * (xlo / 8) ≤ xlo := Nat.mul_div_le xlo 8
    have h1R : 8 * ((xlo / 8 : ℕ) : ℝ) ≤ (xlo : ℝ) := by exact_mod_cast h1
    dsimp only [z]; push_cast at hy1; linarith
  have hz_hi : z ≤ (((xhi - 1) / 8 + 1 : ℕ) : ℝ) := by
    have h1 : xhi ≤ 8 * ((xhi - 1) / 8 + 1) := by omega
    have h1R : (xhi : ℝ) ≤ 8 * (((xhi - 1) / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    dsimp only [z]; push_cast at hy2; linarith
  have hm_ge : (xlo / 8 : ℤ) ≤ m := Int.le_floor.mpr (by exact_mod_cast hz_lo)
  have hm_le_top : m ≤ (((xhi - 1) / 8 + 1 : ℕ) : ℤ) := by
    have : (m : ℝ) ≤ ((((xhi - 1) / 8 + 1 : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]; exact le_trans hm_le hz_hi
    exact Int.cast_le.mp this
  set k : ℕ := min ((xhi - 1) / 8) m.toNat
  refine ⟨k, ?_, min_le_left _ _, ?_, ?_⟩
  · exact le_min hklo_le (by omega)
  · have hk_le_z : (k : ℝ) ≤ z := by
      have hk_le_m : (k : ℤ) ≤ m := by dsimp only [k]; omega
      exact le_trans (by exact_mod_cast hk_le_m) hm_le
    have hu_eq : ((if k % 2 = 0 then 16 * (((k / 2 : ℕ) : ℤ) - 720)
        else 16 * (((k / 2 : ℕ) : ℤ) - 720) + 8) : ℤ) = 8 * (k : ℤ) - 11520 := by
      split_ifs <;> omega
    rw [hu_eq]; push_cast; dsimp only [z] at hk_le_z; linarith
  · have hz_le_k1 : z ≤ ((k + 1 : ℕ) : ℝ) := by
      by_cases htop : m.toNat ≤ (xhi - 1) / 8
      · have hkeq : k = m.toNat := min_eq_right htop
        have hkm : (k : ℤ) = m := by omega
        rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) = (m : ℝ) from by exact_mod_cast hkm]
        linarith
      · have hkeq : k = (xhi - 1) / 8 := min_eq_left (by omega)
        rw [hkeq]; exact hz_hi
    have hv_eq : ((if k % 2 = 0 then 16 * (((k / 2 : ℕ) : ℤ) - 720) + 8
        else 16 * (((k / 2 : ℕ) : ℤ) - 720) + 16) : ℤ) = 8 * ((k + 1 : ℕ) : ℤ) - 11520 := by
      split_ifs <;> omega
    rw [hv_eq]; dsimp only [z] at hz_le_k1; push_cast at hz_le_k1 ⊢; linarith

lemma h34_bounds_of_check {tL tR aLoP aHiP : ℕ} {h34LoColT h34HiColT : BTree ℕ}
    (htL : 4800 ≤ tL) (ht : tL ≤ tR) (htR : tR ≤ 6408)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hok : checkH34Swar tL tR
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)))
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)))
      (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP)
        (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)))))
      (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP)
        (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)))))
      h34LoColT h34HiColT = true) :
    let a_lo : ℕ → ℝ := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    let h34LoN : ℕ → ℕ → ℕ := fun i j =>
      if i ≤ j then getPacked30 (BTree.get 7 h34LoColT j) i
      else getPacked30 (BTree.get 7 h34LoColT i) j
    let h34HiN : ℕ → ℕ → ℕ := fun i j =>
      if i ≤ j then getPacked30 (BTree.get 7 h34HiColT j) i
      else getPacked30 (BTree.get 7 h34HiColT i) j
    let H34_lo : ℕ → ℕ → ℝ := fun i j => (h34LoN i j : ℝ) / 1000000
    let H34_hi : ℕ → ℕ → ℝ := fun i j => (h34HiN i j : ℝ) / 1000000
    (∀ i < 118, ∀ j < 118, h34LoN i j ≤ h34HiN i j ∧ 100 ≤ h34HiN i j ∧ h34HiN i j ≤ 1000000000) ∧
    (∀ i < 118, ∀ j < 118, H34_lo i j = H34_lo j i ∧ H34_hi i j = H34_hi j i) ∧
    (∀ i < 118, ∀ j < 118, 0 ≤ H34_lo i j ∧ H34_hi i j ≤ 1000) ∧
    (∀ i : ℕ, i < 118 → ∀ j : ℕ, j < 118 → i ≤ j → ∀ y : ℝ,
      ((3 * (tL : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((j : ℤ) + 1)) : ℤ) : ℝ) / 16 ≤ y →
      y ≤ ((3 * (tR : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (j : ℤ)) : ℤ) : ℝ) / 16 →
      H34_lo i j ≤ max 0 (H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - 1 / 10000) ∧
      H34_bspline (polyG2_hi a_hi i j) (polyG3_hi a_hi i j) y + 1 / 10000 ≤ H34_hi i j) := by
  intro a_lo a_hi h34LoN h34HiN H34_lo H34_hi
  unfold checkH34Swar at hok
  rw [allRange_iff] at hok
  set pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
  set pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
  set qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
  set qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
  have hpLoT_def : pLoT = btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)) := rfl
  have hpHiT_def : pHiT = btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)) := rfl
  have hqLoT_def : qLoT = btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT) := rfl
  have hqHiT_def : qHiT = btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT) := rfl
  clear_value pLoT pHiT qLoT qHiT
  have hcol_bounds : ∀ j < 118, ∀ i ≤ j,
      let dl := getPacked30 (BTree.get 7 h34LoColT j) i
      let dh := getPacked30 (BTree.get 7 h34HiColT j) i
      dl ≤ dh ∧ 100 ≤ dh ∧ dh ≤ 1000000000 := by
    intro j hj
    have hj_ok := hok j hj
    dsimp only at hj_ok
    split at hj_ok
    · exact absurd hj_ok Bool.false_ne_true
    · rename_i hpack
      exact (packH34ColAux_spec j _ _ true 0 0 hpack).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    dsimp only [h34LoN, h34HiN]
    split_ifs with hij
    · exact hcol_bounds j hj i hij
    · exact hcol_bounds i hi j (by omega)
  · intro i hi j hj
    dsimp only [H34_lo, H34_hi, h34LoN, h34HiN]
    by_cases hij : i ≤ j
    · by_cases hji : j ≤ i
      · have heq : i = j := by omega
        subst heq; exact ⟨rfl, rfl⟩
      · simp only [ite_eq_left hij, ite_eq_right hji]; exact ⟨trivial, trivial⟩
    · have hji : j ≤ i := by omega
      simp only [ite_eq_right hij, ite_eq_left hji]; exact ⟨trivial, trivial⟩
  · intro i hi j hj
    have hb : h34LoN i j ≤ h34HiN i j ∧ 100 ≤ h34HiN i j ∧ h34HiN i j ≤ 1000000000 := by
      dsimp only [h34LoN, h34HiN]; split_ifs with hij
      · exact hcol_bounds j hj i hij
      · exact hcol_bounds i hi j (by omega)
    dsimp only [H34_lo, H34_hi]
    constructor
    · positivity
    · have hR : (h34HiN i j : ℝ) ≤ 1000000000 := by exact_mod_cast hb.2.2
      linarith
  · intro i hi j hj hij y hy1 hy2
    have hj_ok := hok j hj
    dsimp only at hj_ok
    set cLo := BTree.get 7 h34LoColT j
    set cHi := BTree.get 7 h34HiColT j
    set packRes := packH34ColAux j cLo cHi true 0 0
    have hpack_ok : packRes.1 = true := by
      cases hp : packRes.1 with
      | true => rfl
      | false => rw [hp] at hj_ok; exact absurd hj_ok Bool.false_ne_true
    have hpspec := packH34ColAux_spec j cLo cHi true 0 0 hpack_ok
    dsimp only at hpspec
    rw [hpack_ok] at hj_ok
    dsimp only at hj_ok
    have hpLo := buildP_fast_spec (getPacked20 aLoP) haLo_le (u := 6 * j) (by omega)
    rw [← hpLoT_def] at hpLo
    have hqLo := buildQLo_fast_spec (getPacked20 aLoP) haLo_le (u0 := 6 * (j + 1)) (by omega)
    dsimp only at hqLo
    rw [← hpLoT_def, ← hqLoT_def] at hqLo
    have hpHi := buildP_fast_spec (getPacked20 aHiP) haHi_le (u := 6 * (j + 1)) (by omega)
    rw [← hpHiT_def] at hpHi
    have hqHi := buildQHi_fast_spec (getPacked20 aHiP) haHi_le (u0 := 6 * j) (by omega)
    dsimp only at hqHi
    rw [← hpHiT_def, ← hqHiT_def] at hqHi
    have hcast_g : ∀ (c2 c3 : ℕ → ℕ) (G2 G3 : ℕ → ℝ),
        (∀ t < 1000, (c2 t : ℝ) / 10 ^ 8 = G2 t) →
        (∀ t < 1000, (c3 t : ℝ) / 10 ^ 12 = G3 t) →
        H34_bspline (fun t => (c2 t : ℝ) / 10 ^ 8) (fun t => (c3 t : ℝ) / 10 ^ 12) y =
          H34_bspline G2 G3 y := by
      intro c2 c3 G2 G3 h2 h3
      unfold H34_bspline
      exact congrArg₂ (· + ·)
        (congrArg _ (Finset.sum_congr rfl fun t ht => by dsimp only; rw [h2 t (Finset.mem_range.mp ht)]))
        (congrArg _ (Finset.sum_congr rfl fun t ht => by dsimp only; rw [h3 t (Finset.mem_range.mp ht)]))
    have hdl_dh := hpspec.2.1 i hij
    set dl := getPacked30 cLo i
    set dh := getPacked30 cHi i
    have hLo_eq : H34_lo i j = (dl : ℝ) / 1000000 := by dsimp only [H34_lo, h34LoN, dl, cLo]; rw [ite_eq_left hij]
    have hHi_eq : H34_hi i j = (dh : ℝ) / 1000000 := by dsimp only [H34_hi, h34HiN, dh, cHi]; rw [ite_eq_left hij]
    rw [hLo_eq, hHi_eq]
    by_cases heq : i = j
    · subst heq
      -- Diagonal case (`i = j`, `count = 1`, `r = 0`).
      set xloD := 3 * tL + 11520 - 16 * (144 + 12 * (i + 1))
      set xhiD := 3 * tR + 11520 - 16 * (144 + 12 * i)
      have hxlo_ge : 8 ≤ xloD := by dsimp only [xloD]; omega
      have hx_lt : xloD < xhiD := by dsimp only [xloD, xhiD]; omega
      have hy1' : (((xloD : ℤ) - 11520 : ℤ) : ℝ) / 16 ≤ y := by
        have : (xloD : ℤ) - 11520 = 3 * (tL : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((i : ℤ) + 1)) := by
          dsimp only [xloD]; omega
        rw [this]; exact hy1
      have hy2' : y ≤ (((xhiD : ℤ) - 11520 : ℤ) : ℝ) / 16 := by
        have : (xhiD : ℤ) - 11520 = 3 * (tR : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (i : ℤ)) := by
          dsimp only [xhiD]; omega
        rw [this]; exact hy2
      rcases exists_half_cell hxlo_ge hx_lt hy1' hy2' with ⟨k, hk1, hk2, hky1, hky2⟩
      -- Extract `okDiag = true` from `hj_ok`.
      have hokD : (checkH34HalfSwar ((BTree.get 10 qLoT (6 * (i + 1))).1 * 6)
          ((BTree.get 10 qLoT (6 * (i + 1))).2.1 * 12) false 1 packRes.2.2.2.1 (xloD / 8) ((xhiD - 1) / 8) &&
          checkH34HalfSwar ((match Nat.ble 38 i with | true => (BTree.get 10 pHiT (6 * (i + 1))).2.1 * 6 | false => 0) +
            (BTree.get 10 qHiT (6 * i)).1 * 6)
          ((match Nat.ble 38 i with | true => (BTree.get 10 pHiT (6 * (i + 1))).2.2.1 * 8 | false => 0) +
            (BTree.get 10 qHiT (6 * i)).2.1 * 12) true 1 packRes.2.2.2.2 (xloD / 8) ((xhiD - 1) / 8)) = true := by
        split at hj_ok
        · exact absurd hj_ok Bool.false_ne_true
        · assumption
      simp only [Bool.and_eq_true] at hokD
      rcases hokD with ⟨hokDL, hokDH⟩
      rw [hqLo] at hokDL; rw [hpHi, hqHi] at hokDH
      dsimp only at hokDL hokDH
      -- Lower bound (`isHi = false`):
      constructor
      · by_cases hdl0 : dl = 0
        · rw [hdl0]; simp
        · have hpack_v : packRes.2.2.2.1 = packPoly (6 * W_POLY) 1 (fun _ => (dl + 100) * D_H34_S6) := by
            rw [hpspec.2.2.1.1, show getPacked30 cLo i = dl from rfl, ite_eq_right hdl0]; unfold packPoly; simp
          rw [hpack_v, Nat.mul_comm _ 6, Nat.mul_comm _ 12, packPoly_smul, packPoly_smul] at hokDL
          have hsound := checkH34HalfSwar_sound
            (fun t => 6 * polyQ_lo_nat (getPacked20 aLoP) 2 (6 * (i + 1)) t)
            (fun t => 12 * polyQ_lo_nat (getPacked20 aLoP) 3 (6 * (i + 1)) t)
            (fun t _ => by have := polyQ_lo_nat_le (getPacked20 aLoP) (r := 2) (by omega) haLo_le (6 * (i + 1)) t; omega)
            (fun t _ => by have := polyQ_lo_nat_le (getPacked20 aLoP) (r := 3) (by omega) haLo_le (6 * (i + 1)) t; omega)
            (by omega) (fun _ => dl + 100) (fun _ _ => by omega)
            (by dsimp only [xloD]; omega) (by dsimp only [xloD, xhiD]; omega) (by dsimp only [xhiD]; omega)
            hokDL 0 (by omega) k (by omega) (by omega) y hky1 hky2
          have hHeq := hcast_g
            (fun t => 6 * polyQ_lo_nat (getPacked20 aLoP) 2 (6 * (i + 1)) t)
            (fun t => 12 * polyQ_lo_nat (getPacked20 aLoP) 3 (6 * (i + 1)) t)
            (polyG2_lo a_lo i i) (polyG3_lo a_lo i i)
            (fun t _ => by unfold polyG2_lo; rw [ite_eq_right (by omega), zero_add, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring)
            (fun t _ => by unfold polyG3_lo; rw [ite_eq_right (by omega), zero_add, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring)
          rw [hHeq] at hsound
          have : (dl : ℝ) / 1000000 ≤ H34_bspline (polyG2_lo a_lo i i) (polyG3_lo a_lo i i) y - 1 / 10000 := by
            push_cast at hsound; linarith
          exact le_trans this (le_max_right _ _)
      -- Upper bound (`isHi = true`):
      · have hpack_v : packRes.2.2.2.2 = packPoly (6 * W_POLY) 1 (fun _ => (dh - 100) * D_H34_S6) := by
          rw [hpspec.2.2.1.2, show getPacked30 cHi i = dh from rfl]; unfold packPoly; simp
        let g2h : ℕ → ℕ := fun t => (if 38 ≤ i then 6 * polyP_nat (getPacked20 aHiP) 2 (6 * (i + 1)) t else 0) +
          6 * polyQ_hi_nat (getPacked20 aHiP) 2 (6 * i) t
        let g3h : ℕ → ℕ := fun t => (if 38 ≤ i then 8 * polyP_nat (getPacked20 aHiP) 3 (6 * (i + 1)) t else 0) +
          12 * polyQ_hi_nat (getPacked20 aHiP) 3 (6 * i) t
        have hG2h_eq : (match Nat.ble 38 i with
            | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aHiP) 2 (6 * (i + 1))) * 6
            | false => 0) + packPoly W_POLY 1000 (polyQ_hi_nat (getPacked20 aHiP) 2 (6 * i)) * 6 =
            packPoly W_POLY 1000 g2h := by
          cases hb : Nat.ble 38 i with
          | true =>
            have h38 : 38 ≤ i := Nat.le_of_ble_eq_true hb
            rw [Nat.mul_comm _ 6, Nat.mul_comm _ 6, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g2h]; rw [ite_eq_left h38]
          | false =>
            have h38 : ¬(38 ≤ i) := by have := lt_of_ble_eq_false hb; omega
            rw [zero_add, Nat.mul_comm _ 6, packPoly_smul]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g2h]; rw [ite_eq_right h38, zero_add]
        have hG3h_eq : (match Nat.ble 38 i with
            | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aHiP) 3 (6 * (i + 1))) * 8
            | false => 0) + packPoly W_POLY 1000 (polyQ_hi_nat (getPacked20 aHiP) 3 (6 * i)) * 12 =
            packPoly W_POLY 1000 g3h := by
          cases hb : Nat.ble 38 i with
          | true =>
            have h38 : 38 ≤ i := Nat.le_of_ble_eq_true hb
            rw [Nat.mul_comm _ 8, Nat.mul_comm _ 12, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g3h]; rw [ite_eq_left h38]
          | false =>
            have h38 : ¬(38 ≤ i) := by have := lt_of_ble_eq_false hb; omega
            rw [zero_add, Nat.mul_comm _ 12, packPoly_smul]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g3h]; rw [ite_eq_right h38, zero_add]
        rw [hpack_v, hG2h_eq, hG3h_eq] at hokDH
        have hsound := checkH34HalfSwar_sound g2h g3h
          (fun t _ => by
            dsimp only [g2h]
            have h1 := polyP_nat_le (getPacked20 aHiP) (r := 2) (u := 6 * (i + 1)) (by omega) haHi_le t
            have h2 := polyQ_hi_nat_le (getPacked20 aHiP) (r := 2) (by omega) haHi_le (6 * i) t
            split_ifs <;> omega)
          (fun t _ => by
            dsimp only [g3h]
            have h1 := polyP_nat_le (getPacked20 aHiP) (r := 3) (u := 6 * (i + 1)) (by omega) haHi_le t
            have h2 := polyQ_hi_nat_le (getPacked20 aHiP) (r := 3) (by omega) haHi_le (6 * i) t
            split_ifs <;> omega)
          (by omega) (fun _ => dh - 100) (fun _ _ => by omega)
          (by dsimp only [xloD]; omega) (by dsimp only [xloD, xhiD]; omega) (by dsimp only [xhiD]; omega)
          hokDH 0 (by omega) k (by omega) (by omega) y hky1 hky2
        have hHeq := hcast_g g2h g3h (polyG2_hi a_hi i i) (polyG3_hi a_hi i i)
          (fun t _ => by
            dsimp only [g2h]; unfold polyG2_hi
            by_cases h38 : 38 ≤ i
            · rw [ite_eq_left h38, ite_eq_left ⟨h38, rfl⟩, ← polyP_nat_cast, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring
            · rw [ite_eq_right h38, ite_eq_right (by omega), ite_eq_right h38, zero_add, zero_add, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring)
          (fun t _ => by
            dsimp only [g3h]; unfold polyG3_hi
            by_cases h38 : 38 ≤ i
            · rw [ite_eq_left h38, ite_eq_left ⟨h38, rfl⟩, ← polyP_nat_cast, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring
            · rw [ite_eq_right h38, ite_eq_right (by omega), ite_eq_right h38, zero_add, zero_add, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring)
        rw [hHeq] at hsound
        have hsub : ((dh - 100 : ℕ) : ℝ) = (dh : ℝ) - 100 := by rw [Nat.cast_sub hdl_dh.2.1]; norm_num
        rw [hsub] at hsound; linarith
    · -- Off-diagonal case (`i < j`, `count = j`, `r = j - 1 - i`).
      have hiltj : i < j := by omega
      have hjne0 : j ≠ 0 := by omega
      set xloL := 3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))
      set xhiL := 3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)
      set r := j - 1 - i
      have hr_lt : r < j := by omega
      set xloIJ := 3 * tL + 11520 - 16 * (144 + 6 * (i + 1) + 6 * (j + 1))
      set xhiIJ := 3 * tR + 11520 - 16 * (144 + 6 * i + 6 * j)
      have hxlo_ge : 8 ≤ xloIJ := by dsimp only [xloIJ]; omega
      have hx_lt : xloIJ < xhiIJ := by dsimp only [xloIJ, xhiIJ]; omega
      have hy1' : (((xloIJ : ℤ) - 11520 : ℤ) : ℝ) / 16 ≤ y := by
        have : (xloIJ : ℤ) - 11520 = 3 * (tL : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((j : ℤ) + 1)) := by
          dsimp only [xloIJ]; omega
        rw [this]; exact hy1
      have hy2' : y ≤ (((xhiIJ : ℤ) - 11520 : ℤ) : ℝ) / 16 := by
        have : (xhiIJ : ℤ) - 11520 = 3 * (tR : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (j : ℤ)) := by
          dsimp only [xhiIJ]; omega
        rw [this]; exact hy2
      rcases exists_half_cell hxlo_ge hx_lt hy1' hy2' with ⟨k, hk1, hk2, hky1, hky2⟩
      have hk1' : xloL / 8 + 12 * r ≤ k := by dsimp only [xloL, xloIJ, r] at *; omega
      have hk2' : k ≤ (xhiL - 1) / 8 + 12 * r := by dsimp only [xhiL, xhiIJ, r] at *; omega
      have hokO : (checkH34HalfSwar
          ((match Nat.ble 38 j with | true => (BTree.get 10 pLoT (6 * j)).2.1 * 3 | false => 0) +
            (BTree.get 10 qLoT (6 * (j + 1))).1 * 6)
          ((match Nat.ble 38 j with | true => (BTree.get 10 pLoT (6 * j)).2.2.1 * 4 | false => 0) +
            (BTree.get 10 qLoT (6 * (j + 1))).2.1 * 12) false j packRes.2.1 (xloL / 8) ((xhiL - 1) / 8) &&
          checkH34HalfSwar
          ((match Nat.ble 38 j with | true => (BTree.get 10 pHiT (6 * (j + 1))).2.1 * 3 | false => 0) +
            (BTree.get 10 qHiT (6 * j)).1 * 6)
          ((match Nat.ble 38 j with | true => (BTree.get 10 pHiT (6 * (j + 1))).2.2.1 * 4 | false => 0) +
            (BTree.get 10 qHiT (6 * j)).2.1 * 12) true j packRes.2.2.1 (xloL / 8) ((xhiL - 1) / 8)) = true := by
        split at hj_ok
        · exact absurd hj_ok Bool.false_ne_true
        · have hjbeq : Nat.beq j 0 = false := by cases h : Nat.beq j 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hjne0
          rw [hjbeq] at hj_ok; dsimp only at hj_ok; exact hj_ok
      simp only [Bool.and_eq_true] at hokO
      rcases hokO with ⟨hokOL, hokOH⟩
      rw [hpLo, hqLo] at hokOL; rw [hpHi, hqHi] at hokOH
      dsimp only at hokOL hokOH
      have hloV_eq : packRes.2.1 = packPoly (6 * W_POLY) j (fun s =>
          (if getPacked30 cLo (j - 1 - s) = 0 then 0 else getPacked30 cLo (j - 1 - s) + 100) * D_H34_S6) := by
        rw [hpspec.2.2.2.1, Nat.zero_shiftLeft, zero_add]; unfold packPoly
        exact Finset.sum_congr rfl fun s _ => by dsimp only; split_ifs <;> simp
      have hhiV_eq : packRes.2.2.1 = packPoly (6 * W_POLY) j (fun s =>
          (getPacked30 cHi (j - 1 - s) - 100) * D_H34_S6) := by
        rw [hpspec.2.2.2.2, Nat.zero_shiftLeft, zero_add]
      constructor
      · by_cases hdl0 : dl = 0
        · rw [hdl0]; simp
        · let g2l : ℕ → ℕ := fun t => (if 38 ≤ j then 3 * polyP_nat (getPacked20 aLoP) 2 (6 * j) t else 0) +
            6 * polyQ_lo_nat (getPacked20 aLoP) 2 (6 * (j + 1)) t
          let g3l : ℕ → ℕ := fun t => (if 38 ≤ j then 4 * polyP_nat (getPacked20 aLoP) 3 (6 * j) t else 0) +
            12 * polyQ_lo_nat (getPacked20 aLoP) 3 (6 * (j + 1)) t
          have hG2l_eq : (match Nat.ble 38 j with
              | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aLoP) 2 (6 * j)) * 3
              | false => 0) + packPoly W_POLY 1000 (polyQ_lo_nat (getPacked20 aLoP) 2 (6 * (j + 1))) * 6 =
              packPoly W_POLY 1000 g2l := by
            cases hb : Nat.ble 38 j with
            | true =>
              have h38 : 38 ≤ j := Nat.le_of_ble_eq_true hb
              rw [Nat.mul_comm _ 3, Nat.mul_comm _ 6, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
              exact Finset.sum_congr rfl fun t _ => by dsimp only [g2l]; rw [ite_eq_left h38]
            | false =>
              have h38 : ¬(38 ≤ j) := by have := lt_of_ble_eq_false hb; omega
              rw [zero_add, Nat.mul_comm _ 6, packPoly_smul]; unfold packPoly
              exact Finset.sum_congr rfl fun t _ => by dsimp only [g2l]; rw [ite_eq_right h38, zero_add]
          have hG3l_eq : (match Nat.ble 38 j with
              | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aLoP) 3 (6 * j)) * 4
              | false => 0) + packPoly W_POLY 1000 (polyQ_lo_nat (getPacked20 aLoP) 3 (6 * (j + 1))) * 12 =
              packPoly W_POLY 1000 g3l := by
            cases hb : Nat.ble 38 j with
            | true =>
              have h38 : 38 ≤ j := Nat.le_of_ble_eq_true hb
              rw [Nat.mul_comm _ 4, Nat.mul_comm _ 12, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
              exact Finset.sum_congr rfl fun t _ => by dsimp only [g3l]; rw [ite_eq_left h38]
            | false =>
              have h38 : ¬(38 ≤ j) := by have := lt_of_ble_eq_false hb; omega
              rw [zero_add, Nat.mul_comm _ 12, packPoly_smul]; unfold packPoly
              exact Finset.sum_congr rfl fun t _ => by dsimp only [g3l]; rw [ite_eq_right h38, zero_add]
          rw [hloV_eq, hG2l_eq, hG3l_eq] at hokOL
          have hsound := checkH34HalfSwar_sound g2l g3l
            (fun t _ => by
              dsimp only [g2l]
              have h1 := polyP_nat_le (getPacked20 aLoP) (r := 2) (u := 6 * j) (by omega) haLo_le t
              have h2 := polyQ_lo_nat_le (getPacked20 aLoP) (r := 2) (by omega) haLo_le (6 * (j + 1)) t
              split_ifs <;> omega)
            (fun t _ => by
              dsimp only [g3l]
              have h1 := polyP_nat_le (getPacked20 aLoP) (r := 3) (u := 6 * j) (by omega) haLo_le t
              have h2 := polyQ_lo_nat_le (getPacked20 aLoP) (r := 3) (by omega) haLo_le (6 * (j + 1)) t
              split_ifs <;> omega)
            (by omega) (fun s => if getPacked30 cLo (j - 1 - s) = 0 then 0 else getPacked30 cLo (j - 1 - s) + 100)
            (fun s hs => by have := hpspec.2.1 (j - 1 - s) (by omega); split_ifs <;> omega)
            (by dsimp only [xloL]; omega) (by dsimp only [xloL, xhiL]; omega) (by dsimp only [xhiL]; omega)
            hokOL r hr_lt k hk1' hk2' y hky1 hky2
          have hHeq := hcast_g g2l g3l (polyG2_lo a_lo i j) (polyG3_lo a_lo i j)
            (fun t _ => by
              dsimp only [g2l]; unfold polyG2_lo
              by_cases h38 : 38 ≤ j
              · rw [ite_eq_left h38, ite_eq_left ⟨h38, hiltj⟩, ← polyP_nat_cast, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring
              · rw [ite_eq_right h38, ite_eq_right (by omega), zero_add, zero_add, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring)
            (fun t _ => by
              dsimp only [g3l]; unfold polyG3_lo
              by_cases h38 : 38 ≤ j
              · rw [ite_eq_left h38, ite_eq_left ⟨h38, hiltj⟩, ← polyP_nat_cast, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring
              · rw [ite_eq_right h38, ite_eq_right (by omega), zero_add, zero_add, ← polyQ_lo_nat_cast _ (by omega)]; push_cast; ring)
          have hr_sub : j - 1 - r = i := by omega
          rw [hHeq, hr_sub, ite_eq_right hdl0] at hsound
          have : (dl : ℝ) / 1000000 ≤ H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - 1 / 10000 := by
            push_cast at hsound; linarith
          exact le_trans this (le_max_right _ _)
      · let g2h : ℕ → ℕ := fun t => (if 38 ≤ j then 3 * polyP_nat (getPacked20 aHiP) 2 (6 * (j + 1)) t else 0) +
          6 * polyQ_hi_nat (getPacked20 aHiP) 2 (6 * j) t
        let g3h : ℕ → ℕ := fun t => (if 38 ≤ j then 4 * polyP_nat (getPacked20 aHiP) 3 (6 * (j + 1)) t else 0) +
          12 * polyQ_hi_nat (getPacked20 aHiP) 3 (6 * j) t
        have hG2h_eq : (match Nat.ble 38 j with
            | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aHiP) 2 (6 * (j + 1))) * 3
            | false => 0) + packPoly W_POLY 1000 (polyQ_hi_nat (getPacked20 aHiP) 2 (6 * j)) * 6 =
            packPoly W_POLY 1000 g2h := by
          cases hb : Nat.ble 38 j with
          | true =>
            have h38 : 38 ≤ j := Nat.le_of_ble_eq_true hb
            rw [Nat.mul_comm _ 3, Nat.mul_comm _ 6, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g2h]; rw [ite_eq_left h38]
          | false =>
            have h38 : ¬(38 ≤ j) := by have := lt_of_ble_eq_false hb; omega
            rw [zero_add, Nat.mul_comm _ 6, packPoly_smul]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g2h]; rw [ite_eq_right h38, zero_add]
        have hG3h_eq : (match Nat.ble 38 j with
            | true => packPoly W_POLY 1000 (polyP_nat (getPacked20 aHiP) 3 (6 * (j + 1))) * 4
            | false => 0) + packPoly W_POLY 1000 (polyQ_hi_nat (getPacked20 aHiP) 3 (6 * j)) * 12 =
            packPoly W_POLY 1000 g3h := by
          cases hb : Nat.ble 38 j with
          | true =>
            have h38 : 38 ≤ j := Nat.le_of_ble_eq_true hb
            rw [Nat.mul_comm _ 4, Nat.mul_comm _ 12, packPoly_smul, packPoly_smul, packPoly_add]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g3h]; rw [ite_eq_left h38]
          | false =>
            have h38 : ¬(38 ≤ j) := by have := lt_of_ble_eq_false hb; omega
            rw [zero_add, Nat.mul_comm _ 12, packPoly_smul]; unfold packPoly
            exact Finset.sum_congr rfl fun t _ => by dsimp only [g3h]; rw [ite_eq_right h38, zero_add]
        rw [hhiV_eq, hG2h_eq, hG3h_eq] at hokOH
        have hsound := checkH34HalfSwar_sound g2h g3h
          (fun t _ => by
            dsimp only [g2h]
            have h1 := polyP_nat_le (getPacked20 aHiP) (r := 2) (u := 6 * (j + 1)) (by omega) haHi_le t
            have h2 := polyQ_hi_nat_le (getPacked20 aHiP) (r := 2) (by omega) haHi_le (6 * j) t
            split_ifs <;> omega)
          (fun t _ => by
            dsimp only [g3h]
            have h1 := polyP_nat_le (getPacked20 aHiP) (r := 3) (u := 6 * (j + 1)) (by omega) haHi_le t
            have h2 := polyQ_hi_nat_le (getPacked20 aHiP) (r := 3) (by omega) haHi_le (6 * j) t
            split_ifs <;> omega)
          (by omega) (fun s => getPacked30 cHi (j - 1 - s) - 100)
          (fun s hs => by have := hpspec.2.1 (j - 1 - s) (by omega); omega)
          (by dsimp only [xloL]; omega) (by dsimp only [xloL, xhiL]; omega) (by dsimp only [xhiL]; omega)
          hokOH r hr_lt k hk1' hk2' y hky1 hky2
        have hHeq := hcast_g g2h g3h (polyG2_hi a_hi i j) (polyG3_hi a_hi i j)
          (fun t _ => by
            dsimp only [g2h]; unfold polyG2_hi
            by_cases h38 : 38 ≤ j
            · rw [ite_eq_left h38, ite_eq_right (by omega), ite_eq_left h38, ← polyP_nat_cast, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring
            · rw [ite_eq_right h38, ite_eq_right (by omega), ite_eq_right h38, zero_add, zero_add, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring)
          (fun t _ => by
            dsimp only [g3h]; unfold polyG3_hi
            by_cases h38 : 38 ≤ j
            · rw [ite_eq_left h38, ite_eq_right (by omega), ite_eq_left h38, ← polyP_nat_cast, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring
            · rw [ite_eq_right h38, ite_eq_right (by omega), ite_eq_right h38, zero_add, zero_add, ← polyQ_hi_nat_cast _ (by omega)]; push_cast; ring)
        have hr_sub : j - 1 - r = i := by omega
        rw [hHeq, hr_sub] at hsound
        have hsub : ((dh - 100 : ℕ) : ℝ) = (dh : ℝ) - 100 := by rw [Nat.cast_sub hdl_dh.2.1]; norm_num
        rw [hsub] at hsound; linarith




end Erdos390Stage4ShellsCertCheck
