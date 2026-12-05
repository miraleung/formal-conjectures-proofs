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
public import Erdos36.Ws60Bridge
import Erdos36.Ws60CertLib

/-!
# Verified 90-Step Upper-Bound Certificate for Erdős Problem 36

This module defines an explicit 90-step rational density profile `stepH : Fin 90 → ℝ`
with denominator `10000` and proves via pure Lean kernel reduction (`rfl` on
`Erdos36.Ws60CertLib.checkCert64`) that its normalized discrete
cross-correlation is uniformly bounded by `342807127 / 900000000 < 0.380926853433087`.
-/

@[expose] public section

namespace Erdos36.Ws60Cert

/-- Explicit 90-step numerator profile scaled by `D = 10000`, summing to `450000`. -/
def certA : List ℕ :=
  [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1463, 8511, 4512, 9694, 8799, 7393, 399, 486, 331, 4063,
    7298, 7270, 6925, 1631, 6055, 8910, 7276, 4712, 2807, 4669,
    7300, 6101, 7437, 7321, 8095, 8470, 5913, 7483, 10000, 9274,
    8632, 5908, 10000, 9140, 10000, 9525, 10000, 9938, 10000, 8106,
    9586, 7244, 7483, 5913, 8469, 8095, 7321, 7437, 6101, 7299,
    4669, 2807, 4712, 7276, 8910, 6055, 1631, 6925, 7270, 7298,
    4064, 331, 486, 399, 7393, 8800, 9694, 4511, 8511, 1463,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

/-- Normalized 90-step density profile `stepH : Fin 90 → ℝ`. -/
noncomputable def stepH : Fin 90 → ℝ :=
  fun i => (certA.getD i.val 0 : ℝ) / 10000

set_option maxRecDepth 4000 in
private theorem cert_ok : Erdos36.Ws60CertLib.checkCert64 certA 90 10000 3428071270 = true := rfl

/-- Every entry of `stepH` lies in `[0, 1]`. -/
theorem stepH_mem_Icc (i : Fin 90) : 0 ≤ stepH i ∧ stepH i ≤ 1 := by
  have hle : certA.getD i.val 0 ≤ 10000 :=
    Erdos36.Ws60CertLib.checkCert64_le certA 90 10000 3428071270 cert_ok i
  unfold stepH
  constructor
  · positivity
  · rw [div_le_one (by norm_num : (0 : ℝ) < 10000)]
    exact_mod_cast hle

/-- The entries of `stepH` sum to `90 / 2`. -/
theorem sum_stepH : ∑ i : Fin 90, stepH i = (90 : ℝ) / 2 := by
  have hsum : 2 * (∑ i : Fin 90, certA.getD i.val 0) = 90 * 10000 :=
    Erdos36.Ws60CertLib.checkCert64_sum certA 90 10000 3428071270 cert_ok
  unfold stepH
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hsum_real : (2 : ℝ) * ((∑ i : Fin 90, certA.getD i.val 0 : ℕ) : ℝ) = 90 * 10000 := by
    exact_mod_cast hsum
  linarith

/-- Uniform cross-correlation bound for `stepH` across all integer shifts `r : ℤ`. -/
theorem gridConv_stepH_le (r : ℤ) :
    (2 / (90 : ℝ)) * Erdos36.Ws60Bridge.gridConv stepH r ≤ (342807127 : ℝ) / 900000000 := by
  by_cases hr : -(90 : ℤ) < r ∧ r < (90 : ℤ)
  · have hle : ∀ i : Fin 90, certA.getD i.val 0 ≤ 10000 :=
      Erdos36.Ws60CertLib.checkCert64_le certA 90 10000 3428071270 cert_ok
    have hov : 2 * ∑ i : Fin 90,
        (if _ : 0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < ((90 : ℕ) : ℤ) then
          certA.getD i.val 0 * (10000 - certA.getD ((i : ℤ) + r).toNat 0)
        else 0) ≤ 3428071270 :=
      Erdos36.Ws60CertLib.checkCert64_overlap certA 90 10000 3428071270 cert_ok r hr.1 hr.2
    have hconv_eq :
        Erdos36.Ws60Bridge.gridConv stepH r =
          ((∑ i : Fin 90,
            (if _ : 0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < ((90 : ℕ) : ℤ) then
              certA.getD i.val 0 * (10000 - certA.getD ((i : ℤ) + r).toNat 0)
            else 0) : ℕ) : ℝ) / (10000 * 10000) := by
      unfold Erdos36.Ws60Bridge.gridConv stepH
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hcond : 0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < ((90 : ℕ) : ℤ)
      · rw [dite_eq_left hcond, dite_eq_left hcond]
        let j : Fin 90 := ⟨((i : ℤ) + r).toNat, by omega⟩
        have hj : certA.getD j.val 0 ≤ 10000 := hle j
        have hsub : (1 : ℝ) - (certA.getD j.val 0 : ℝ) / 10000 =
            ((10000 - certA.getD j.val 0 : ℕ) : ℝ) / 10000 := by
          rw [Nat.cast_sub hj]
          push_cast
          ring
        change (certA.getD i.val 0 : ℝ) / 10000 * (1 - (certA.getD j.val 0 : ℝ) / 10000) =
          ((certA.getD i.val 0 * (10000 - certA.getD j.val 0) : ℕ) : ℝ) / (10000 * 10000)
        rw [hsub, Nat.cast_mul]
        ring
      · rw [dite_eq_right hcond, dite_eq_right hcond]
        simp
    rw [hconv_eq]
    have hov_real : (2 : ℝ) * ((∑ i : Fin 90,
        (if _ : 0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < ((90 : ℕ) : ℤ) then
          certA.getD i.val 0 * (10000 - certA.getD ((i : ℤ) + r).toNat 0)
        else 0) : ℕ) : ℝ) ≤ (3428071270 : ℝ) := by
      exact_mod_cast hov
    linarith
  · have hzero : Erdos36.Ws60Bridge.gridConv stepH r = 0 := by
      unfold Erdos36.Ws60Bridge.gridConv
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < 90) := by omega
      simp [hnot]
    rw [hzero]
    norm_num

end Erdos36.Ws60Cert
