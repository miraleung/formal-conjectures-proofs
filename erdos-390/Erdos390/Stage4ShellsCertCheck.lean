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
public import Erdos390.Stage4ShellsCertCheckC
public import Erdos390.Stage4ShellsCertCheckE
public import Erdos390.Stage4ShellsPeel
public import Erdos390.Stage4ShellsBridge
public import Erdos390.Stage4ShellsCertOp

/-!
# Stage 4.2 Micro-Shell Certificate Assembly (`Erdos390Stage4ShellsCertCheck`)

Section 6 top-level soundness module:
1. `Stage4ShellsTargetStrict`: exact micro-shell decomposition contract with `75 * T0 ≤ 100 * T`
   (definitionally identical to `Erdos390Stage4PackGlue.Stage4ShellsProp`).
2. `cellRealBounds_of_cert`: converts any kernel-verified `checkCell c = true` into an explicit
   `CellRealBounds` record for `Erdos390Stage4ShellsCertOp.solve_bin_of_real_bounds`.
3. `checkCoverAux_mem`: extracts a covering cell for any `T` with `4800 * T0 ≤ 6400 * T ≤ 6408 * T0`.
4. `stage4_shells_of_cell_cover`: combines `profile_bounds_of_bands`, `peel_bad_shells`,
   `cellRealBounds_of_cert`, `solve_bin_of_real_bounds`, and `combine_peel_and_bin` to discharge
   `Stage4ShellsTargetStrict`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open Erdos390Stage4ShellsCore
open Erdos390Stage4ShellsBin
open Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon
open Erdos390Stage4ShellsCertGeom
open Erdos390Stage4ShellsCertAlgo
open Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertDec
open Erdos390Stage4ShellsCertOp

/-- Exact combinatorial micro-shell decomposition contract with strict rational lower bound
`75 * T0 ≤ 100 * T`, matching `Erdos390Stage4PackGlue.Stage4ShellsProp` verbatim. -/
def Stage4ShellsTargetStrict : Prop :=
  ∃ T_min : ℕ, ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
    T_min ≤ T0 →
    75 * T0 ≤ 100 * T → T ≤ T0 + 13 →
    6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
    65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
    35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
    (∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) →
    (∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
    (∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
    ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
      (∀ t ∈ Ω, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
        (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
        A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T) ∧
      (∀ t ∈ Ω, 0 ≤ W t ∧ W t ≤ 20000 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ Finset.Icc A B,
        (∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t) = R k) ∧
      (∀ j ∈ Finset.Icc A B, (∃ t ∈ Ω, t.2 = j) →
        (1 / 1000 : ℝ) * R j ≤ ∑ t ∈ Ω.filter (fun t => t.2 = j), W t)

private lemma bool_match_true {b : Bool} {k : Bool}
    (h : (match b with | false => false | true => k) = true) :
    b = true ∧ k = true := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

lemma checkCell_spec (c : CellCert) (hok : checkCell c = true) :
    let brMRowT := mkBrMRowT c
    let FRowT := mkFRowT c
    let RRowT := mkRRowT c
    let h34LoColT := mkH34LoColT c
    let h34HiColT := mkH34HiColT c
    let aLoP := mkALoP c.tL_num c.tR_num brMRowT
    let aHiP := mkAHiP c.tL_num c.tR_num brMRowT
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
    let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
    let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
    let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
    let pInfoP := mkPInfoP c.tL_num c.tR_num
    let s3P := mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT
    let btP := mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P
    let resP := mkResP c.tL_num c.tR_num brMRowT pInfoP s3P
    let urC2P := mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP
    let uraP := mkUraP btP resP urC2P
    let errQP := mkErrQP
    let eaFP := mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP
    let eaP := mkEaP eaFP
    let evP := mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP
    let bTotP := mkBTotP RRowT urC2P uraP eaP evP
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP c.z_packed
    let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
    let rowBoundsP := mkRowBoundsP c.tL_num c.tR_num c.z_packed
      FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
    checkBasic c brMRowT FRowT RRowT = true ∧
    checkABounds aLoP aHiP = true ∧
    checkPInfoSpan pInfoP = true ∧
    checkS3Pos c.tL_num c.tR_num pInfoP s3P = true ∧
    checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP = true ∧
    checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT = true ∧
    checkBtBounds btP = true ∧
    checkResBounds resP = true ∧
    checkC2Bounds urC2P = true ∧
    checkEaFBounds eaFP = true ∧
    checkSuperKzZLe c RRowT numRP bTotP rowBoundsP = true ∧
    checkExpCap c.tL_num c.al_nat aHiP = true := by
  unfold checkCell at hok
  generalize hbrM : mkBrMRowT c = brMRowT at hok
  generalize hFR : mkFRowT c = FRowT at hok
  generalize hRR : mkRRowT c = RRowT at hok
  generalize hh34L : mkH34LoColT c = h34LoColT at hok
  generalize hh34H : mkH34HiColT c = h34HiColT at hok
  obtain ⟨hBasic, hok⟩ := bool_match_true hok
  generalize haLo : mkALoP c.tL_num c.tR_num brMRowT = aLoP at hok
  generalize haHi : mkAHiP c.tL_num c.tR_num brMRowT = aHiP at hok
  obtain ⟨hABounds, hok⟩ := bool_match_true hok
  generalize hpLo : btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)) = pLoT at hok
  generalize hqLo : btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT) = qLoT at hok
  generalize hpHi : btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)) = pHiT at hok
  generalize hqHi : btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT) = qHiT at hok
  generalize hpInfo : mkPInfoP c.tL_num c.tR_num = pInfoP at hok
  obtain ⟨hPInfo, hok⟩ := bool_match_true hok
  generalize hs3 : mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT = s3P at hok
  obtain ⟨hS3, hok⟩ := bool_match_true hok
  obtain ⟨hFin, hok⟩ := bool_match_true hok
  obtain ⟨hH34, hok⟩ := bool_match_true hok
  generalize hbt : mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P = btP at hok
  obtain ⟨hBt, hok⟩ := bool_match_true hok
  generalize hres : mkResP c.tL_num c.tR_num brMRowT pInfoP s3P = resP at hok
  obtain ⟨hRes, hok⟩ := bool_match_true hok
  generalize hurC2 : mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP = urC2P at hok
  obtain ⟨hC2, hok⟩ := bool_match_true hok
  generalize hura : mkUraP btP resP urC2P = uraP at hok
  generalize herrQ : mkErrQP = errQP at hok
  generalize heaF : mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP = eaFP at hok
  obtain ⟨hEaF, hok⟩ := bool_match_true hok
  generalize hea : mkEaP eaFP = eaP at hok
  generalize hev : mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP = evP at hok
  generalize hbTot : mkBTotP RRowT urC2P uraP eaP evP = bTotP at hok
  generalize haLoS : mkALoSP aLoP = aLoSP at hok
  generalize haHiS : mkAHiSP aHiP = aHiSP at hok
  generalize haHiZ : mkAHiZP aHiSP c.z_packed = aHiZP at hok
  generalize hnumR : mkNumRP FRowT RRowT aLoSP aHiSP aHiZP = numRP at hok
  generalize hrowB : mkRowBoundsP c.tL_num c.tR_num c.z_packed
    FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP = rowBoundsP at hok
  obtain ⟨hSuper, hExp⟩ := bool_match_true hok
  subst hbrM hFR hRR hh34L hh34H haLo haHi hpLo hqLo hpHi hqHi hpInfo hs3 hbt hres hurC2
    hura herrQ heaF hea hev hbTot haLoS haHiS haHiZ hnumR hrowB
  exact ⟨hBasic, hABounds, hPInfo, hS3, hFin, hH34, hBt, hRes, hC2, hEaF, hSuper, hExp⟩

lemma exists_regMask_ne_zero_of_strictPartnerIn {tL tR q : ℕ}
    (ht : tL ≤ tR) (hsp : strictPartnerIn tL tR q) :
    ∃ r : Fin 4, regMask tL tR q r = true ∧ r ≠ 0 := by
  rcases hsp with ⟨hlo, hhi⟩
  set ylo : ℤ := 3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1)
  set yhi : ℤ := 3 * (tR : ℤ) - 16 * (72 + (q : ℤ))
  have hlt : ylo < yhi := by dsimp only [ylo, yhi]; omega
  by_cases h1 : 16 * 420 < yhi
  · refine ⟨1, ?_, by decide⟩
    change decide (16 * 420 < 3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) ∧
      (3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) < 16 * 780 ∨ 345 ≤ q)) = true
    rw [decide_eq_true_iff]
    exact ⟨h1, Or.inl (by dsimp only [ylo, yhi] at hlt hhi ⊢; omega)⟩
  · by_cases h2 : 16 * 300 < yhi
    · refine ⟨2, ?_, by decide⟩
      change decide (16 * 300 < 3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) ∧
        3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) ≤ 16 * 420) = true
      rw [decide_eq_true_iff]
      exact ⟨h2, by dsimp only [ylo, yhi] at hlt h1 ⊢; omega⟩
    · refine ⟨3, ?_, by decide⟩
      change decide (16 * 72 < 3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) ∧
        3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) ≤ 16 * 300) = true
      rw [decide_eq_true_iff]
      exact ⟨by dsimp only [ylo, yhi] at hlt hlo ⊢; omega,
        by dsimp only [ylo, yhi] at hlt h2 ⊢; omega⟩

/-- Convert any kernel-verified cell certificate `checkCell c = true` into a `CellRealBounds`
record preserving `tL_num` and `tR_num`. -/
noncomputable def cellRealBounds_of_cert (c : CellCert) (hok : checkCell c = true) :
    { C : CellRealBounds // C.tL_num = c.tL_num ∧ C.tR_num = c.tR_num } := by
  let brMRowT := mkBrMRowT c
  let FRowT := mkFRowT c
  let RRowT := mkRRowT c
  let h34LoColT := mkH34LoColT c
  let h34HiColT := mkH34HiColT c
  let aLoP := mkALoP c.tL_num c.tR_num brMRowT
  let aHiP := mkAHiP c.tL_num c.tR_num brMRowT
  let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
  let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
  let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
  let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
  let pInfoP := mkPInfoP c.tL_num c.tR_num
  let s3P := mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT
  let btP := mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P
  let resP := mkResP c.tL_num c.tR_num brMRowT pInfoP s3P
  let urC2P := mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP
  let uraP := mkUraP btP resP urC2P
  let errQP := mkErrQP
  let eaFP := mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP
  let eaP := mkEaP eaFP
  let evP := mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP
  let bTotP := mkBTotP RRowT urC2P uraP eaP evP
  let aLoSP := mkALoSP aLoP
  let aHiSP := mkAHiSP aHiP
  let aHiZP := mkAHiZP aHiSP c.z_packed
  let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
  let rowBoundsP := mkRowBoundsP c.tL_num c.tR_num c.z_packed
    FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
  rcases checkCell_spec c hok with
    ⟨hBasic, hABounds, hPInfo, hS3, hFin, hH34, hBt, hRes, hC2, hEaF, hSuper, hExp⟩
  -- Apply Section 1–5 soundness lemmas.
  have hb : BasicOk c brMRowT FRowT RRowT := basicOk_of_checkBasic hBasic
  have haSpec := aLo_aHi_spec hb hABounds
  have haLo_ge : ∀ q < 708, 1000 ≤ getPacked20 aLoP q := fun q hq => (haSpec.1 q hq).1
  have ha_le : ∀ q < 708, getPacked20 aLoP q ≤ getPacked20 aHiP q := fun q hq => (haSpec.1 q hq).2.1
  have haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000 := fun q hq => (haSpec.1 q hq).2.2
  have haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000 :=
    fun q hq => le_trans (ha_le q hq) (haHi_le q hq)
  have hPI : PInfoSpec c.tL_num c.tR_num pInfoP := pInfoSpec_of_check hPInfo
  have hs3Spec := s3_bounds_of_check hb.htL_lo hb.ht_le
    (fun q hq => ⟨haLo_le q hq, haHi_le q hq⟩) hPI hS3
  have hfinSpec := fin_bounds_of_check hb.htL_lo hb.ht_le hb.heta_hi haLo_le hPI hFin
  have hh34Spec := h34_bounds_of_check hb.htL_lo hb.ht_le hb.htR_hi haLo_le haHi_le hH34
  have hh34_sc : ∀ i < 118, ∀ j < 118,
      h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000 :=
    fun i hi j hj => ⟨(hh34Spec.1 i hi j hj).1, (hh34Spec.1 i hi j hj).2.2⟩
  have hbtSpec := bt_bounds_of_check hb.hbrM
    (fun q hq r hr => (haSpec.2 q hq r hr).1)
    (fun q hq r hr => (haSpec.2 q hq r hr).2)
    hPI hs3Spec.1 hBt
  have hresSpec := res_bounds_of_check hb.hbrM hPI hRes
  have hurC2Spec := urC2_bounds_of_check hb.hbrM haLo_ge hPI hC2
  have heaEvSpec := ea_ev_bounds_of_check hb.hbrM haLo_ge haHi_le hPI
    (fun q hq => ⟨(hbtSpec.1 q hq).2.1, (hbtSpec.1 q hq).2.2.2⟩) hEaF
  have haS_spec := aLoS_aHiS_aHiZ_spec haLo_le haHi_le (fun j hj => (hb.hz j hj).2)
  have hkerSpec := bloReal_bhiReal_ker_spec hb.ht_le haLo_le haHi_le hh34_sc hbtSpec.1 hPI
  have hsupSpec := checkSuperKzZLe_sound hb.htL_lo hb.ht_le hb.hc0 hb.heta_lo
    hb.hF hb.hR haLo_le haHi_le ha_le (fun j hj => (hb.hz j hj).2)
    hh34_sc hbtSpec.1 hPI hSuper
  have hexpSpec := checkExpCap_sound hb.hal hExp
  -- Break the `bTotOk -> uraOk -> ura_bounds -> hura_le -> bTot_bounds` chain cleanly.
  have huraOk : ∀ u < 118, uraOkGet uraP u = true := uraOk_of_bTotOk hsupSpec.1
  have huraSpec := ura_bounds_of_ok (fun q hq => (hbtSpec.1 q hq).1) huraOk
  -- Deduce `urLoGet ≤ urHiGet` from `urC2_bounds_of_check`.
  have hur_le : ∀ q < 708, urLoGet urC2P q ≤ urHiGet urC2P q := by
    intro q hq
    have hbtq := hbtSpec.2.1 q hq
    have hres_le : (((resLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 ≤
        (((resHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 := by
      have : (resLoGet resP q : ℝ) ≤ (resHiGet resP q : ℝ) := by exact_mod_cast (hresSpec.1 q hq).1
      linarith
    have ha_leR : (getPacked20 aLoP q : ℝ) / 10000 ≤ (getPacked20 aHiP q : ℝ) / 10000 := by
      have : (getPacked20 aLoP q : ℝ) ≤ (getPacked20 aHiP q : ℝ) := by exact_mod_cast ha_le q hq
      linarith
    have hR : (((urLoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 ≤
        (((urHiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 := by
      by_cases hp : hasPartnerCond c.tL_num c.tR_num q
      · have h := hurC2Spec.2.1 q hq hp _ _ _ _ le_rfl hbtq.2.1 le_rfl hbtq.2.2.2.2.1
          le_rfl hres_le le_rfl ha_leR 0 1 (Or.inl ⟨rfl, rfl⟩)
        exact le_trans h.1 h.2
      · have h := hurC2Spec.1 q hq hp _ _ _ le_rfl hbtq.2.1 le_rfl hres_le le_rfl ha_leR
        exact le_trans h.1 h.2
    have hcast : (urLoGet urC2P q : ℝ) ≤ (urHiGet urC2P q : ℝ) := by linarith
    exact_mod_cast hcast
  -- Deduce `c2_lo ≤ c2_hi` and hence `uraLoGet ≤ uraHiGet`.
  have hc2_leR : ∀ q < 708,
      (((c2LoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 ≤
      (((c2HiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 := by
    intro q hq
    by_cases hp : hasPartnerCond c.tL_num c.tR_num q
    · by_cases hsp : strictPartnerIn c.tL_num c.tR_num q
      · obtain ⟨r, hr_reg, hr_ne⟩ := exists_regMask_ne_zero_of_strictPartnerIn hb.ht_le hsp
        obtain ⟨qp, hqp⟩ := hp.2.2
        have hbtq := hbtSpec.2.1 q hq
        have hres_qp : (((resLoGet resP qp : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 ≤
            (((resHiGet resP qp : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 := by
          have : (resLoGet resP qp : ℝ) ≤ (resHiGet resP qp : ℝ) := by
            exact_mod_cast (hresSpec.1 qp hqp.2.2.1).1
          linarith
        have h := hurC2Spec.2.2.2.2.1 q hq hp r hr_reg hr_ne qp hqp
          _ _ le_rfl hbtq.2.2.2.2.1 le_rfl hres_qp
        exact le_trans h.1 h.2
      · have h := hurC2Spec.2.2.2.1 q hq hp hsp
        exact le_trans h.1 h.2
    · have h := hurC2Spec.2.2.1 q hq hp
      linarith
  have hura_le : ∀ u < 118, uraLoGet uraP u ≤ uraHiGet uraP u := by
    intro u hu
    have h := huraSpec u hu
    have hsum_le :
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
          (((btBdlGet btP (6 * u + sk) : ℝ) / 1000000 + (btBdhGet btP (6 * u + sk) : ℝ) / 1000000) / 2 *
            ((((resAvgLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000) -
           ((btBdhGet btP (6 * u + sk) : ℝ) / 1000000 - (btBdlGet btP (6 * u + sk) : ℝ) / 1000000) / 2 *
            max |(((resLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000|
                |(((resHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000| +
           (((c2LoGet urC2P (6 * u + sk) : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000) ≤
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
          (((btBdlGet btP (6 * u + sk) : ℝ) / 1000000 + (btBdhGet btP (6 * u + sk) : ℝ) / 1000000) / 2 *
            ((((resAvgHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000) +
           ((btBdhGet btP (6 * u + sk) : ℝ) / 1000000 - (btBdlGet btP (6 * u + sk) : ℝ) / 1000000) / 2 *
            max |(((resLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000|
                |(((resHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000| +
           (((c2HiGet urC2P (6 * u + sk) : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro sk hsk
      have hq : 6 * u + sk < 708 := by rw [Finset.mem_range] at hsk; omega
      have hbdm_nn : 0 ≤ ((btBdlGet btP (6 * u + sk) : ℝ) / 1000000 +
          (btBdhGet btP (6 * u + sk) : ℝ) / 1000000) / 2 := by positivity
      have hbdr_nn : 0 ≤ ((btBdhGet btP (6 * u + sk) : ℝ) / 1000000 -
          (btBdlGet btP (6 * u + sk) : ℝ) / 1000000) / 2 := by
        have := (hbtSpec.2.1 _ hq).2.1; linarith
      have hrabs_nn : 0 ≤ max |(((resLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000|
          |(((resHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000| :=
        le_trans (abs_nonneg _) (le_max_left _ _)
      have havg_le : (((resAvgLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 ≤
          (((resAvgHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000 := by
        have : (resAvgLoGet resP (6 * u + sk) : ℝ) ≤ (resAvgHiGet resP (6 * u + sk) : ℝ) := by
          exact_mod_cast (hresSpec.1 _ hq).2.2.1
        linarith
      have hc2q := hc2_leR (6 * u + sk) hq
      have hmul1 := mul_le_mul_of_nonneg_left havg_le hbdm_nn
      have hmul2 : 0 ≤ ((btBdhGet btP (6 * u + sk) : ℝ) / 1000000 -
          (btBdlGet btP (6 * u + sk) : ℝ) / 1000000) / 2 *
          max |(((resLoGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000|
              |(((resHiGet resP (6 * u + sk) : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000| :=
        mul_nonneg hbdr_nn hrabs_nn
      linarith
    have hR : (((uraLoGet uraP u : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 ≤
        (((uraHiGet uraP u : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000 :=
      le_trans h.1 (le_trans hsum_le h.2)
    have hcast : (uraLoGet uraP u : ℝ) ≤ (uraHiGet uraP u : ℝ) := by linarith
    exact_mod_cast hcast
  have hbTotSpec := bTot_bounds_of_ok hur_le hura_le hsupSpec.1
  -- Package `CellRealBounds`.
  let C : CellRealBounds :=
    { tL_num := c.tL_num
      tR_num := c.tR_num
      htL_lo := hb.htL_lo
      ht_le := hb.ht_le
      htR_hi := hb.htR_hi
      brM := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
      a_lo := fun q => (getPacked20 aLoP q : ℝ) / 10000
      a_hi := fun q => (getPacked20 aHiP q : ℝ) / 10000
      F_mid := fun i j => (((getPacked18 (BTree.get 7 FRowT i) j : ℕ) : ℝ) - 50000) / 1000
      R_mat := fun i j => (((getPacked18 (BTree.get 7 RRowT i) j : ℕ) : ℝ) - 50000) / 1000
      z := fun i => (getPacked20 c.z_packed i : ℝ) / 1000000
      c0 := (c.c0_num : ℝ) / 1000
      α := (c.al_nat : ℝ)
      η := (c.eta_num : ℝ) / 1000
      S3_lo := fun q => (s3LoGet s3P q : ℝ) / 1000000
      S3_hi := fun q => (s3HiGet s3P q : ℝ) / 1000000
      H34_lo := fun i j => (h34LoScalar h34LoColT i j : ℝ) / 1000000
      H34_hi := fun i j => (h34HiScalar h34HiColT i j : ℝ) / 1000000
      m1_fin_lo := fun q => (m1FinNat c.tL_num c.tR_num brMRowT pInfoP q : ℝ) / 10000
      bt_d_lo := fun q => (btBdlGet btP q : ℝ) / 1000000
      bt_d_hi := fun q => (btBdhGet btP q : ℝ) / 1000000
      bt_o_lo := fun q => (btBolGet btP q : ℝ) / 1000000
      bt_o_hi := fun q => (btBohGet btP q : ℝ) / 1000000
      res_lo := fun q => (((resLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
      res_hi := fun q => (((resHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
      res_avg_lo := fun q => (((resAvgLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
      res_avg_hi := fun q => (((resAvgHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
      ur_lo := fun q => (((urLoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      ur_hi := fun q => (((urHiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      c2_lo := fun q => (((c2LoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      c2_hi := fun q => (((c2HiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      ura_lo := fun i => (((uraLoGet uraP i : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      ura_hi := fun i => (((uraHiGet uraP i : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
      A_mid := fun u => (((getPacked24 aLoSP u : ℕ) : ℝ) + (getPacked24 aHiSP u : ℕ)) / 24000000
      A_rad := fun u => (((getPacked24 aHiSP u : ℕ) : ℝ) - (getPacked24 aLoSP u : ℕ)) / 24000000
      A_hi := fun j => (getPacked24 aHiSP j : ℝ) / 12000000
      blo := bloReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT
      bhi := bhiReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT
      dF_da_abs := dF_da_absReal c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP
      dF_m1 := dF_m1Real c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP
      Eq_mat := fun i j =>
        (((getPacked18 (BTree.get 7 RRowT i) j : ℕ) : ℝ) - 50000) / 1000 +
        (((getPacked18 (BTree.get 7 FRowT i) j : ℕ) : ℝ) - 50000) / 1000 +
        ∑ u ∈ Finset.range 118,
          ((((getPacked18 (BTree.get 7 RRowT i) u : ℕ) : ℝ) - 50000) / 1000) *
          ((((getPacked24 aLoSP u : ℕ) : ℝ) + (getPacked24 aHiSP u : ℕ)) / 24000000) *
          ((((getPacked18 (BTree.get 7 FRowT u) j : ℕ) : ℝ) - 50000) / 1000)
      ea_f := fun q => (getPacked40 eaFP q : ℝ) / 1000000
      E_a := fun i => (getPacked40 eaP i : ℝ) / 1000000
      E_v := fun i => (getPacked40 evP i : ℝ) / 1000000
      b_tot := fun i => (bTotValGet bTotP i : ℝ) / 1000000
      Kz := fun i =>
        ((rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
          divCeilN (sumRangeN 118 (fun u =>
            absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100 : ℕ) : ℝ) /
          1000000
      M_all := ((computeMAllFin c.al_nat aHiP).1 : ℝ) / 1000000
      M_fin := ((computeMAllFin c.al_nat aHiP).2 : ℝ) / 1000000
      C_w0 := (computeCW0 c.tL_num c.al_nat
        (computeMAllFin c.al_nat aHiP).1 (computeMAllFin c.al_nat aHiP).2 : ℝ) / 1000000
      hbrM_bounds := fun r q hq => by
        have h := hb.hbrM r.1 r.isLt q hq
        have h1 : (1000 : ℝ) ≤ (brMGet brMRowT r.1 q : ℝ) := by exact_mod_cast h.1
        have h2 : (brMGet brMRowT r.1 q : ℝ) ≤ 350000 := by exact_mod_cast h.2
        constructor <;> linarith
      ha_lo_le := fun q hq r hr => by
        have h : (getPacked20 aLoP q : ℝ) ≤ (brMGet brMRowT r.1 q : ℝ) := by
          exact_mod_cast (haSpec.2 q hq r hr).1
        linarith
      ha_hi_ge := fun q hq r hr => by
        have h : (brMGet brMRowT r.1 q : ℝ) ≤ (getPacked20 aHiP q : ℝ) := by
          exact_mod_cast (haSpec.2 q hq r hr).2
        linarith
      ha_lo_bounds := fun q hq => by
        have h1 : (1000 : ℝ) ≤ (getPacked20 aLoP q : ℝ) := by exact_mod_cast haLo_ge q hq
        have h2 : (getPacked20 aLoP q : ℝ) ≤ 350000 := by exact_mod_cast haLo_le q hq
        constructor <;> linarith
      ha_hi_bounds := fun q hq => by
        have h1 : (1000 : ℝ) ≤ (getPacked20 aHiP q : ℝ) := by
          exact_mod_cast le_trans (haLo_ge q hq) (ha_le q hq)
        have h2 : (getPacked20 aHiP q : ℝ) ≤ 350000 := by exact_mod_cast haHi_le q hq
        constructor <;> linarith
      hR_mat_le := fun i hi j hj => by
        have h1 : (0 : ℝ) ≤ (getPacked18 (BTree.get 7 RRowT i) j : ℝ) := Nat.cast_nonneg _
        have h2 : (getPacked18 (BTree.get 7 RRowT i) j : ℝ) ≤ 100000 := by
          exact_mod_cast hb.hR i hi j hj
        rw [abs_le]; constructor <;> linarith
      hF_mid_le := fun i hi j hj => by
        have h1 : (0 : ℝ) ≤ (getPacked18 (BTree.get 7 FRowT i) j : ℝ) := Nat.cast_nonneg _
        have h2 : (getPacked18 (BTree.get 7 FRowT i) j : ℝ) ≤ 100000 := by
          exact_mod_cast hb.hF i hi j hj
        rw [abs_le]; constructor <;> linarith
      hz_bounds := fun i hi => by
        have h := hb.hz i hi
        have h1 : (10000 : ℝ) ≤ (getPacked20 c.z_packed i : ℝ) := by exact_mod_cast h.1
        have h2 : (getPacked20 c.z_packed i : ℝ) ≤ 1000000 := by exact_mod_cast h.2
        constructor <;> linarith
      hc0_bounds := by
        have h : 5 * (c.c0_num : ℝ) ≤ 1000 := by exact_mod_cast hb.hc0
        exact ⟨by positivity, by linarith⟩
      hα_bounds := ⟨Nat.cast_nonneg _, by exact_mod_cast hb.hal⟩
      hη_bounds := by
        have h1 : (100 : ℝ) ≤ (c.eta_num : ℝ) := by exact_mod_cast hb.heta_lo
        have h2 : (c.eta_num : ℝ) ≤ 950 := by exact_mod_cast hb.heta_hi
        constructor <;> linarith
      hS3_nn := hs3Spec.2.1
      hS3_pos_no_partner := hs3Spec.2.2.1
      hS3_pos_partner := hs3Spec.2.2.2.1
      hS3_lo := hs3Spec.2.2.2.2.1
      hS3_hi := hs3Spec.2.2.2.2.2
      hH34_symm := hh34Spec.2.1
      hH34_nn := hh34Spec.2.2.1
      hH34_lo := fun i hi j hj hij y hy1 hy2 => (hh34Spec.2.2.2 i hi j hj hij y hy1 hy2).1
      hH34_hi := fun i hi j hj hij y hy1 hy2 => (hh34Spec.2.2.2 i hi j hj hij y hy1 hy2).2
      hm1_fin_nn := hfinSpec.1
      hm1_fin_spec := hfinSpec.2.1
      hfin_lo := hfinSpec.2.2
      hbt_nn := hbtSpec.2.1
      hbt_no_partner := hbtSpec.2.2.1
      hbt_with_partner := hbtSpec.2.2.2
      hres_abs_le := hresSpec.2.1
      hres_reg0 := hresSpec.2.2.1
      hres_regp := hresSpec.2.2.2
      hur_no_partner := hurC2Spec.1
      hur_with_partner := hurC2Spec.2.1
      hc2_no_partner := hurC2Spec.2.2.1
      hc2_zero_if_not_strict := hurC2Spec.2.2.2.1
      hc2_with_partner := hurC2Spec.2.2.2.2.1
      hc2_abs_le := hurC2Spec.2.2.2.2.2
      hura_bounds := huraSpec
      hE_v_no_partner := heaEvSpec.1
      hE_v_with_partner := heaEvSpec.2.1
      hea_f_no_partner := heaEvSpec.2.2.1
      hea_f_with_partner := heaEvSpec.2.2.2.1
      hea_f_le := heaEvSpec.2.2.2.2.1
      hE_a_sum := heaEvSpec.2.2.2.2.2
      hb_tot := hbTotSpec.2
      hA_c := fun i hi => by
        have hlo_eq : (getPacked24 aLoSP i : ℝ) = ∑ sk ∈ Finset.range 6, (getPacked20 aLoP (6 * i + sk) : ℝ) := by
          exact_mod_cast (haS_spec.1 i hi).1
        have hhi_eq : (getPacked24 aHiSP i : ℝ) = ∑ sk ∈ Finset.range 6, (getPacked20 aHiP (6 * i + sk) : ℝ) := by
          exact_mod_cast (haS_spec.2.1 i hi).1
        have hAlo : (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, (getPacked20 aLoP (6 * i + sk) : ℝ) / 10000 =
            (getPacked24 aLoSP i : ℝ) / 12000000 := by
          rw [hlo_eq, ← Finset.sum_div]; ring
        have hAhi : (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, (getPacked20 aHiP (6 * i + sk) : ℝ) / 10000 =
            (getPacked24 aHiSP i : ℝ) / 12000000 := by
          rw [hhi_eq, ← Finset.sum_div]; ring
        refine ⟨by rw [hAlo, hAhi]; ring, by rw [hAlo, hAhi]; ring, hAhi.symm⟩
      hblo_le_bhi := hsupSpec.2.1
      hker_no_partner := hkerSpec.1
      hker_with_partner := hkerSpec.2
      hdF_da_abs := fun i hi j hj sk hsk => dF_da_absReal_sound hi hj hsk
      hdF_m1 := fun i hi j hj pval hpval => by
        refine dF_m1Real_sound ha_le hi hj (fun sk hsk sl hsl => ?_) pval hpval
        have hR := (hsupSpec.2.1 (6 * i + sk) (by omega) (6 * j + sl) (by omega)).1
        unfold bloReal bhiReal at hR
        have hcast : (bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT
            (6 * i + sk) (6 * j + sl) : ℝ) ≤
          (bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT
            (6 * i + sk) (6 * j + sl) : ℝ) := by linarith
        exact_mod_cast hcast
      hEq_mat := fun _ _ _ _ => rfl
      hKz := hsupSpec.2.2.1
      hKz_le := hsupSpec.2.2.2.1
      hsuper := hsupSpec.2.2.2.2.1
      hz_le := hsupSpec.2.2.2.2.2
      hM_all_nn := hexpSpec.1
      hM_all := hexpSpec.2.1
      hM_fin := hexpSpec.2.2.1
      hC_w0 := hexpSpec.2.2.2.1
      hC_w0_nn := hexpSpec.2.2.2.2.1
      hC_cap := hexpSpec.2.2.2.2.2 }
  exact ⟨C, rfl, rfl⟩

/-- Soundness of `checkCoverAux`: any `T` with `cur * T0 ≤ 6400 * T < 6408 * T0` falls in some
certificate cell `c ∈ certs`. -/
lemma checkCoverAux_mem : ∀ (certs : List CellCert) (cur T0 T : ℕ),
    checkCoverAux cur certs = true →
    cur * T0 ≤ 6400 * T → 6400 * T < 6408 * T0 →
    ∃ c ∈ certs, c.tL_num * T0 ≤ 6400 * T ∧ 6400 * T ≤ c.tR_num * T0
  | [], cur, T0, T, hcov, hlo, hhi => by
    unfold checkCoverAux at hcov
    rw [Nat.ble_eq] at hcov
    have h1 : 6408 * T0 ≤ cur * T0 := Nat.mul_le_mul_right T0 hcov
    omega
  | c :: cs, cur, T0, T, hcov, hlo, hhi => by
    unfold checkCoverAux at hcov
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcov
    by_cases hR : 6400 * T ≤ c.tR_num * T0
    · exact ⟨c, List.mem_cons_self, le_trans (Nat.mul_le_mul_right T0 hcov.1) hlo, hR⟩
    · have hnext : maxN cur c.tR_num * T0 ≤ 6400 * T := by
        rw [maxN_eq]
        rcases max_cases cur c.tR_num with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hlo
        · rw [hm]; omega
      obtain ⟨c', hc', h1, h2⟩ := checkCoverAux_mem cs (maxN cur c.tR_num) T0 T hcov.2 hnext hhi
      exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Master Stage 4.2 micro-shell covering soundness theorem: any verified cell cover of `[4800, 6408]`
discharges `Stage4ShellsTargetStrict`. -/
theorem stage4_shells_of_cell_cover (certs : List CellCert)
    (hcov : checkCover certs = true)
    (hok : ∀ c ∈ certs, checkCell c = true) :
    Stage4ShellsTargetStrict := by
  refine ⟨10 ^ 24, fun T0 T A B k_split R hT0 hT_lo hT_hi hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hband1 htrans hband2 => ?_⟩
  have hprof := profile_bounds_of_bands (by omega) hA_lo hks_hi hband1 htrans hband2
  have hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact hband1 j h1 (by omega)
  have hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact hband2 j (by omega) h2
  have hpeel := peel_bad_shells (by omega) (by omega : 75 * T0 / 100 ≤ T) hT_hi
    hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    (fun k hk => (hprof k hk).2.1) (fun k hk => (hprof k hk).2.2) hR_band1 hR_band2
  rcases hpeel with ⟨_, _, _, hpeel_valid, hpeel_bad, hpeel_shift, hpeel_fin_bad, hpeel_fin_good⟩
  obtain ⟨c, hc_mem, hc_lo, hc_hi⟩ :=
    checkCoverAux_mem certs 4800 T0 T hcov (by omega) (by omega)
  obtain ⟨C, hCtL, hCtR⟩ := cellRealBounds_of_cert c (hok c hc_mem)
  have hC_lo : C.tL_num * T0 ≤ 6400 * T := by rw [hCtL]; exact hc_lo
  have hC_hi : 6400 * T ≤ C.tR_num * T0 := by rw [hCtR]; exact hc_hi
  obtain ⟨W_bin, hW_bin, hmarg_bin, hfin_bin⟩ :=
    solve_bin_of_real_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hC_lo hC_hi
      hR_band1 hR_band2 hpeel_shift
  set Ω_p := Ω_peel T0 T A B k_split
  set W_p := W_peel T0 T A B k_split R
  set Ω_b := binTuples T0 T A B k_split
  refine ⟨Ω_p ∪ Ω_b, combinedWeight Ω_p Ω_b W_p W_bin, ?_⟩
  exact combine_peel_and_bin (fin_cut := finCut T0) (C_peel := 600) (C_bin := 19400)
    (by omega : 0 < T0)
    (by unfold finCut; exact le_rfl)
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      rcases hpeel_valid t ht with ⟨hlen, hmid, ⟨hA2, hB2⟩, h25, hsum, _, _⟩
      exact ⟨by rcases hlen with h | h <;> omega, by rcases hlen with h | h <;> omega,
        hmid, hA2, hB2, h25, hsum⟩)
    (fun t ht => by
      rcases hpeel_valid t ht with ⟨_, _, _, _, _, hnn, hub⟩
      exact ⟨hnn, hub⟩)
    (fun k hk => by
      have h0 := hpeel_bad k hk
      unfold marginal
      linarith)
    (fun j hj hex => hpeel_fin_bad j hj hex)
    (fun t ht hgood => by
      have := hpeel_fin_good t ht hgood
      unfold finCut; omega)
    (ordStrictTuples_subset_strictTuples (by unfold finCut; exact le_rfl) (fun _ _ => le_rfl))
    (fun t ht => (mem_ordStrictTuples.mp ht).2.1)
    hW_bin
    (fun k hk => by
      have hm := hmarg_bin k hk
      unfold marginal at hm ⊢
      exact hm)
    (fun j hj hfc => hfin_bin j hj hfc)

end Erdos390Stage4ShellsCertCheck
