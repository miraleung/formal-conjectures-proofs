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

public import Green31.Defs
public import Green31.Ws46Smooth

/-!
# Pure-Kernel Certificate Checker for One-Sided Linear-Ramp Sidon Smoothing

This module provides a pure-kernel `Bool` verifier for single-component (`R = 1`) asymmetric
linear-ramp smoothing certificates (`p_i = 2 (i + 1) / (m (m + 1))`, `w_R ≡ 1`) and proves its
soundness against `Green31.Ws46Smooth.maxSidonSubsetCard_upper_eventually`.

Covering inequalities for `0 ≤ q < L * m` are verified in `O(L * m)` natural-number steps using
the sliding-window identities
$$U(q + 1) + w_q = U(q) + w_{q + m}, \qquad S(q + 1) + U(q) = S(q) + m \cdot w_{q + m},$$
where $U(q) = \sum_{i=0}^{m-1} w_{q + i}$ and $S(q) = \sum_{i=0}^{m-1} (i + 1) w_{q + i}$.
-/

@[expose] public section

namespace Green31.Ws46CertLib

open Finset Green31.Ws46Smooth

/-- Value of the extended integer boundary profile at index `k` (padded by `D` past `w.length`). -/
def wAt (w : List ℕ) (D k : ℕ) : ℕ :=
  w.getD k D

/-- Sliding window sum `U(q) = ∑_{i=0}^{m-1} wAt w D (q + i)`. -/
def winSum (w : List ℕ) (D m q : ℕ) : ℕ :=
  ∑ i : Fin m, wAt w D (q + i.val)

/-- Weighted ramp covering sum `S(q) = ∑_{i=0}^{m-1} (i + 1) * wAt w D (q + i)`. -/
def rampSum (w : List ℕ) (D m q : ℕ) : ℕ :=
  ∑ i : Fin m, (i.val + 1) * wAt w D (q + i.val)

/-- Initial `(S(0), U(0))` computed in a single linear pass over the first `m` entries of `xs`. -/
def initRamp (D : ℕ) : ℕ → ℕ → List ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | k + 1, idx, xs, (s, u) =>
    let x := xs.headD D
    initRamp D k (idx + 1) xs.tail (s + idx * x, u + x)

/-- Single inner block of `steps` sliding-window checks, returning `(ok, S', U', head', tail')`. -/
def checkBlock (D m target : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool × ℕ × ℕ × List ℕ × List ℕ
  | 0, s, u, hL, tL => (true, s, u, hL, tL)
  | steps + 1, s, u, hL, tL =>
    if target ≤ s then
      let xOut := hL.headD D
      let xIn := tL.headD D
      checkBlock D m target steps (s + m * xIn - u) (u + xIn - xOut) hL.tail tL.tail
    else
      (false, s, u, hL, tL)

/-- Outer loop running `blocks` consecutive blocks of length `m` (bounds recursion depth to
`max blocks m`). -/
def checkBlocks (D m target : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | blocks + 1, s, u, hL, tL =>
    let res := checkBlock D m target m s u hL tL
    if res.1 then
      checkBlocks D m target blocks res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
    else
      false

/-- Sum of squares of entries in a `List ℕ` computed by tail recursion. -/
def listSqSumAux : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => listSqSumAux xs (acc + x * x)

/-- Sum of squares of entries in `w`. -/
def listSqSum (w : List ℕ) : ℕ :=
  listSqSumAux w 0

/-- Complete pure-kernel verifier for an `R = 1` linear-ramp certificate `(m, L, D, w, cNum, cDen)`.
-/
def checkRampCert (m L D : ℕ) (w : List ℕ) (cNum cDen : ℕ) : Bool :=
  let tri := m * (m + 1) / 2
  let sq := listSqSum w
  let lhsB := m * D * D + sq
  let rhsB := L * m * D * D
  let bNum := lhsB - rhsB
  let init := initRamp D m 1 w (0, 0)
  decide (1 ≤ m) &&
  decide (1 ≤ L) &&
  decide (1 ≤ D) &&
  decide (1 ≤ cNum) &&
  decide (1 ≤ cDen) &&
  decide (w.length = L * m) &&
  decide (rhsB < lhsB) &&
  decide (2 * (2 * m + 1) * bNum * cDen ^ 2 ≤ 3 * (m + 1) * m * D ^ 2 * cNum ^ 2) &&
  checkBlocks D m (tri * D) L init.1 init.2 w (w.drop m)

/-! ### Elementary `List` and summation identities -/

private lemma headD_drop_eq_getD (w : List ℕ) (D k : ℕ) :
    (w.drop k).headD D = w.getD k D := by
  induction w generalizing k with
  | nil => simp [List.getD]
  | cons a t ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k' => simp [List.drop, List.getD]

private lemma tail_drop_eq_drop_succ (w : List ℕ) (k : ℕ) :
    (w.drop k).tail = w.drop (k + 1) := by
  induction w generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' => simp [List.drop, ih k']

private lemma two_mul_sum_succ (m : ℕ) :
    2 * ∑ i : Fin m, (i.val + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private lemma sum_succ_eq_tri (m : ℕ) :
    ∑ i : Fin m, (i.val + 1) = m * (m + 1) / 2 := by
  have h := two_mul_sum_succ m
  omega

private lemma six_mul_sum_succ_sq (m : ℕ) :
    6 * ∑ i : Fin m, (i.val + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private lemma listSqSumAux_eq (w : List ℕ) (acc : ℕ) :
    listSqSumAux w acc = acc + (w.map (fun x ↦ x * x)).sum := by
  induction w generalizing acc with
  | nil => simp [listSqSumAux]
  | cons a t ih =>
    simp only [listSqSumAux, List.map_cons, List.sum_cons]
    rw [ih (acc + a * a)]
    omega

private lemma listSqSum_eq_fin_sum (w : List ℕ) (D : ℕ) :
    listSqSum w = ∑ j : Fin w.length, (wAt w D j.val) ^ 2 := by
  unfold listSqSum
  rw [listSqSumAux_eq, zero_add]
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ]
    rw [ih]
    have h0 : wAt (a :: t) D 0 = a := by simp [wAt, List.getD]
    have hs : ∀ j : Fin t.length, wAt (a :: t) D (j.val + 1) = wAt t D j.val := by
      intro j
      simp [wAt, List.getD]
    simp only [h0, hs, sq]

/-! ### Correctness of the `O(L * m)` sliding-window recurrence -/

private lemma initRamp_spec (w : List ℕ) (D : ℕ) :
    ∀ (k idx q s u : ℕ),
      initRamp D k idx (w.drop q) (s, u) =
        (s + ∑ i : Fin k, (idx + i.val) * wAt w D (q + i.val),
         u + ∑ i : Fin k, wAt w D (q + i.val)) := by
  intro k
  induction k with
  | zero =>
    intro idx q s u
    simp [initRamp]
  | succ k ih =>
    intro idx q s u
    simp only [initRamp]
    rw [headD_drop_eq_getD, tail_drop_eq_drop_succ, ih (idx + 1) (q + 1)]
    ext
    · simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, add_zero, wAt]
      have hshift :
          ∑ x : Fin k, (idx + 1 + x.val) * w.getD (q + 1 + x.val) D =
          ∑ x : Fin k, (idx + (x.val + 1)) * w.getD (q + (x.val + 1)) D := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : idx + 1 + x.val = idx + (x.val + 1) := by omega
        have h2 : q + 1 + x.val = q + (x.val + 1) := by omega
        rw [h1, h2]
      rw [hshift]
      omega
    · simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, add_zero, wAt]
      have hshift :
          ∑ x : Fin k, w.getD (q + 1 + x.val) D =
          ∑ x : Fin k, w.getD (q + (x.val + 1)) D := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1; omega
      rw [hshift]
      omega

private lemma initRamp_zero (w : List ℕ) (D m : ℕ) :
    initRamp D m 1 w (0, 0) = (rampSum w D m 0, winSum w D m 0) := by
  have h := initRamp_spec w D m 1 0 0 0
  simp only [List.drop_zero, zero_add] at h
  rw [h, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · unfold rampSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 1 + i.val = i.val + 1 := by omega
    simp [hi]
  · unfold winSum
    simp

private lemma winSum_step (w : List ℕ) (D m q : ℕ) (hm : 1 ≤ m) :
    winSum w D m (q + 1) + wAt w D q = winSum w D m q + wAt w D (q + m) := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold winSum
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, add_zero]
    have hcongr :
        ∑ i : Fin m', wAt w D (q + 1 + i.val) = ∑ i : Fin m', wAt w D (q + (i.val + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; omega
    have hlast : q + 1 + m' = q + (m' + 1) := by omega
    rw [hcongr, hlast]
    omega

private lemma rampSum_step (w : List ℕ) (D m q : ℕ) (hm : 1 ≤ m) :
    rampSum w D m (q + 1) + winSum w D m q = rampSum w D m q + m * wAt w D (q + m) := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold rampSum winSum
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, add_zero]
    have hlast : q + 1 + m' = q + (m' + 1) := by omega
    rw [hlast]
    have hmid :
        (∑ i : Fin m', (i.val + 1) * wAt w D (q + 1 + i.val)) +
        (∑ i : Fin m', wAt w D (q + (i.val + 1))) =
        ∑ i : Fin m', (i.val + 1 + 1) * wAt w D (q + (i.val + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : q + 1 + i.val = q + (i.val + 1) := by omega
      rw [hi]
      ring
    omega

private lemma checkBlock_sound (w : List ℕ) (D m target : ℕ) (hm : 1 ≤ m) :
    ∀ (steps q : ℕ),
      (checkBlock D m target steps (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m))).1 = true →
      (∀ t, t < steps → target ≤ rampSum w D m (q + t)) ∧
      (checkBlock D m target steps (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m))).2.1 = rampSum w D m (q + steps) ∧
      (checkBlock D m target steps (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m))).2.2.1 = winSum w D m (q + steps) ∧
      (checkBlock D m target steps (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m))).2.2.2.1 = w.drop (q + steps) ∧
      (checkBlock D m target steps (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m))).2.2.2.2 = w.drop (q + steps + m) := by
  intro steps
  induction steps with
  | zero =>
    intro q _
    refine ⟨fun t ht ↦ by omega, by simp [checkBlock], by simp [checkBlock],
      by simp [checkBlock], by simp [checkBlock]⟩
  | succ steps ih =>
    intro q hok
    simp only [checkBlock] at hok ⊢
    by_cases hcur : target ≤ rampSum w D m q
    · rw [ite_eq_left hcur] at hok ⊢
      have hOut : (w.drop q).headD D = wAt w D q := headD_drop_eq_getD w D q
      have hIn : (w.drop (q + m)).headD D = wAt w D (q + m) := headD_drop_eq_getD w D (q + m)
      have hU : winSum w D m q + wAt w D (q + m) - wAt w D q = winSum w D m (q + 1) := by
        have := winSum_step w D m q hm
        omega
      have hS : rampSum w D m q + m * wAt w D (q + m) - winSum w D m q = rampSum w D m (q + 1) := by
        have := rampSum_step w D m q hm
        omega
      have ht1 : (w.drop q).tail = w.drop (q + 1) := tail_drop_eq_drop_succ w q
      have ht2 : (w.drop (q + m)).tail = w.drop (q + 1 + m) := by
        rw [tail_drop_eq_drop_succ]
        congr 1; omega
      rw [hOut, hIn, hU, hS, ht1, ht2] at hok ⊢
      obtain ⟨hrest, hS', hU', hhL', htL'⟩ := ih (q + 1) hok
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa using hcur
        | succ t' =>
          have hidx : q + (t' + 1) = q + 1 + t' := by omega
          rw [hidx]
          exact hrest t' (by omega)
      · have : q + 1 + steps = q + (steps + 1) := by omega
        rwa [← this]
      · have : q + 1 + steps = q + (steps + 1) := by omega
        rwa [← this]
      · have : q + 1 + steps = q + (steps + 1) := by omega
        rwa [← this]
      · have : q + 1 + steps + m = q + (steps + 1) + m := by omega
        rwa [← this]
    · rw [ite_eq_right hcur] at hok
      simp at hok

private lemma checkBlocks_sound (w : List ℕ) (D m target : ℕ) (hm : 1 ≤ m) :
    ∀ (blocks q : ℕ),
      checkBlocks D m target blocks (rampSum w D m q) (winSum w D m q)
        (w.drop q) (w.drop (q + m)) = true →
      ∀ t, t < blocks * m → target ≤ rampSum w D m (q + t) := by
  intro blocks
  induction blocks with
  | zero =>
    intro q _ t ht
    omega
  | succ blocks ih =>
    intro q hok t ht
    simp only [checkBlocks] at hok
    set res := checkBlock D m target m (rampSum w D m q) (winSum w D m q)
      (w.drop q) (w.drop (q + m))
    by_cases h1 : res.1 = true
    · rw [ite_eq_left h1] at hok
      obtain ⟨hblk, hS', hU', hhL', htL'⟩ := checkBlock_sound w D m target hm m q h1
      rw [hS', hU', hhL', htL'] at hok
      by_cases htm : t < m
      · exact hblk t htm
      · have htm' : t - m < blocks * m := by
          have hmul : (blocks + 1) * m = blocks * m + m := by ring
          omega
        have hrest := ih (q + m) hok (t - m) htm'
        have hidx : q + m + (t - m) = q + t := by omega
        rwa [hidx] at hrest
    · simp [h1] at hok

/-! ### Bridging checked integer certificates to `Ws46Smooth` -/

theorem eventually_absorb_const {f : ℕ → ℝ} {c₁ c₂ C : ℝ} (hc : c₁ < c₂)
    (hbound : ∀ᶠ N : ℕ in Filter.atTop,
      f N ≤ Real.sqrt (N : ℝ) + c₁ * (N : ℝ) ^ (4⁻¹ : ℝ) + C) :
    ∀ᶠ N : ℕ in Filter.atTop,
      f N ≤ Real.sqrt (N : ℝ) + c₂ * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  have hδ : 0 < c₂ - c₁ := sub_pos.mpr hc
  set M := max 0 C / (c₂ - c₁)
  have hM_nn : 0 ≤ M := div_nonneg (le_max_left 0 C) hδ.le
  set N₂ := max 1 (Nat.ceil (M ^ 4))
  filter_upwards [hbound, Filter.eventually_ge_atTop N₂] with N hN hN2
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set r := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hN_pos (4⁻¹ : ℝ)
  have hr4 : r ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast r 4]
    dsimp [r]
    rw [← Real.rpow_mul hN_pos.le]
    norm_num
  have hM4 : M ^ 4 ≤ (N : ℝ) := by
    calc
      M ^ 4 ≤ (Nat.ceil (M ^ 4) : ℝ) := Nat.le_ceil _
      _ ≤ (N₂ : ℝ) := Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (M ^ 4)))
      _ ≤ (N : ℝ) := Nat.cast_le.mpr hN2
  have hMr : M ≤ r := by
    by_contra hlt
    push Not at hlt
    have h2 : r ^ 2 < M ^ 2 := by nlinarith
    have h4 : r ^ 4 < M ^ 4 := by nlinarith
    linarith
  have hC : C ≤ (c₂ - c₁) * r := by
    calc
      C ≤ max 0 C := le_max_right 0 C
      _ = (c₂ - c₁) * M := by dsimp [M]; field_simp [hδ.ne']
      _ ≤ (c₂ - c₁) * r := mul_le_mul_of_nonneg_left hMr hδ.le
  linarith

/-- Soundness of `checkRampCert`: if `checkRampCert m L D w cNum cDen = true`, then
`F(N) ≤ √N + (cNum / cDen) N^{1/4} + C` eventually for some `C : ℝ`. -/
theorem checkRampCert_sound {m L D cNum cDen : ℕ} {w : List ℕ}
    (hok : checkRampCert m L D w cNum cDen = true) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
        Real.sqrt (N : ℝ) + ((cNum : ℝ) / (cDen : ℝ)) * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  unfold checkRampCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hm, hL⟩, hD⟩, hcNum⟩, hcDen⟩, hlen⟩, hbPos⟩, hab⟩, hcovBool⟩
  set tri := m * (m + 1) / 2
  have htri_mul : 2 * tri = m * (m + 1) := by
    have := two_mul_sum_succ m
    have := sum_succ_eq_tri m
    omega
  have htri_pos_nat : 1 ≤ tri := by
    have : 2 ≤ m * (m + 1) := by nlinarith
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have htri_pos : (0 : ℝ) < (tri : ℝ) := by exact_mod_cast htri_pos_nat
  have hcNum_pos : (0 : ℝ) < (cNum : ℝ) := by exact_mod_cast hcNum
  have hcDen_pos : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let p : Fin 1 → Fin m → ℝ := fun _ i ↦ ((i.val + 1 : ℕ) : ℝ) / (tri : ℝ)
  let wL : Fin 1 → Fin (L * m) → ℝ := fun _ j ↦ ((wAt w D j.val : ℕ) : ℝ) / (D : ℝ)
  let wR : Fin 1 → Fin (L * m) → ℝ := fun _ _ ↦ 1
  have hmass : ∀ r : Fin 1, kernelMass p r = 1 := by
    intro r
    unfold kernelMass
    dsimp [p]
    rw [← Finset.sum_div]
    have hsum : (∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ)) = (tri : ℝ) := by
      exact_mod_cast sum_succ_eq_tri m
    rw [hsum, div_self htri_pos.ne']
  have hlam : ∀ r : Fin 1, 0 ≤ lam r := fun _ ↦ zero_le_one
  have hnorm : ∑ r : Fin 1, lam r * (kernelMass p r) ^ 2 = 1 := by
    simp [lam, hmass]
  have hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q := by
    intro q _ _
    unfold discAutocorr
    refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs with hq
    · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) htri_pos.le)
        (div_nonneg (Nat.cast_nonneg _) htri_pos.le)
    · exact le_rfl
  have hwExtL : ∀ k : ℕ, wExt p wL 0 k = ((wAt w D k : ℕ) : ℝ) / (D : ℝ) := by
    intro k
    unfold wExt
    split_ifs with hk
    · rfl
    · have hklen : w.length ≤ k := by omega
      have hget : wAt w D k = D := by
        unfold wAt
        exact List.getD_eq_default w D hklen
      rw [hget, div_self hD_pos.ne', hmass 0]
  have hwExtR : ∀ k : ℕ, wExt p wR 0 k = 1 := by
    intro k
    unfold wExt
    split_ifs with hk
    · rfl
    · exact hmass 0
  have hcovL : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p wL q := by
    have hcov' :
        checkBlocks D m (tri * D) L (rampSum w D m 0) (winSum w D m 0)
          (w.drop 0) (w.drop (0 + m)) = true := by
      simpa [initRamp_zero] using hcovBool
    have hall := checkBlocks_sound w D m (tri * D) hm L 0 hcov'
    intro q hq
    have hq_nat : tri * D ≤ rampSum w D m q := by
      simpa using hall q hq
    unfold leftCover
    simp only [Fin.sum_univ_one, lam, one_mul]
    have hrewrite :
        ∑ i : Fin m, p 0 i * wExt p wL 0 (q + i.val) =
        ((rampSum w D m q : ℕ) : ℝ) / ((tri * D : ℕ) : ℝ) := by
      unfold rampSum
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hwExtL (q + i.val)]
      dsimp [p]
      push_cast
      ring
    rw [hrewrite]
    have hden_pos : (0 : ℝ) < ((tri * D : ℕ) : ℝ) := by positivity
    rw [one_le_div hden_pos]
    exact_mod_cast hq_nat
  have hcovR : ∀ q : ℕ, q < L * m → 1 ≤ rightCover lam p wR q := by
    intro q _
    unfold rightCover
    simp only [Fin.sum_univ_one, lam, one_mul, hwExtR, mul_one]
    have hrev :
        ∑ i : Fin m, p 0 ⟨m - 1 - i.val, by omega⟩ = ∑ i : Fin m, p 0 i := by
      let e : Fin m ≃ Fin m :=
        { toFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
          invFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
          left_inv := fun i ↦ by ext; dsimp; omega
          right_inv := fun i ↦ by ext; dsimp; omega }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hrev]
    have hm0 := hmass 0
    unfold kernelMass at hm0
    linarith
  have ha_eq : kernelEnergy lam p = (2 * (2 * (m : ℝ) + 1)) / (3 * ((m : ℝ) + 1)) := by
    unfold kernelEnergy
    simp only [Fin.sum_univ_one, lam, one_mul]
    dsimp [p]
    have hsq : ∑ i : Fin m, (((i.val + 1 : ℕ) : ℝ) / (tri : ℝ)) ^ 2 =
        ((∑ i : Fin m, (i.val + 1) ^ 2 : ℕ) : ℝ) / (tri : ℝ) ^ 2 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsq]
    have h6 : (6 : ℝ) * ((∑ i : Fin m, (i.val + 1) ^ 2 : ℕ) : ℝ) =
        (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
      exact_mod_cast six_mul_sum_succ_sq m
    have h2tri : (2 : ℝ) * (tri : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast htri_mul
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h4tri : (4 : ℝ) * (tri : ℝ) ^ 2 = (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      nlinarith [h2tri]
    field_simp [htri_pos.ne', hm1_ne]
    nlinarith [h6, h4tri]
  have hb_eq : boundaryCost lam p wL wR =
      (((m * D * D + listSqSum w - L * m * D * D : ℕ) : ℝ)) / ((m : ℝ) * (D : ℝ) ^ 2) := by
    unfold boundaryCost
    simp only [Fin.sum_univ_one, lam, one_mul, hmass, one_pow]
    have hR0 : ∑ j : Fin (L * m), ((wR 0 j) ^ 2 - 1) = 0 := by
      simp [wR]
    rw [hR0, add_zero]
    have hLsum : ∑ j : Fin (L * m), ((wL 0 j) ^ 2 - 1) =
        ((listSqSum w : ℕ) : ℝ) / (D : ℝ) ^ 2 - (L : ℝ) * (m : ℝ) := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin (L * m), (wL 0 j) ^ 2 = ((listSqSum w : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
        rw [listSqSum_eq_fin_sum w D]
        have hfin : ∑ j : Fin w.length, (wAt w D j.val) ^ 2 =
            ∑ j : Fin (L * m), (wAt w D j.val) ^ 2 := by
          refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
          simp
        rw [hfin]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [wL]
        ring
      have h2 : ∑ _j : Fin (L * m), (1 : ℝ) = (L : ℝ) * (m : ℝ) := by
        simp [Finset.sum_const, Fintype.card_fin]
      rw [h1, h2]
    rw [hLsum]
    have hsub_cast :
        (((m * D * D + listSqSum w - L * m * D * D : ℕ) : ℝ)) =
        (m : ℝ) * (D : ℝ) ^ 2 + ((listSqSum w : ℕ) : ℝ) - (L : ℝ) * (m : ℝ) * (D : ℝ) ^ 2 := by
      have hle : L * m * D * D ≤ m * D * D + listSqSum w := hbPos.le
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hsub_cast]
    field_simp [hm_pos.ne', hD_pos.ne']
    ring
  have hb_pos : 0 < boundaryCost lam p wL wR := by
    rw [hb_eq]
    refine div_pos ?_ (by positivity)
    have hsub_pos : 0 < m * D * D + listSqSum w - L * m * D * D := by omega
    exact_mod_cast hsub_pos
  have hc_pos : 0 < (cNum : ℝ) / (cDen : ℝ) := div_pos hcNum_pos hcDen_pos
  have hcab : kernelEnergy lam p * boundaryCost lam p wL wR ≤ ((cNum : ℝ) / (cDen : ℝ)) ^ 2 := by
    rw [ha_eq, hb_eq, div_pow]
    have hden1 : (0 : ℝ) < (3 * ((m : ℝ) + 1)) * ((m : ℝ) * (D : ℝ) ^ 2) := by positivity
    have hden2 : (0 : ℝ) < (cDen : ℝ) ^ 2 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ hden1 hden2]
    have hab_real :
        (2 * (2 * (m : ℝ) + 1)) *
          (((m * D * D + listSqSum w - L * m * D * D : ℕ) : ℝ)) * (cDen : ℝ) ^ 2 ≤
        (3 * ((m : ℝ) + 1)) * ((m : ℝ) * (D : ℝ) ^ 2) * (cNum : ℝ) ^ 2 := by
      have hab' :
          ((2 * (2 * m + 1) * (m * D * D + listSqSum w - L * m * D * D) * cDen ^ 2 : ℕ) : ℝ) ≤
          ((3 * (m + 1) * m * D ^ 2 * cNum ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hab
      push_cast at hab'
      linarith
    linarith
  exact maxSidonSubsetCard_upper_eventually hm hL lam p wL wR hlam hnorm hauto hcovL hcovR
    hb_pos hc_pos hcab

end Green31.Ws46CertLib
