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

public import Green55.Sec7Coset

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Shorthand notation for `𝔽 p n` over `p, n` as variables. -/
local macro "𝔽ₚⁿ" : term => `(𝔽 $(Lean.mkIdent `p) $(Lean.mkIdent `n))

section FinalAssembly

open scoped Matrix

open SeparatingFields (mingapM matUnit separating_covariant_field)

def TestTerm.conj {p n : ℕ} [Fact p.Prime] (T : TestTerm p n) : TestTerm p n where
  a := fun x => star (T.a x)
  b := fun y => star (T.b y)
  c := fun d => star (T.c d)
  B := -T.B
  ha := fun x => by rw [norm_star]; exact T.ha x
  hb := fun y => by rw [norm_star]; exact T.hb y
  hc := fun d => by rw [norm_star]; exact T.hc d

lemma TestTerm.eval_conj {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    T.conj.eval z = star (T.eval z) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [TestTerm.eval, TestTerm.conj, LinearMap.neg_apply, star_mul', star_stdAddChar]

def TestExpansion.conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    TestExpansion p n :=
  E.map fun t => (star t.1, t.2.conj)

lemma TestExpansion.eval_conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    E.conj.eval z = star (E.eval z) := by
  induction E with
  | nil => simp [TestExpansion.conj, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.conj, TestExpansion.eval, List.map_cons, List.sum_cons,
      star_add, star_mul', TestTerm.eval_conj] at ih ⊢
    rw [ih]

lemma TestExpansion.cost_conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    E.conj.cost = E.cost := by
  induction E with
  | nil => simp [TestExpansion.conj, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.conj, TestExpansion.cost, List.map_cons, List.sum_cons,
      norm_star] at ih ⊢
    rw [ih]

lemma TestExpansion.eval_flatMap {p n : ℕ} [Fact p.Prime] {α : Type*}
    (L : List α) (g : α → TestExpansion p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    TestExpansion.eval (L.flatMap g) z = (L.map fun a => (g a).eval z).sum := by
  induction L with
  | nil => simp [TestExpansion.eval]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, TestExpansion.eval,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]

lemma TestExpansion.cost_flatMap {p n : ℕ} [Fact p.Prime] {α : Type*}
    (L : List α) (g : α → TestExpansion p n) :
    TestExpansion.cost (L.flatMap g) = (L.map fun a => (g a).cost).sum := by
  induction L with
  | nil => simp [TestExpansion.cost]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, TestExpansion.cost,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]

lemma roundDisk_factors (M : ℕ) :
    ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z, roundDisk M z = f (roundDiskIdx M z) := by
  refine ⟨fun idx =>
    let p := finProdFinEquiv.symm idx
    let w : ℂ := ⟨(((p.1.val : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ),
      (((p.2.val : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ)⟩
    if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ), ?_⟩
  intro z
  have hclamp : ∀ x : ℝ,
      (((max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ)) =
        max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) := by
    intro x
    have hnn : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ) := by
      have := le_max_left (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋); omega
    rw [Int.toNat_of_nonneg hnn]; omega
  dsimp only [roundDisk, roundDiskIdx]
  simp only [Equiv.symm_apply_apply, hclamp]

lemma DiagonalData.ℓ_eq_zero_of_inactive {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) (k : Fin r) (hk : D.m_rank (z.1 - z.2) ≤ k.val) :
    D.ℓ z k = 0 := by
  have hU := congr_fun (congr_fun (D.U_mul_P_act z) 0) k
  simp only [Matrix.mul_apply, DiagonalData.P_act, Matrix.diagonal_apply] at hU
  have hsum : ∑ x : Fin r, D.U z 0 x *
      (if x = k then if x.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxk : x = k
    · subst hxk; simp [Nat.not_lt.mpr hk]
    · simp [hxk]
  rw [hsum] at hU
  rw [D.hℓ_def z k, ← hU, mul_zero]

lemma DiagonalData.Φ_comm_P_act {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    (D.Φ z : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2) =
      D.P_act (z.1 - z.2) * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) := by
  rw [D.hΦ_def z]
  simpa only [sub_zero] using D.σ_comm_P_act z.2 (z.1 - z.2, 0)

lemma DiagonalData.Φ_conj_matUnit_of_inactive {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) (l : Fin r) (hl : D.m_rank (z.1 - z.2) ≤ l.val) :
    (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) =
      matUnit l l := by
  have hΦ_col : ∀ i : Fin r, (D.Φ z : Matrix (Fin r) (Fin r) ℂ) i l = if i = l then 1 else 0 := by
    intro i
    rw [D.hΦ_def z, D.hσ_def z.2 (z.1 - z.2, 0)]
    have hU0 : ∀ a : G, D.U (z.1 - z.2, 0) a l = 0 := by
      intro a
      have hU := congr_fun (congr_fun (D.U_mul_P_act (z.1 - z.2, 0)) a) l
      simp only [Matrix.mul_apply, DiagonalData.P_act, Matrix.diagonal_apply, sub_zero] at hU
      have hsum : ∑ x : Fin r, D.U (z.1 - z.2, 0) a x *
          (if x = l then if x.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxl : x = l
        · subst hxl; simp [Nat.not_lt.mpr hl]
        · simp [hxl]
      rw [hsum] at hU; exact hU.symm
    have hfirst : ((D.U ((z.1 - z.2, 0) + (z.2, z.2)))ᴴ * shiftMat z.2 * D.U (z.1 - z.2, 0)) i l =
        0 := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [hU0 a, mul_zero]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      sub_zero, hfirst, zero_add]
    by_cases hil : i = l
    · subst hil; simp [Nat.not_lt.mpr hl]
    · simp [hil]
  have hΦ_mul : (D.Φ z : Matrix (Fin r) (Fin r) ℂ) * matUnit l l = matUnit l l := by
    ext i j
    simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
    by_cases hjl : j = l
    · rcases hjl with rfl
      rw [Finset.sum_eq_single j]
      · simp [hΦ_col i]
      · intro k _ hkj; simp [hkj]
      · simp
    · simp [hjl]
  have hΦh_mul : (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l = matUnit l l := by
    have h1 := congr_arg (fun M => (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * M) hΦ_mul
    rw [← Matrix.mul_assoc,
      show (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) = 1 from
        Unitary.coe_star_mul_self (D.Φ z),
      Matrix.one_mul] at h1
    exact h1.symm
  have hmat_mul : matUnit l l * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) = matUnit l l := by
    have h1 := congr_arg Matrix.conjTranspose hΦh_mul
    have hmh : (matUnit l l)ᴴ = matUnit l l := by
      ext i j; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
      by_cases h : j = l ∧ i = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (i = l ∧ j = l) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
        simp [h, h2]
    rw [Matrix.conjTranspose_mul, hmh, Matrix.conjTranspose_conjTranspose] at h1
    exact h1
  rw [hΦh_mul, hmat_mul]

/-- Modular helper: apply Proposition 6.3 (`scalar_coset_approximation`) to each scalar coordinate
`j : Fin r` obtained from `eigenbasis_scalarization`. -/
lemma green_55_scalar_approx {p n r L K_star : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hKstar : 1 ≤ K_star)
    {δ ζ s α₀ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (hα0_pos : 0 < α₀) (hα0_le1 : α₀ ≤ 1)
    (hα0_eq : α₀ = ((δ / 8) ^ 3 * (s / 2) ^ 2) ^ 4)
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (D : DiagonalData f δ r L ζ)
    (E : (Fin n → ZMod p) × (Fin n → ZMod p) → Prop) [DecidablePred E]
    (U : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (ϕ : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (W : (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (c' : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (ρ' : Fin r → (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hE_inv : ∀ h z, E (z + (h, h)) ↔ E z)
    (hϕ_norm : ∀ j z, ‖ϕ j z‖ = 1)
    (hU_diag : ∀ h z, E z →
      (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.diagonal (fun j => star (ϕ j z) * ϕ j (z + (h, h))))
    (hc'_norm : ∀ j z, ‖c' j z‖ ≤ 1)
    (hc'_step : ∀ j, IsStep K_star (c' j))
    (hc'_err : ∀ j, ravg (fun z =>
      ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
        c' j z‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2)
    (hρ'_norm : ∀ j h z, ‖ρ' j h z‖ ≤ 1)
    (hρ'_step : ∀ j h, IsStep K_star (ρ' j h))
    (hρ'_err : ∀ j, ravg (fun p : (Fin n → ZMod p) × ((Fin n → ZMod p) × (Fin n → ZMod p)) =>
      ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2) :
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := K_star ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (K_star : ℝ)
    ∃ Exp : Fin r → TestExpansion p n,
      (∀ j, (Exp j).cost ≤ J_star) ∧
      (∀ j, ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
            (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
          ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
          (Exp j).eval z‖ ^ 2) ≤ s ^ 2) := by
  classical
  intro t e Q S J J_star
  let G := Fin n → ZMod p
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith)
  have he_pos : 0 < e := scalarStepE_pos hα0_pos hs_pos
  have he_le_s4 : e ≤ s / 4 := by
    dsimp only [e, scalarStepE]
    have h1 : α₀ ^ 6 ≤ 1 := pow_le_one₀ hα0_pos.le hα0_le1
    have h2 : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_lt1]
    have h3 : α₀ ^ 6 * s ^ 2 ≤ s := by nlinarith only [h1, h2, sq_nonneg s, hs_pos]
    linarith only [h3, hs_pos]
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  let uCol : G × G → Fin r → Fin r → ℂ :=
    fun z j k => (U z : Matrix (Fin r) (Fin r) ℂ) k j
  let cJ : Fin r → G × G → ℂ :=
    fun j z => if E z then ∑ k : Fin r, cRow z k * uCol z j k else 0
  let mJ : Fin r → G → ℂ :=
    fun j d => ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d) j
  let ωJ : Fin r → G → ℝ := fun j d =>
    if E (d, 0) then Real.sqrt (∑ k : Fin r, ‖(D.P_act d *ᵥ uCol (d, 0) j) k‖ ^ 2) else 0
  have hcol_equiv : ∀ (j : Fin r) (h : G) (z : G × G), E z →
      (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (ϕ j z • uCol z j) =
        ϕ j (z + (h, h)) • uCol (z + (h, h)) j := by
    intro j h z hEz
    have hdiag := hU_diag h z hEz
    have hmul : (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (U z : Matrix (Fin r) (Fin r) ℂ) =
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *
          Matrix.diagonal (fun i => star (ϕ i z) * ϕ i (z + (h, h))) := by
      have h1 := congr_arg (fun M => (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) * M) hdiag
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *
            (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 from
          Unitary.coe_mul_star_self (U (z + (h, h))),
        Matrix.one_mul] at h1
      exact h1
    ext k
    have hent := congr_fun (congr_fun hmul k) j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at hent
    have hrhs : ∑ x : Fin r, (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k x *
        (if x = j then star (ϕ x z) * ϕ x (z + (h, h)) else 0) =
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j * (star (ϕ j z) * ϕ j (z + (h, h))) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj; simp [hxj]
      · simp
    rw [hrhs] at hent
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, uCol]
    have hlhs : ∑ x : Fin r, (D.σ h z : Matrix (Fin r) (Fin r) ℂ) k x *
        (ϕ j z * (U z : Matrix (Fin r) (Fin r) ℂ) x j) =
        ϕ j z * ∑ x : Fin r, (D.σ h z : Matrix (Fin r) (Fin r) ℂ) k x *
          (U z : Matrix (Fin r) (Fin r) ℂ) x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlhs, hent]
    have hϕ1 : ϕ j z * star (ϕ j z) = 1 := by
      rw [mul_star_self_eq_norm_sq, hϕ_norm j z]; simp
    calc ϕ j z * ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j *
            (star (ϕ j z) * ϕ j (z + (h, h))))
        = (ϕ j z * star (ϕ j z)) *
            (ϕ j (z + (h, h)) * (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j) := by ring
      _ = ϕ j (z + (h, h)) * (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j := by
          rw [hϕ1, one_mul]
  have hPact_norm_const : ∀ (j : Fin r) (z : G × G), E z →
      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 = (ωJ j (z.1 - z.2)) ^ 2 := by
    intro j z hEz
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    have hEd0 : E (z.1 - z.2, 0) := (hE_inv z.2 (z.1 - z.2, 0)).mp (by rwa [hbase])
    have heq := hcol_equiv j z.2 (z.1 - z.2, 0) hEd0
    rw [hbase] at heq
    have hPeq : (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *ᵥ
        (ϕ j (z.1 - z.2, 0) • (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j)) =
        ϕ j z • (D.P_act (z.1 - z.2) *ᵥ uCol z j) := by
      have hcomm := D.σ_comm_P_act z.2 (z.1 - z.2, 0)
      simp only [sub_zero] at hcomm
      calc (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *ᵥ
            (ϕ j (z.1 - z.2, 0) • (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j))
          = ((D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2)) *ᵥ
              (ϕ j (z.1 - z.2, 0) • uCol (z.1 - z.2, 0) j) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (D.P_act (z.1 - z.2) * (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) *ᵥ
              (ϕ j (z.1 - z.2, 0) • uCol (z.1 - z.2, 0) j) := by rw [hcomm]
        _ = D.P_act (z.1 - z.2) *ᵥ (ϕ j z • uCol z j) := by
            rw [← Matrix.mulVec_mulVec, heq]
        _ = ϕ j z • (D.P_act (z.1 - z.2) *ᵥ uCol z j) := by rw [Matrix.mulVec_smul]
    have hnorm_unitary : ∀ (M : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ),
        ∑ k : Fin r, ‖((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := by
      intro M v
      have h1 : (∑ k : Fin r, ‖((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) k‖ ^ 2 : ℝ) =
          (star ((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) ⬝ᵥ
            ((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v)).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have h2 : (∑ k : Fin r, ‖v k‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1, h2]; congr 1
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        show (M : Matrix (Fin r) (Fin r) ℂ)ᴴ * (M : Matrix (Fin r) (Fin r) ℂ) = 1 from
          Unitary.coe_star_mul_self M, Matrix.one_mulVec]
    have hnorm_smul : ∀ (a : ℂ) (v : Fin r → ℂ), ‖a‖ = 1 →
        ∑ k : Fin r, ‖(a • v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := fun a v ha =>
      Finset.sum_congr rfl fun k _ => by simp [ha]
    have hLHS := hnorm_smul (ϕ j z) (D.P_act (z.1 - z.2) *ᵥ uCol z j) (hϕ_norm j z)
    have hRHS := (hnorm_unitary (D.σ z.2 (z.1 - z.2, 0)) _).trans
      (hnorm_smul (ϕ j (z.1 - z.2, 0)) (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j)
        (hϕ_norm j (z.1 - z.2, 0)))
    rw [← hLHS, ← hPeq, hRHS]
    dsimp only [ωJ]
    rw [ite_eq_left hEd0, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have huCol_norm : ∀ (z : G × G) (j : Fin r), ∑ k : Fin r, ‖uCol z j k‖ ^ 2 = 1 := by
    intro z j
    have h1 := congr_fun (congr_fun (Unitary.coe_star_mul_self (U z)) j) j
    simp only [Matrix.mul_apply] at h1
    have h1' : ∑ k : Fin r, star ((U z : Matrix (Fin r) (Fin r) ℂ) k j) *
        (U z : Matrix (Fin r) (Fin r) ℂ) k j = 1 := by simpa using h1
    have h2 : ((∑ k : Fin r, ‖uCol z j k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1', Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_star_self_eq_norm_sq, mul_comm]
    exact Complex.ofReal_inj.mp (by simpa using h2)
  have hPact_le1 : ∀ (z : G × G) (j : Fin r),
      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 ≤ 1 := by
    intro z j
    rw [← huCol_norm z j]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hωJ_0 : ∀ j d, 0 ≤ ωJ j d := fun j d => by dsimp only [ωJ]; split_ifs <;> positivity
  have hωJ_1 : ∀ j d, ωJ j d ≤ 1 := fun j d => by
    dsimp only [ωJ]; split_ifs
    · rw [Real.sqrt_le_one]; simpa only [sub_zero] using hPact_le1 (d, 0) j
    · norm_num
  have hmJ_1 : ∀ j d, ‖mJ j d‖ ≤ 1 := by
    intro j d
    have hsq : ‖mJ j d‖ ^ 2 ≤ ∑ i : Fin r, ‖mJ i d‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖mJ i d‖) (Finset.mem_univ j)
    have hsum : ∑ i : Fin r, ‖mJ i d‖ ^ 2 = ∑ i : Fin r, ‖D.u0 d i‖ ^ 2 := by
      have h1 : (∑ i : Fin r, ‖mJ i d‖ ^ 2 : ℝ) =
          (star ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d) ⬝ᵥ
            ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d)).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have h2 : (∑ i : Fin r, ‖D.u0 d i‖ ^ 2 : ℝ) = (star (D.u0 d) ⬝ᵥ D.u0 d).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1, h2]; congr 1
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        show (W d : Matrix (Fin r) (Fin r) ℂ)ᴴ * (W d : Matrix (Fin r) (Fin r) ℂ) = 1 from
          Unitary.coe_star_mul_self (W d), Matrix.one_mulVec]
    have hu0_le : ∑ i : Fin r, ‖D.u0 d i‖ ^ 2 ≤ 1 := by
      rw [D.hu0_def d]; exact D.u_norm_sq_le_one hf (d, 0)
    nlinarith only [hsq, hsum, hu0_le, norm_nonneg (mJ j d)]
  have hcJ_le_ωJ : ∀ j a b, ‖cJ j (a, b)‖ ≤ ωJ j (a - b) := by
    intro j a b
    dsimp only [cJ]
    by_cases hEab : E (a, b)
    · rw [ite_eq_left hEab]
      have hact_sum : ∑ k : Fin r, cRow (a, b) k * uCol (a, b) j k =
          ∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
        by_cases hk : k.val < D.m_rank (a - b)
        · simp [hk]
        · simp only [ite_eq_right hk, zero_mul, mul_zero]
          dsimp only [cRow]
          rw [D.ℓ_eq_zero_of_inactive (a, b) k (Nat.not_lt.mp hk), mul_zero, zero_mul]
      rw [hact_sum]
      have hcs : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2 ≤
          (∑ k : Fin r, ‖cRow (a, b) k‖ ^ 2) *
            (∑ k : Fin r, ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2) := by
        have h1 : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ≤
            ∑ k : Fin r, ‖cRow (a, b) k‖ * ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun k : Fin r => ‖cRow (a, b) k‖)
          (fun k : Fin r => ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖)
        nlinarith only [h1, h2,
          norm_nonneg (∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k)]
      have hPsq := hPact_norm_const j (a, b) hEab
      have hle : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2 ≤
          (ωJ j (a - b)) ^ 2 := by
        calc _ ≤ (∑ k : Fin r, ‖cRow (a, b) k‖ ^ 2) * (ωJ j (a - b)) ^ 2 := by
              rw [← hPsq]; exact hcs
          _ ≤ 1 * (ωJ j (a - b)) ^ 2 :=
              mul_le_mul_of_nonneg_right (hcRow_norm (a, b)) (sq_nonneg _)
          _ = (ωJ j (a - b)) ^ 2 := one_mul _
      nlinarith only [hle,
        norm_nonneg (∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k),
        hωJ_0 j (a - b)]
    · rw [ite_eq_right hEab, norm_zero]; exact hωJ_0 j (a - b)
  have hbuild_Exp : ∀ j : Fin r, ∃ Exp : TestExpansion p n,
      Exp.cost ≤ J_star ∧
      ravg (fun z : G × G => ‖cJ j z * mJ j (z.1 - z.2) * ϕ j z - Exp.eval z‖ ^ 2) ≤ s ^ 2 := by
    intro j
    have hcube_j : ∀ (E_sub : G → Prop),
        (s / 2) ^ 2 ≤ ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) →
        α₀ ≤ cubeAvg (fun z : G × G =>
          cJ j z * (if E_sub (z.1 - z.2) then mJ j (z.1 - z.2) else 0) * ϕ j z) := by
      intro E_sub hmass
      let F : G × G → Fin r → ℂ := fun z =>
        if E z ∧ E_sub (z.1 - z.2) then
          (mJ j (z.1 - z.2) * ϕ j z) • (D.P_act (z.1 - z.2) *ᵥ uCol z j)
        else 0
      have hF_norm : ∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1 := fun z => by
        dsimp only [F]; split_ifs
        · have h1 : ∑ k : Fin r, ‖((mJ j (z.1 - z.2) * ϕ j z) •
              (D.P_act (z.1 - z.2) *ᵥ uCol z j)) k‖ ^ 2 =
              ‖mJ j (z.1 - z.2)‖ ^ 2 * ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hϕ_norm j z, mul_one, mul_pow]
          rw [h1]
          have hm2 : ‖mJ j (z.1 - z.2)‖ ^ 2 ≤ 1 := by
            nlinarith only [hmJ_1 j (z.1 - z.2), norm_nonneg (mJ j (z.1 - z.2))]
          have hP2 := hPact_le1 z j
          have hPnn : 0 ≤ ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [hm2, hP2, hPnn, sq_nonneg ‖mJ j (z.1 - z.2)‖]
        · simp
      have hF_act : ∀ z, D.P_act (z.1 - z.2) *ᵥ F z = F z := fun z => by
        dsimp only [F]; split_ifs
        · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.P_act_mul_self]
        · simp
      have hF_equiv : ∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z := by
        intro h z
        have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
        dsimp only [F]; rw [hd]
        by_cases hcond : E z ∧ E_sub (z.1 - z.2)
        · have hcond' : E (z + (h, h)) ∧ E_sub (z.1 - z.2) := ⟨(hE_inv h z).mpr hcond.1, hcond.2⟩
          rw [ite_eq_left hcond', ite_eq_left hcond]
          have hcomm := D.σ_comm_P_act h z
          calc (mJ j (z.1 - z.2) * ϕ j (z + (h, h))) •
                (D.P_act (z.1 - z.2) *ᵥ uCol (z + (h, h)) j)
              = mJ j (z.1 - z.2) • (D.P_act (z.1 - z.2) *ᵥ
                  (ϕ j (z + (h, h)) • uCol (z + (h, h)) j)) := by
                rw [Matrix.mulVec_smul, smul_smul]
            _ = mJ j (z.1 - z.2) • (D.P_act (z.1 - z.2) *ᵥ
                  ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (ϕ j z • uCol z j))) := by
                rw [← hcol_equiv j h z hcond.1]
            _ = mJ j (z.1 - z.2) • (((D.P_act (z.1 - z.2) *
                  (D.σ h z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ (ϕ j z • uCol z j))) := by
                rw [Matrix.mulVec_mulVec]
            _ = mJ j (z.1 - z.2) • ((((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *
                  D.P_act (z.1 - z.2)) *ᵥ (ϕ j z • uCol z j))) := by rw [← hcomm]
            _ = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ
                  ((mJ j (z.1 - z.2) * ϕ j z) • (D.P_act (z.1 - z.2) *ᵥ uCol z j)) := by
                rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  Matrix.mulVec_smul, smul_smul]
        · have hcond' : ¬ (E (z + (h, h)) ∧ E_sub (z.1 - z.2)) :=
            fun ⟨h1, h2⟩ => hcond ⟨(hE_inv h z).mp h1, h2⟩
          rw [ite_eq_right hcond', ite_eq_right hcond, Matrix.mulVec_zero]
      have hnd := (D.active_nondegeneracy hf hδ hδ_le F hF_norm hF_act hF_equiv).2
      have hg_eq : (fun z : G × G => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k) =
          fun z : G × G =>
            cJ j z * (if E_sub (z.1 - z.2) then mJ j (z.1 - z.2) else 0) * ϕ j z := by
        ext z
        dsimp only [F, cJ]
        by_cases hEz : E z
        · by_cases hEs : E_sub (z.1 - z.2)
          · rw [ite_eq_left ⟨hEz, hEs⟩, ite_eq_left hEz, ite_eq_left hEs, Finset.mul_sum]
            have hact : ∑ k : Fin r, cRow z k * uCol z j k =
                ∑ k : Fin r, cRow z k * (D.P_act (z.1 - z.2) *ᵥ uCol z j) k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
              by_cases hk : k.val < D.m_rank (z.1 - z.2)
              · simp [hk]
              · simp only [ite_eq_right hk, zero_mul, mul_zero]
                dsimp only [cRow]
                rw [D.ℓ_eq_zero_of_inactive z k (Nat.not_lt.mp hk), mul_zero, zero_mul]
            rw [hact, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, cRow]; ring
          · simp [hEz, hEs]
        · simp [hEz]
      rw [hg_eq] at hnd
      have hF_ravg : ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) =
          ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) := by
        have hpt : ∀ z : G × G, ∑ k : Fin r, ‖F z k‖ ^ 2 =
            if E_sub (z.1 - z.2) then (ωJ j (z.1 - z.2) * ‖mJ j (z.1 - z.2)‖) ^ 2 else 0 := by
          intro z
          dsimp only [F]
          by_cases hEs : E_sub (z.1 - z.2)
          · by_cases hEz : E z
            · rw [ite_eq_left ⟨hEz, hEs⟩, ite_eq_left hEs]
              have h1 : ∑ k : Fin r, ‖((mJ j (z.1 - z.2) * ϕ j z) •
                    (D.P_act (z.1 - z.2) *ᵥ uCol z j)) k‖ ^ 2 =
                    ‖mJ j (z.1 - z.2)‖ ^ 2 *
                      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hϕ_norm j z, mul_one, mul_pow]
              rw [h1, hPact_norm_const j z hEz]; ring
            · rw [ite_eq_right (fun h => hEz h.1), ite_eq_left hEs]
              have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
              have hEd0 : ¬ E (z.1 - z.2, 0) := fun h =>
                hEz (by rw [← hbase]; exact (hE_inv z.2 (z.1 - z.2, 0)).mpr h)
              simp [ωJ, hEd0]
          · rw [ite_eq_right (fun h => hEs h.2), ite_eq_right hEs]; simp
        simp_rw [hpt]
        rw [ravg_prod, ravg_comm]
        have hinner : ∀ y : G, ravg (fun x : G =>
            if E_sub (x - y) then (ωJ j (x - y) * ‖mJ j (x - y)‖) ^ 2 else 0) =
            ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) := by
          intro y
          have := ravg_add_right (-y)
            (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)
          rw [← this]; refine ravg_congr fun x => by simp [sub_eq_add_neg]
        simp_rw [hinner, ravg_const]
      rw [hF_ravg] at hnd
      have hα_le : α₀ ≤ D.lam ^ 12 *
          (ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)) ^ 4 := by
        calc α₀ = (δ / 8) ^ 12 * ((s / 2) ^ 2) ^ 4 := by rw [hα0_eq]; ring
          _ ≤ D.lam ^ 12 * ((s / 2) ^ 2) ^ 4 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) D.hlam_lo 12)
                (by positivity)
          _ ≤ D.lam ^ 12 *
              (ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass 4) (by positivity)
      exact hα_le.trans hnd
    have hcs_err : ravg (fun z : G × G => ‖cJ j z - c' j z‖ ^ 2) ≤ (s / 4) ^ 2 :=
      (hc'_err j).trans (pow_le_pow_left₀ he_pos.le he_le_s4 2)
    have hgh_err : ravg (fun h : G => ravg (fun z : G × G =>
        ‖ϕ j z * star (ϕ j (z + (h, h))) - star (ρ' j h z)‖ ^ 2)) ≤ e ^ 2 := by
      rw [← ravg_prod (f := fun p : G × (G × G) =>
        ‖ϕ j p.2 * star (ϕ j (p.2 + (p.1, p.1))) - star (ρ' j p.1 p.2)‖ ^ 2)]
      refine (le_of_eq ?_).trans (hρ'_err j)
      refine ravg_congr fun p => ?_
      have hconj : ϕ j p.2 * star (ϕ j (p.2 + (p.1, p.1))) - star (ρ' j p.1 p.2) =
          star (star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2) := by
        simp only [star_sub, star_mul', star_star]
      rw [hconj, norm_star]
    exact scalar_coset_approximation (Ke := K_star) (Ks := K_star) hKstar
      hs_pos hs_lt1 hα0_pos hα0_le1
      (ϕ j) (cJ j) (c' j) (c' j) (ωJ j) (mJ j) (fun h z => star (ρ' j h z))
      (hϕ_norm j) (hcJ_le_ωJ j) (hωJ_0 j) (hωJ_1 j) (hmJ_1 j) hcube_j
      (hc'_norm j) (hc'_step j) (hc'_err j)
      (hc'_norm j) (hc'_step j) hcs_err
      (fun h z => by rw [norm_star]; exact hρ'_norm j h z)
      (fun h => isStep_map (hρ'_step j h) star)
      hgh_err
      (fun K _ a0 b0 g hg => near_equality_coset_prod hp K a0 b0 g hg)
  choose Exp hExp_cost hExp_err using hbuild_Exp
  exact ⟨Exp, hExp_cost, hExp_err⟩

/-- Modular helper: combine the `r` scalar `TestExpansion`s into a single correlating `TestTerm`. -/
lemma green_55_extract_term {p n r L : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {δ ζ s η J_star : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (hη_eq : η = s ^ 2) (hs_eq : s = (δ / 8) * δ / (100 * (r : ℝ)))
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hcube_f : cubeAvg f ≥ δ)
    (D : DiagonalData f δ r L ζ)
    (E : (Fin n → ZMod p) × (Fin n → ZMod p) → Prop) [DecidablePred E]
    (U : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (ϕ : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (W : (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (Exp : Fin r → TestExpansion p n)
    (hE_bad : ravg (fun z => if E z then (0 : ℝ) else 1) < η)
    (hdecomp : ∀ (u0 : (Fin n → ZMod p) → Fin r → ℂ) (z : (Fin n → ZMod p) × (Fin n → ZMod p)),
      E z → ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) k =
        ∑ j : Fin r,
          (∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) j * ϕ j z)
    (hExp_cost : ∀ j, (Exp j).cost ≤ J_star)
    (hExp_err : ∀ j, ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
      ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
        ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
        (Exp j).eval z‖ ^ 2) ≤ s ^ 2) :
    ∃ T : TestTerm p n,
      ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤
        ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => f z * star (T.eval z))‖ := by
  let G := Fin n → ZMod p
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  let S_exp : TestExpansion p n := (List.finRange r).flatMap Exp
  have hS_eval : ∀ z, S_exp.eval z = ∑ j : Fin r, (Exp j).eval z := fun z => by
    rw [TestExpansion.eval_flatMap, ← Fin.sum_univ_def]
  have hS_cost : S_exp.cost ≤ (r : ℝ) * J_star := by
    rw [TestExpansion.cost_flatMap, ← Fin.sum_univ_def]
    calc ∑ j : Fin r, (Exp j).cost
        ≤ ∑ _j : Fin r, J_star := Finset.sum_le_sum fun j _ => hExp_cost j
      _ = (r : ℝ) * J_star := by simp
  have hlu_le1 : ∀ z, ‖(D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k‖ ≤ 1 := by
    intro z
    have hcs : ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤
        (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖D.u z k‖ ^ 2) := by
      have h1 : ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ≤ ∑ k : Fin r, ‖D.ℓ z k‖ * ‖D.u z k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin r => ‖D.ℓ z k‖)
        (fun k : Fin r => ‖D.u z k‖)
      nlinarith only [h1, h2, norm_nonneg (∑ k : Fin r, D.ℓ z k * D.u z k)]
    have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
    have hsq : ‖(D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
      have hprod : (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖D.u z k‖ ^ 2) ≤ D.lam⁻¹ * 1 :=
        mul_le_mul (D.ℓ_norm_sq_le hf hδ z) (D.u_norm_sq_le_one hf z)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hDlam_pos.le)
      have hle : D.lam ^ 2 * ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤ D.lam ^ 2 * D.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (hcs.trans (by linarith only [hprod])) (sq_nonneg _)
      have hsimp : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
      linarith only [hle, hsimp, hDlam_le1]
    nlinarith only [hsq, norm_nonneg ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)]
  have hdecomp_full : ∀ z,
      (if E z then (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k else 0) =
        ∑ j : Fin r,
          (if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
          ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z := by
    intro z
    by_cases hEz : E z
    · rw [ite_eq_left hEz, D.u_eq_Φ_mulVec_u0 z]
      have h1 : (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k *
            ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) k =
          ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
            ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hdecomp D.u0 z hEz]
      refine Finset.sum_congr rfl fun j _ => by simp only [ite_eq_left hEz]
    · rw [ite_eq_right hEz]
      exact (Finset.sum_eq_zero fun j _ => by simp [hEz]).symm
  have hL1_err : ravg (fun z : G × G =>
      ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖) ≤ D.lam * δ / 4 := by
    have hpt : ∀ z : G × G,
        ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ ≤
        (if E z then (0 : ℝ) else 1) +
        ∑ j : Fin r,
          ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
            (Exp j).eval z‖ := by
      intro z
      have hsplit : (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z =
          ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) -
            if E z then (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) else 0) +
          ((if E z then (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) else 0) - S_exp.eval z) :=
        by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hEz : E z
        · simp [hEz]
        · simp only [ite_eq_right hEz, sub_zero]; exact hlu_le1 z
      · rw [hdecomp_full z, hS_eval z, ← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    have hsum_L1 : ∑ j : Fin r,
        ravg (fun z : G × G =>
          ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
            (Exp j).eval z‖) ≤ (r : ℝ) * s := by
      calc _ ≤ ∑ _j : Fin r, s := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsq := (ravg_sq_le_ravg_sq _).trans (hExp_err j)
            have hnn : 0 ≤ ravg (fun z : G × G =>
                ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
                    (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
                  ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
                  (Exp j).eval z‖) := ravg_nonneg fun _ => norm_nonneg _
            nlinarith only [hsq, hnn, hs_pos]
        _ = (r : ℝ) * s := by simp
    have htot : ravg (fun z : G × G =>
        ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖) ≤ η + (r : ℝ) * s := by
      refine (ravg_mono hpt).trans ?_
      rw [ravg_add, ravg_sum]
      linarith only [hE_bad, hsum_L1]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hη_le_rs : η ≤ (r : ℝ) * s := by
      rw [hη_eq]; nlinarith only [hs_pos, hs_lt1, hr1]
    have h2rs : 2 * ((r : ℝ) * s) = (δ / 8) * δ / 50 := by
      rw [hs_eq]; field_simp [hr_pos.ne']; ring
    have h50 : (δ / 8) * δ / 50 ≤ D.lam * δ / 4 := by
      nlinarith only [D.hlam_lo, hδ]
    linarith only [htot, hη_le_rs, h2rs, h50]
  have hcorr_S : (δ / 8) * δ / 2 ≤ ‖avg (fun z : G × G => f z * star (S_exp.conj.eval z))‖ := by
    have hcorr_D := D.corr_f_ge hf hδ
    have h1 : D.lam * (3 * δ / 4) ≤
        ravg (fun z : G × G => (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re) := by
      have hrew : ∀ z : G × G,
          (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re =
          D.lam * (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re := fun z => by
        have : f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k) =
            (D.lam : ℂ) * (f z * ∑ k : Fin r, D.ℓ z k * D.u z k) := by ring
        rw [this, Complex.re_ofReal_mul]
      simp_rw [hrew]; rw [ravg_const_mul]
      have hgap : 3 * δ / 4 ≤ cubeAvg f - D.lam := by linarith only [D.hlam_hi, hcube_f]
      exact mul_le_mul_of_nonneg_left (hgap.trans hcorr_D) hDlam_pos.le
    have hdiff : ravg (fun z : G × G =>
        (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re) -
        ravg (fun z : G × G => (f z * S_exp.eval z).re) ≤ D.lam * δ / 4 := by
      rw [← ravg_sub]
      refine (ravg_mono fun z => ?_).trans hL1_err
      have hsub : (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re -
          (f z * S_exp.eval z).re =
          (f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)).re := by
        rw [← Complex.sub_re, ← mul_sub]
      rw [hsub]
      calc (f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)).re
          ≤ ‖f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)‖ :=
            Complex.re_le_norm _
        _ = ‖f z‖ * ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ := norm_mul _ _
        _ ≤ 1 * ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ :=
            mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)
        _ = ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ := one_mul _
    have hre_ge : (δ / 8) * δ / 2 ≤ ravg (fun z : G × G => (f z * S_exp.eval z).re) := by
      have : (δ / 8) * δ / 2 ≤ D.lam * δ / 2 := by nlinarith only [D.hlam_lo, hδ]
      linarith only [this, h1, hdiff]
    have heq_conj : avg (fun z : G × G => f z * star (S_exp.conj.eval z)) =
        avg (fun z : G × G => f z * S_exp.eval z) :=
      avg_congr fun z => by rw [TestExpansion.eval_conj, star_star]
    rw [heq_conj]
    exact hre_ge.trans (by rw [← avg_re]; exact Complex.re_le_norm _)
  obtain ⟨hcost_pos, T, hT_corr⟩ :=
    TestExpansion.exists_corr_term f S_exp.conj (by positivity) hcorr_S
  rw [TestExpansion.cost_conj] at hcost_pos hT_corr
  refine ⟨T, ?_⟩
  have hC_le : ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤ ((δ / 8) * δ / 2) / S_exp.cost :=
    div_le_div_of_nonneg_left (by positivity) hcost_pos hS_cost
  exact hC_le.trans hT_corr

/-- Modular helper: given `A_star, A_approx` with step bound `L_A`, run Sections 6 and 7 to
produce a correlating `TestTerm` with cost bound independent of `n, f`. -/
lemma green_55_from_A {p n r L L_A : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hr2 : 2 ≤ r) (hL_pos : 0 < L) (hLA_pos : 0 < L_A)
    {δ ζ γ η s α₀ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (hη_eq : η = s ^ 2) (hs_eq : s = (δ / 8) * δ / (100 * (r : ℝ)))
    (hα0_pos : 0 < α₀) (hα0_le1 : α₀ ≤ 1)
    (hα0_eq : α₀ = ((δ / 8) ^ 3 * (s / 2) ^ 2) ^ 4)
    (hζ_pos : 0 < ζ) (hζ_esc : ζ ≤ scalarStepE α₀ s / 100)
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hcube_f : cubeAvg f ≥ δ)
    (D : DiagonalData f δ r L ζ)
    (A_star A_approx : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix (Fin r) (Fin r) ℂ)
    (hA_herm : ∀ z, (A_star z).IsHermitian)
    (hA_cov : ∀ h z, A_star (z + (h, h)) =
      (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
        (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (hA_gap : ravg (fun z => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η)
    (hAp_step : IsStep L_A A_approx)
    (hAp_err : ravg (fun z => frobSq (A_approx z - A_star z)) ≤
      (scalarizeA r γ (scalarStepE α₀ s)) ^ 2) :
    let K_star := L * (L_A * L_A)
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := K_star ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (K_star : ℝ)
    ∃ T : TestTerm p n,
      ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤
        ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => f z * star (T.eval z))‖ := by
  intro K_star t e Q S J J_star
  let G := Fin n → ZMod p
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
  have he_pos : 0 < e := scalarStepE_pos hα0_pos hs_pos
  have hKstar_ge1 : 1 ≤ K_star := mul_pos hL_pos (mul_pos hLA_pos hLA_pos)
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  let cRowTilde : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ_tilde z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  have hcRowT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRowTilde, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.hℓ_tilde_norm z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * (D.lam⁻¹) ^ 2 = 1 := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3]
  have hcRowT_step : IsStep L cRowTilde :=
    isStep_map D.hℓ_tilde_step (fun v k => (D.lam : ℂ) * v k)
  have hcRowT_err :
      ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 := by
    have hpt : ∀ z : G × G, ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2 =
        D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2 := fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : cRowTilde z k - cRow z k = (D.lam : ℂ) * (D.ℓ_tilde z k - D.ℓ z k) := by
        dsimp only [cRowTilde, cRow]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [ravg_const_mul]
    have hlam2 : D.lam ^ 2 ≤ 1 := by nlinarith only [hDlam_pos, hDlam_le1]
    have hnn : 0 ≤ ravg (fun z : G × G => ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2) :=
      ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hlam2, hnn, D.hℓ_tilde_err]
  have hAp_err' : ravg (fun z : G × G => frobSq (A_star z - A_approx z)) ≤
      (scalarizeA r γ e) ^ 2 := by
    have hsym : ∀ z, frobSq (A_star z - A_approx z) = frobSq (A_approx z - A_star z) := fun z => by
      unfold frobSq
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.sub_apply, norm_sub_rev]
    simp_rw [hsym]; exact hAp_err
  have hσ_err_prod : ravg (fun p : G × (G × G) =>
      frobSq ((D.σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
        (D.σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
    rw [ravg_prod]
    exact (ravg_mono fun h => D.hσ_tilde_err h).trans (le_of_eq (ravg_const _))
  obtain ⟨E, _hE_dec, U, ϕ, W, c', ρ', hE_inv, hE_bad, hϕ_norm, hU_diag, _hΦ_fac, hdecomp,
    hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩ :=
    eigenbasis_scalarization hr2 hγ_pos hγ_le1 he_pos hζ_pos.le hζ_esc
      D.σ (fun h k z => (congr_arg Subtype.val (D.σ_cocycle h k z)).symm)
      D.Φ (fun h z => congr_arg Subtype.val (D.Φ_translate h z))
      cRow cRowTilde hcRow_norm hcRowT_step hcRowT_norm hcRowT_err
      D.σ_tilde D.hσ_tilde_step hσ_err_prod
      A_star A_approx hA_herm hA_cov hA_gap hAp_step hAp_err'
  obtain ⟨Exp, hExp_cost, hExp_err⟩ :=
    green_55_scalar_approx (K_star := K_star) hp hKstar_ge1 hδ hδ_le hs_pos hs_lt1
      hα0_pos hα0_le1 hα0_eq hf D E U ϕ W c' ρ' hE_inv hϕ_norm hU_diag
      hc'_norm hc'_step hc'_err hρ'_norm hρ'_step hρ'_err
  exact green_55_extract_term (by omega : 1 ≤ r) hδ hδ_le hs_pos hs_lt1 hη_eq hs_eq hf hcube_f
    D E U ϕ W Exp hE_bad hdecomp hExp_cost hExp_err

lemma green_55_fixed_delta (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_hcube : cubeAvg f ≥ δ),
        ∃ (a b c : (Fin n → ZMod p) → ℂ)
          (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
          C_δ ≤ ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
            f z * star (a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)))‖ := by
  classical
  -- Step 1: Choose all quantitative parameters from `(p, δ)` alone.
  let r : ℕ := Nat.ceil (8 / δ)
  have hr_ge8 : 8 ≤ r := by
    have h8 : (8 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ]; nlinarith only [hδ, hδ_le]
    have h8' : (8 : ℝ) ≤ (r : ℝ) := h8.trans (Nat.le_ceil _)
    exact_mod_cast h8'
  have hr2 : 2 ≤ r := by omega
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr1]
  let lam_lo : ℝ := δ / 8
  have hlam_lo_pos : 0 < lam_lo := by positivity
  have hlam_lo_le : lam_lo ≤ 1 / 8 := by dsimp only [lam_lo]; linarith only [hδ_le]
  let s : ℝ := lam_lo * δ / (100 * (r : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    rw [div_lt_one (by positivity)]
    have h1 : lam_lo * δ ≤ 1 / 8 := by nlinarith only [hlam_lo_pos, hlam_lo_le, hδ, hδ_le]
    linarith only [h1, hr1]
  let η : ℝ := s ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hs_pos
  have hη_lt1 : η < 1 := by dsimp only [η]; nlinarith only [hs_pos, hs_lt1]
  let κ : ℝ := (lam_lo ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4
  have hκ_pos : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    have hbase : lam_lo ^ 3 * (η / 2) / (2 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : lam_lo ^ 3 ≤ 1 := by nlinarith only [hlam_lo_pos, hlam_lo_le, sq_nonneg lam_lo]
      have h2 : η / 2 ≤ 1 := by linarith only [hη_lt1]
      nlinarith only [h1, h2, hr1, hlam_lo_pos, hη_pos]
    exact pow_le_one₀ (by positivity) hbase
  let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
  let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
  let m_max : ℕ := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
  have hε_pos : 0 < ε := by positivity
  let α₀ : ℝ := (lam_lo ^ 3 * (s / 2) ^ 2) ^ 4
  have hα0_pos : 0 < α₀ := by positivity
  have hα0_le1 : α₀ ≤ 1 := by
    dsimp only [α₀]
    have hbase : lam_lo ^ 3 * (s / 2) ^ 2 ≤ 1 := by
      have h1 : lam_lo ^ 3 ≤ 1 := by nlinarith only [hlam_lo_pos, hlam_lo_le, sq_nonneg lam_lo]
      have h2 : (s / 2) ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_lt1]
      nlinarith only [h1, h2, hlam_lo_pos, hs_pos]
    exact pow_le_one₀ (by positivity) hbase
  let e_sc : ℝ := scalarStepE α₀ s
  have he_sc_pos : 0 < e_sc := scalarStepE_pos hα0_pos hs_pos
  -- Step 2: Obtain uniform spectral gap `γ` from Section 5 (independent of `n, f`).
  have hweyl_frob : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (Fin r))),
      |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ frobNorm (A - B) := fun hA hB j =>
    (weyl_eigenvalues₀ hA hB j).trans (opNormM_le_frobNorm _)
  obtain ⟨γ_raw, hγ_raw_pos, hsep⟩ := separating_covariant_field hr2 hη_pos hη_lt1 hκ_pos hκ_le1
    hweyl_frob
  let γ : ℝ := min γ_raw 1
  have hγ_pos : 0 < γ := lt_min hγ_raw_pos zero_lt_one
  have hγ_le1 : γ ≤ 1 := min_le_right _ _
  have hγ_le_raw : γ ≤ γ_raw := min_le_left _ _
  let e_A : ℝ := scalarizeA r γ e_sc
  have he_A_pos : 0 < e_A := scalarizeA_pos hr2 hγ_pos he_sc_pos
  let ζ : ℝ := min (min (1 / 2) (ε / 16)) (min (e_sc / 100) (e_A / 16))
  have hζ_pos : 0 < ζ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  have h16ζ_ε : 16 * ζ ≤ ε := by
    have h1 : ζ ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h1]
  have h16ζ_eA : 16 * ζ ≤ e_A := by
    have h1 : ζ ≤ e_A / 16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1]
  have hζ_esc : ζ ≤ e_sc / 100 := (min_le_right _ _).trans (min_le_left _ _)
  -- Step 3: Obtain uniform step complexity `L` from Section 4 (independent of `n, f`).
  obtain ⟨L, hL_pos, hspec⟩ := spectral_coordinates hδ hδ_le hζ_pos
  -- Step 4: Compute the uniform cost bound `J_star` and final constant `C_δ > 0`.
  let q_det : ℕ := Nat.ceil (4 / ε ^ 2) + 1
  let K : ℕ := L ^ (4 * q_det)
  let M_e : ℕ := Nat.ceil (8 / (e_A / 8)) + 1
  let L_Xe : ℕ := (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ m_max
  let q_e : ℕ := Nat.ceil (16 / e_A ^ 2) + 1
  let L_A : ℕ := (L * L_Xe) ^ q_e
  let K_star : ℕ := L * (L_A * L_A)
  have hK_pos : 0 < K := pow_pos hL_pos _
  have hLXe_pos : 0 < L_Xe := pow_pos (mul_pos (pow_pos hK_pos 3) (by positivity)) _
  have hLA_pos : 0 < L_A := pow_pos (mul_pos hL_pos hLXe_pos) _
  have hKstar_ge1 : 1 ≤ K_star := mul_pos hL_pos (mul_pos hLA_pos hLA_pos)
  let t_sc : ℝ := scalarStepT α₀ s
  let Q_sc : ℕ := Nat.ceil (e_sc⁻¹ ^ 2)
  let S_sc : ℕ := K_star ^ (2 * Q_sc)
  let J_sc : ℕ := 4 * Nat.floor (4 * (S_sc : ℝ) / e_sc ^ 2) +
    12 * Nat.floor (6 * (S_sc : ℝ) / t_sc ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hSsc_pos : 0 < S_sc := pow_pos hKstar_ge1 _
  let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J_sc)) * (S_sc : ℝ) * (K_star : ℝ)
  have hJstar_pos : 0 < J_star := by positivity
  let C_δ : ℝ := (lam_lo * δ / 2) / ((r : ℝ) * J_star)
  refine ⟨C_δ, by positivity, ?_⟩
  -- Step 5: Prove the correlation lower bound for any `n ≥ 1` and 1-bounded `f`.
  intro n _hn f hf hcube_f
  let G := Fin n → ZMod p
  obtain ⟨D⟩ := hspec G f hf hcube_f
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le hlam_lo_pos D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
  have hκ_Dlam : κ ≤ (D.lam ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4 := by
    dsimp only [κ]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_lo_pos.le D.hlam_lo 3) (by positivity)
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  let cRowTilde : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ_tilde z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  have hcRowT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRowTilde, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.hℓ_tilde_norm z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * (D.lam⁻¹) ^ 2 = 1 := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3]
  have hcRowT_step : IsStep L cRowTilde :=
    isStep_map D.hℓ_tilde_step (fun v k => (D.lam : ℂ) * v k)
  have hcRowT_err :
      ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 := by
    have hpt : ∀ z : G × G, ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2 =
        D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2 := fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : cRowTilde z k - cRow z k = (D.lam : ℂ) * (D.ℓ_tilde z k - D.ℓ z k) := by
        dsimp only [cRowTilde, cRow]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [ravg_const_mul]
    have hlam2 : D.lam ^ 2 ≤ 1 := by nlinarith only [hDlam_pos, hDlam_le1]
    have hnn : 0 ≤ ravg (fun z : G × G => ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2) :=
      ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hlam2, hnn, D.hℓ_tilde_err]
  have hactive_sep : ∀ (F : G × G → Fin r → ℂ),
      (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
      (∀ z, Matrix.diagonal (fun k : Fin r =>
        if k.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ F z = F z) →
      (∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
      D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
        ravg (fun w : G × G × G × G =>
          ‖avg (fun h : G =>
            let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
            g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
            star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2) := by
    intro F hFn hFa hFe
    have hnd := (D.active_nondegeneracy hf hδ hδ_le F hFn hFa hFe).2
    have hgeq : (fun z : G × G => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k) =
        fun z => ∑ k : Fin r, cRow z k * F z k := by
      ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [cRow]; ring
    rw [hgeq, cubeAvg_eq_ravg_avgShift4_sq] at hnd
    exact hnd
  have halign_sep : ∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
      (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
      ∃ D' : Matrix.unitaryGroup (Fin r) ℂ,
        frobSq ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z -
            Z * (D' : Matrix (Fin r) (Fin r) ℂ)) ≤
          Real.sqrt ((r : ℝ) ^ 3) *
            frobNorm ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) *
              (Z * Zᴴ) * (U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)ᴴ -
              Z * Zᴴ) := by
    intro Z U
    obtain ⟨D', hD'⟩ := exists_unitary_factor_align Z U
    refine ⟨D', hD'.trans ?_⟩
    have htr := traceNormH_le_sqrt_mul_frobNorm (A := (U : Matrix _ _ ℂ) * (Z * Zᴴ) *
      (U : Matrix _ _ ℂ)ᴴ - Z * Zᴴ) (by
        have hρ : (Z * Zᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Z
        have hρ' : ((U : Matrix _ _ ℂ) * (Z * Zᴴ) * (U : Matrix _ _ ℂ)ᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hρ.eq]
          simp only [Matrix.mul_assoc]
        exact hρ'.sub hρ)
    have hcard : (Fintype.card (Fin r × Fin r × Fin r) : ℝ) = (r : ℝ) ^ 3 := by
      simp [Fintype.card_prod]; ring
    rw [hcard] at htr
    exact htr
  have : NeZero r := ⟨by omega⟩
  obtain ⟨A_star, A_approx, hA_herm, _hA_frob, hA_cov, hA_gap_raw, hAp_step, _hAp_herm,
    _hAp_frob, hAp_err⟩ :=
    hsep hL_pos hDlam_pos hDlam_le1 hκ_Dlam D.m_rank D.Φ D.σ D.σ_tilde cRow cRowTilde
      hζ_pos he_A_pos h16ζ_ε h16ζ_eA
      (fun h z => congr_arg Subtype.val (D.Φ_translate h z))
      (fun z l hl => D.Φ_conj_matUnit_of_inactive z l hl)
      (fun z => D.Φ_comm_P_act z)
      (fun z k hk => by dsimp only [cRow]; rw [D.ℓ_eq_zero_of_inactive z k hk, mul_zero])
      hcRow_norm hcRowT_norm hcRowT_step hcRowT_err D.hσ_tilde_step D.hσ_tilde_err
      hactive_sep
      (fun X hX _ hq => hilbert_sample X hX hq)
      (fun X hX _ hq => hilbert_sample X hX hq)
      halign_sep roundDisk roundDiskIdx roundDisk_factors norm_roundDisk_le_one
      (fun M hM z hz => norm_sub_roundDisk_le hM hz)
  have hA_gap : ravg (fun z : G × G => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η := by
    refine lt_of_le_of_lt (ravg_mono fun z => ?_) hA_gap_raw
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hγ_le_raw) h2
    · norm_num
    · exact le_rfl
  obtain ⟨T, hT_corr⟩ :=
    green_55_from_A hp hr2 hL_pos hLA_pos hδ hδ_le hγ_pos hγ_le1 hs_pos hs_lt1
      rfl rfl hα0_pos hα0_le1 rfl hζ_pos hζ_esc hf hcube_f D A_star A_approx
      hA_herm hA_cov hA_gap hAp_step hAp_err
  exact ⟨T.a, T.b, T.c, T.B, T.ha, T.hb, T.hc, hT_corr⟩

end FinalAssembly


/--
The diagonal-direction inverse question [Gr24, Problem 55; Au14, §1.3].

Let $p$ be an odd prime and suppose that $f : \mathbb{F}_p^n \times \mathbb{F}_p^n \to \mathbb{C}$
is a function bounded pointwise by 1. Suppose that
$\mathbb{E}_h \lVert \Delta_{(h,h)} f \rVert_{\square}^4 \geq \delta$.

Does $f$ correlate with a function of the form
$a(x)b(y)c(x-y)e_p(B(x,y))$, where $B$ is bilinear and
$e_p(t) = \exp(2\pi i t/p)$?

NOTE: here "correlate" means that the inner product is at least $C(\delta) > 0$, see [GTZ12, Conjecture 1.2].
-/
theorem green_55_proof :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ C : ℝ → ℝ, (∀ δ > 0, 0 < C δ) ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      δ ≤ 1 →
      (1 / (p^n : ℝ)) * ∑ h : 𝔽ₚⁿ, boxNorm4 (multiplicativeDerivative (h, h) f) ≥ δ →
      ∃ (a b c : 𝔽ₚⁿ → ℂ) (B : 𝔽ₚⁿ →ₗ[ZMod p] 𝔽ₚⁿ →ₗ[ZMod p] ZMod p),

        -- Common assumption for inverse Gowers norm theorems, prevents trivial solutions by
        -- arbitrarily scaling one of the functions (and thus the correlation).
        (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧

        ‖(1 / (p^(2*n) : ℝ)) * ∑ x : 𝔽ₚⁿ, ∑ y : 𝔽ₚⁿ,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y))‖ ≥ C δ := by
  classical
  intro p _ hp
  refine ⟨fun δ => if h : 0 < δ ∧ δ ≤ 1 then (green_55_fixed_delta p hp δ h.1 h.2).choose else 1,
    ?_, ?_⟩
  · intro δ hδ
    dsimp only
    by_cases h1 : δ ≤ 1
    · rw [dite_eq_left ⟨hδ, h1⟩]
      exact (green_55_fixed_delta p hp δ hδ h1).choose_spec.1
    · rw [dite_eq_right (fun h => h1 h.2)]; exact zero_lt_one
  · intro δ hδ n hn f hf hδ_le h_bound
    have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by
      simp [ZMod.card]
    have hcube : cubeAvg f ≥ δ := by
      have heq : cubeAvg f =
          (1 / (p ^ n : ℝ)) *
            ∑ h : Fin n → ZMod p, boxNorm4 (multiplicativeDerivative (h, h) f) := by
        unfold cubeAvg ravg
        rw [hcard, one_div]; push_cast; rfl
      rw [heq]; exact h_bound
    obtain ⟨a, b, c, B, ha, hb, hc, hcorr⟩ :=
      (green_55_fixed_delta p hp δ hδ hδ_le).choose_spec.2 n hn f hf hcube
    refine ⟨a, b, c, B, ha, hb, hc, ?_⟩
    dsimp only
    rw [dite_eq_left ⟨hδ, hδ_le⟩]
    have heq_avg :
        (1 / ((p ^ (2 * n) : ℝ) : ℂ)) * ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y)) =
        avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
          f z * star (a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2))) := by
      unfold avg
      rw [Fintype.card_prod, hcard, Fintype.sum_prod_type]
      congr 1
      have hpow : (p ^ (2 * n) : ℝ) = (p ^ n : ℝ) * (p ^ n : ℝ) := by
        rw [two_mul, pow_add]
      rw [one_div, hpow]; push_cast; rfl
    rw [← heq_avg] at hcorr
    exact hcorr


end Green55
