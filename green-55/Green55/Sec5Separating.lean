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

public import Green55.Sec4Spectral

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace SeparatingFields

open scoped Matrix

abbrev PartFn (G : Type*) (K : ℕ) := G → Fin K

abbrev TensorTab (K r : ℕ) :=
  Fin K → Fin K → Fin K → Fin K → Fin r × Fin r × Fin r × Fin r → ℂ

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

def IsRankTwoProj {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  R.IsHermitian ∧ R * R = R ∧ R.trace = 2

noncomputable def tracelessProj {r : ℕ} (R M : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  R * M * R - ((1 / 2 : ℂ) * (R * M * R).trace) • R


/- ### 5.1 Schwartz-Zippel, Hankel Discriminant, Simple Spectrum in Span -/

/-- Finite-grid Schwartz-Zippel bound on `MvPolynomial (Fin m) ℂ`. -/
lemma mvPolynomial_card_roots_grid :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℂ) (D N : ℕ),
      P ≠ 0 → P.totalDegree ≤ D → 0 < N →
      (Finset.univ.filter (fun t : Fin m → Fin N =>
        MvPolynomial.eval (fun i => (((t i).val : ℝ) / (N : ℝ) : ℂ)) P = 0)).card ≤
        D * N ^ (m - 1) := by
  intro m
  induction m with
  | zero =>
    intro P D N hP _ _
    have hne : MvPolynomial.eval (fun i : Fin 0 =>
      (((Fin.elim0 i : Fin N).val : ℝ) / (N : ℝ) : ℂ)) P ≠ 0 := by
      intro h0
      apply hP
      rw [MvPolynomial.eq_C_of_isEmpty P] at h0 ⊢
      simpa using h0
    have hemp : Finset.univ.filter (fun t : Fin 0 → Fin N =>
        MvPolynomial.eval (fun i => (((t i).val : ℝ) / (N : ℝ) : ℂ)) P = 0) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have hfun : (fun i : Fin 0 => (((t i).val : ℝ) / (N : ℝ) : ℂ)) =
          (fun i : Fin 0 => (((Fin.elim0 i : Fin N).val : ℝ) / (N : ℝ) : ℂ)) :=
        funext fun i => Fin.elim0 i
      rw [hfun]; exact hne
    rw [hemp]; simp
  | succ m ih =>
    intro P D N hP hdeg hN
    let Q : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m P
    have hQne : Q ≠ 0 := by
      intro h0; apply hP; exact (MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [Q] using h0)
    let d : ℕ := Q.natDegree
    let lc : MvPolynomial (Fin m) ℂ := Q.leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hcoeff_deg : ∀ (k : ℕ) (s : Fin m →₀ ℕ), s ∈ (Q.coeff k).support →
        k + s.sum (fun _ e => e) ≤ D := by
      intro k s hs
      rw [MvPolynomial.mem_support_iff] at hs
      have h1 : P.coeff (Finsupp.cons k s) ≠ 0 := by
        rwa [← MvPolynomial.finSuccEquiv_coeff_coeff]
      have hmem : Finsupp.cons k s ∈ P.support := MvPolynomial.mem_support_iff.mpr h1
      have hle : (Finsupp.cons k s).sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u.sum fun _ e => e) hmem
      have hsum : (Finsupp.cons k s).sum (fun _ e => e) = k + s.sum (fun _ e => e) := by
        rw [Finsupp.sum_cons]
      omega
    have hd_le : d ≤ D := by
      obtain ⟨s, hs⟩ :=
        Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hlc_ne)
      have := hcoeff_deg d s hs
      omega
    have hlc_deg : lc.totalDegree ≤ D - d := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs => ?_
      have := hcoeff_deg d s hs
      omega
    let gridVal : Fin N → ℂ := fun k => (((k.val : ℝ) / (N : ℝ)) : ℂ)
    have hgridVal_inj : Function.Injective gridVal := by
      intro a b hab
      have h1 : ((a.val : ℝ) / (N : ℝ)) = ((b.val : ℝ) / (N : ℝ)) := by
        apply Complex.ofReal_inj.mp
        simpa [gridVal, Complex.ofReal_div] using hab
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have h2 : (a.val : ℝ) = (b.val : ℝ) := by
        have := congr_arg (· * (N : ℝ)) h1
        simpa [div_mul_cancel₀ _ hNpos.ne'] using this
      exact Fin.ext (by exact_mod_cast h2)
    let e : (Fin (m + 1) → Fin N) ≃ Fin N × (Fin m → Fin N) :=
      { toFun := fun t => (t 0, Fin.tail t)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun t => Fin.cons_self_tail t
        right_inv := fun p => by ext <;> simp }
    have hcard_eq : (Finset.univ.filter (fun t : Fin (m + 1) → Fin N =>
        MvPolynomial.eval (fun i => gridVal (t i)) P = 0)).card =
        (Finset.univ.filter (fun p : Fin N × (Fin m → Fin N) =>
          Polynomial.eval (gridVal p.1) (Q.map (MvPolynomial.eval (fun i =>
            gridVal (p.2 i)))) = 0)).card := by
      refine Finset.card_bij (fun t _ => e t) (fun t ht => ?_) (fun _ _ _ _ h =>
        e.injective h) (fun p hp => ?_)
      · rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (fun i =>
          gridVal (Fin.tail t i)) (gridVal (t 0)) P
        have hcons : Fin.cons (gridVal (t 0)) (fun i => gridVal (Fin.tail t i)) =
            fun i => gridVal (t i) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons] at hev
        dsimp only [Q, e]
        simp only [Equiv.coe_fn_mk]
        rw [← hev]; exact ht.2
      · rw [Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (fun i => gridVal (p.2 i)) (gridVal p.1) P
        have hcons : Fin.cons (gridVal p.1) (fun i => gridVal (p.2 i)) =
            fun i => gridVal (e.symm p i) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons] at hev
        rw [hev]; exact hp.2
    rw [hcard_eq]
    let badTail : Finset (Fin m → Fin N) :=
      Finset.univ.filter (fun t' => MvPolynomial.eval (fun i => gridVal (t' i)) lc = 0)
    let goodTail : Finset (Fin m → Fin N) :=
      Finset.univ.filter (fun t' => MvPolynomial.eval (fun i => gridVal (t' i)) lc ≠ 0)
    have hsum_fiber : (Finset.univ.filter (fun p : Fin N × (Fin m → Fin N) =>
          Polynomial.eval (gridVal p.1) (Q.map (MvPolynomial.eval (fun i =>
            gridVal (p.2 i)))) = 0)).card =
        ∑ t' : Fin m → Fin N,
          (Finset.univ.filter (fun x : Fin N =>
            Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
              gridVal (t' i)))) = 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) (fun p hp => ?_) ?_ ?_
      · rw [Finset.mem_filter] at hp
        simp [Finset.mem_sigma, hp.2]
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    rw [hsum_fiber]
    have hsplit : ∑ t' : Fin m → Fin N,
          (Finset.univ.filter (fun x : Fin N =>
            Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
              gridVal (t' i)))) = 0)).card =
        (∑ t' ∈ badTail, (Finset.univ.filter (fun x : Fin N =>
            Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
              gridVal (t' i)))) = 0)).card) +
        (∑ t' ∈ goodTail, (Finset.univ.filter (fun x : Fin N =>
            Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
              gridVal (t' i)))) = 0)).card) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext t'; simp [em]
    rw [hsplit]
    have hbad_bound : ∑ t' ∈ badTail,
        (Finset.univ.filter (fun x : Fin N =>
          Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
            gridVal (t' i)))) = 0)).card ≤
        badTail.card * N := by
      calc ∑ t' ∈ badTail, _ ≤ ∑ _t' ∈ badTail, N := Finset.sum_le_sum fun t' _ =>
            (Finset.card_filter_le _ _).trans (by simp)
        _ = badTail.card * N := by simp
    have hgood_bound : ∑ t' ∈ goodTail,
        (Finset.univ.filter (fun x : Fin N =>
          Polynomial.eval (gridVal x) (Q.map (MvPolynomial.eval (fun i =>
            gridVal (t' i)))) = 0)).card ≤
        goodTail.card * d := by
      calc ∑ t' ∈ goodTail, _ ≤ ∑ _t' ∈ goodTail, d := by
            refine Finset.sum_le_sum fun t' ht' => ?_
            rw [Finset.mem_filter] at ht'
            let q : Polynomial ℂ := Q.map (MvPolynomial.eval (fun i => gridVal (t' i)))
            have hq_ne : q ≠ 0 := by
              intro h0
              have hc := congr_arg (fun p => p.coeff d) h0
              simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
              exact ht'.2 hc
            have hq_deg : q.natDegree ≤ d := Polynomial.natDegree_map_le
            have himg : (Finset.univ.filter (fun x : Fin N =>
              Polynomial.eval (gridVal x) q = 0)).card =
                ((Finset.univ.filter (fun x : Fin N =>
                  Polynomial.eval (gridVal x) q = 0)).image gridVal).card :=
              (Finset.card_image_of_injective _ hgridVal_inj).symm
            rw [himg]
            have hsub : (Finset.univ.filter (fun x : Fin N =>
              Polynomial.eval (gridVal x) q = 0)).image gridVal ⊆
                q.roots.toFinset := by
              intro z hz
              rw [Finset.mem_image] at hz
              obtain ⟨x, hx, rfl⟩ := hz
              rw [Finset.mem_filter] at hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
              exact hx.2
            exact (Finset.card_le_card hsub).trans
              ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans hq_deg))
        _ = goodTail.card * d := by simp
    have hgood_le : goodTail.card ≤ N ^ m :=
      (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
    have hbad_le : badTail.card * N ≤ (D - d) * N ^ m := by
      cases m with
      | zero =>
        have hzero : badTail.card = 0 := by
          have : badTail = ∅ := by
            ext t'
            simp only [badTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h0'
            apply hlc_ne
            rw [MvPolynomial.eq_C_of_isEmpty lc] at h0' ⊢
            simpa using h0'
          rw [this]; simp
        rw [hzero]; simp
      | succ m' =>
        have hih := ih lc (D - d) N hlc_ne hlc_deg hN
        calc badTail.card * N ≤ ((D - d) * N ^ m') * N := Nat.mul_le_mul_right N hih
          _ = (D - d) * N ^ (m' + 1) := by ring
    calc _ ≤ badTail.card * N + goodTail.card * d := Nat.add_le_add hbad_bound hgood_bound
      _ ≤ (D - d) * N ^ m + N ^ m * d := Nat.add_le_add hbad_le (Nat.mul_le_mul_right d hgood_le)
      _ = D * N ^ m := by
          have : (D - d) * N ^ m + N ^ m * d = ((D - d) + d) * N ^ m := by ring
          rw [this, Nat.sub_add_cancel hd_le]

/-- Hankel-Vandermonde determinant equals squared product of eigenvalue gaps. -/
lemma hankel_det_eq_prod_sq {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (hH : H.IsHermitian) :
    (Matrix.of (fun a b : Fin r => (H ^ (a.val + b.val)).trace)).det =
      (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((hH.eigenvalues j : ℂ) - (hH.eigenvalues i : ℂ))) ^ 2 := by
  let U : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU_spec : H = U * Matrix.diagonal (fun j : Fin r => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    have hst := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hst
  have hpow : ∀ k : ℕ, H ^ k = U * Matrix.diagonal (fun j : Fin r =>
    ((hH.eigenvalues j : ℂ) ^ k)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h1 : Matrix.diagonal (fun _ : Fin r => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [h1, Matrix.mul_one]
      exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
    | succ k ih =>
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ k) * Uᴴ * H
          = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ k) * Uᴴ *
            (U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ) := by
              congr 1
        _ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ k) * (Uᴴ * U) *
            Matrix.diagonal (fun j =>
              (hH.eigenvalues j : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ k) *
            Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))) * Uᴴ := by
            rw [show Uᴴ * U = 1 from Unitary.coe_star_mul_self hH.eigenvectorUnitary,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hfn : (fun j : Fin r => (hH.eigenvalues j : ℂ) ^ k * (hH.eigenvalues j : ℂ)) =
                (fun j : Fin r => (hH.eigenvalues j : ℂ) ^ (k + 1)) := by
              funext j; rw [pow_succ]
            rw [hfn]
  have htr : ∀ k : ℕ, (H ^ k).trace = ∑ j : Fin r, (hH.eigenvalues j : ℂ) ^ k := by
    intro k
    rw [hpow k, Matrix.trace_mul_cycle,
      show Uᴴ * U = 1 from Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul,
      Matrix.trace_diagonal]
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde (fun j : Fin r => (hH.eigenvalues j : ℂ))
  have hmat : Matrix.of (fun a b : Fin r => (H ^ (a.val + b.val)).trace) = Vᵀ * V := by
    ext a b
    simp only [Matrix.of_apply, htr, Matrix.mul_apply, Matrix.transpose_apply, V,
      Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_vandermonde]

/-- Total degree of the Hankel-Vandermonde polynomial is at most `r * (r - 1)`. -/
noncomputable def hankelPoly {r m : ℕ} (F : Fin m → Matrix (Fin r) (Fin r) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℂ) :=
    ∑ i : Fin m, (MvPolynomial.X (R := ℂ) i) • (F i).map MvPolynomial.C
  (Matrix.of (fun a b : Fin r => (M ^ (a.val + b.val)).trace)).det

lemma eval_hankelPoly {r m : ℕ} (F : Fin m → Matrix (Fin r) (Fin r) ℂ) (t : Fin m → ℂ) :
    MvPolynomial.eval t (hankelPoly F) =
      (Matrix.of (fun a b : Fin r => ((∑ i : Fin m, t i • F i) ^ (a.val + b.val)).trace)).det := by
  unfold hankelPoly
  let ev : MvPolynomial (Fin m) ℂ →+* ℂ := MvPolynomial.eval t
  change ev _ = _
  rw [RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.trace, Matrix.diag]
  rw [map_sum]
  have hmap_pow : ∀ (k : ℕ) (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℂ)),
      (A ^ k).map ev = (A.map ev) ^ k := fun k A => by
    induction k with
    | zero =>
      ext i j; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_M : (∑ i : Fin m, (MvPolynomial.X (R := ℂ) i) • (F i).map MvPolynomial.C).map ev =
      ∑ i : Fin m, t i • F i := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      ev, MvPolynomial.eval_X, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congr_fun (congr_fun (hmap_pow (a.val + b.val)
    (∑ i : Fin m, (MvPolynomial.X (R := ℂ) i) • (F i).map MvPolynomial.C)) j) j
  simpa [hmap_M] using this

lemma totalDegree_hankelPoly_le {r m : ℕ} (F : Fin m → Matrix (Fin r) (Fin r) ℂ) :
    (hankelPoly F).totalDegree ≤ r * (r - 1) := by
  unfold hankelPoly
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℂ) :=
    ∑ i : Fin m, (MvPolynomial.X (R := ℂ) i) • (F i).map MvPolynomial.C
  have hM_deg : ∀ a b : Fin r, (M a b).totalDegree ≤ 1 := by
    intro a b
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
  have hpow_deg : ∀ (k : ℕ) (a b : Fin r), ((M ^ k) a b).totalDegree ≤ k := by
    intro k
    induction k with
    | zero =>
      intro a b; simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
      have h1 := MvPolynomial.totalDegree_mul ((M ^ k) a c) (M c b)
      have h2 := ih a c
      have h3 := hM_deg c b
      omega
  have htr_deg : ∀ (a b : Fin r), ((M ^ (a.val + b.val)).trace).totalDegree ≤ a.val + b.val := by
    intro a b
    simp only [Matrix.trace, Matrix.diag]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hpow_deg _ j j)
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ a : Fin r, (M ^ ((σ a).val + a.val)).trace).totalDegree ≤
      (∏ a : Fin r, (M ^ ((σ a).val + a.val)).trace).totalDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h => rw [h, one_smul]
    | inr h => rw [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]
  refine hsmul.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a : Fin r, ((M ^ ((σ a).val + a.val)).trace).totalDegree
      ≤ ∑ a : Fin r, ((σ a).val + a.val) := Finset.sum_le_sum fun a _ => htr_deg (σ a) a
    _ = (∑ a : Fin r, (σ a).val) + ∑ a : Fin r, a.val := Finset.sum_add_distrib
    _ = 2 * ∑ a : Fin r, a.val := by
        rw [Equiv.sum_comp σ (fun a : Fin r => a.val), two_mul]
    _ = r * (r - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => k) r]
        have := Finset.sum_range_id_mul_two r
        omega

/-- 2-plane unitary rotation acting on coordinates `(j, k)`. -/
def rot2 {r : ℕ} (j k : Fin r) (c s : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b =>
    if a = j ∧ b = j then c
    else if a = j ∧ b = k then -star s
    else if a = k ∧ b = j then s
    else if a = k ∧ b = k then star c
    else if a = b then 1 else 0

lemma rot2_unitary {r : ℕ} (j k : Fin r) (hjk : j ≠ k) (c s : ℂ)
    (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    (rot2 j k c s)ᴴ * rot2 j k c s = 1 := by
  have hcsC : star c * c + star s * s = 1 := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]; exact_mod_cast hcs
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Fin r, (rot2 j k c s)ᴴ a x * rot2 j k c s x b =
      star (rot2 j k c s x a) * rot2 j k c s x b := fun x => by
    rw [Matrix.conjTranspose_apply]
  simp_rw [hterm]
  by_cases ha : a = j ∨ a = k
  · rcases ha with rfl | rfl
    · rw [Finset.sum_eq_add a k hjk (fun x _ ⟨hxa, hxk⟩ =>
      by simp [rot2, hxa, hxk]) (by simp) (by simp)]
      by_cases hb : b = a
      · subst hb; simp only [rot2, Matrix.of_apply, hjk, hjk.symm, and_self, false_and, ↓reduceIte]
        exact hcsC
      · by_cases hbk : b = k
        · subst hbk; simp [rot2, hjk, hjk.symm]; ring
        · simp [rot2, hjk, hjk.symm, hb, hbk, Ne.symm hb, Ne.symm hbk]
    · rw [Finset.sum_eq_add j a hjk (fun x _ ⟨hxj, hxa⟩ =>
      by simp [rot2, hxj, hxa]) (by simp) (by simp)]
      by_cases hb : b = a
      · subst hb; simp only [rot2, Matrix.of_apply, hjk.symm, and_self, and_false, false_and,
          ↓reduceIte, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        linear_combination hcsC
      · by_cases hbj : b = j
        · subst hbj; simp [rot2, hjk, hjk.symm]; ring
        · simp [rot2, hjk, hjk.symm, hb, hbj, Ne.symm hb, Ne.symm hbj]
  · push Not at ha
    rw [Finset.sum_eq_single a (fun x _ hxa => by simp [rot2, ha.1, ha.2, hxa]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp [rot2, ha.1, ha.2]
    · simp [rot2, ha.1, ha.2, hab]

lemma rot2_diag_diff {r : ℕ} (j k : Fin r) (hjk : j ≠ k) (c s : ℂ)
    (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    let D0 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a : Fin r => ((a.val + 1 : ℕ) : ℂ))
    ∀ a b : Fin r, (D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) a b =
      if a = j ∧ b = j then -(((k.val : ℝ) - (j.val : ℝ)) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ)
      else if a = k ∧ b = k then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ)
      else if a = j ∧ b = k then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * (c * star s)
      else if a = k ∧ b = j then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * (s * star c)
      else 0 := by
  intro D0 a b
  have hcsC' : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq s
  have hcsC'' : c * star c = 1 - ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_star_self_eq_norm_sq]
    have hsum : ((‖c‖ ^ 2 : ℝ) : ℂ) + ((‖s‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hcs
    linear_combination hsum
  have hprod : (rot2 j k c s * D0 * (rot2 j k c s)ᴴ) a b =
      ∑ y : Fin r, rot2 j k c s a y * ((y.val + 1 : ℕ) : ℂ) * star (rot2 j k c s b y) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D0, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [Matrix.sub_apply, hprod]
  by_cases ha : a = j ∨ a = k
  · rcases ha with rfl | rfl
    · rw [Finset.sum_eq_add a k hjk (fun y _ ⟨hya, hyk⟩ =>
      by simp [rot2, hya, hyk, Ne.symm hya]) (by simp) (by simp)]
      by_cases hb : b = a
      · subst hb
        simp only [D0, Matrix.diagonal_apply_eq, rot2, Matrix.of_apply, hjk.symm,
          and_self, and_false, ↓reduceIte, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        have h1 : c * ((b.val + 1 : ℕ) : ℂ) * star c = ((b.val + 1 : ℕ) : ℂ) * (c * star c) :=
          by ring
        have h2 : star s * ((k.val + 1 : ℕ) : ℂ) * s = ((k.val + 1 : ℕ) : ℂ) * (star s * s) :=
          by ring
        rw [h1, h2, hcsC'', hcsC']; push_cast; ring
      · by_cases hbk : b = k
        · subst hbk
          simp only [D0, Matrix.diagonal_apply_ne _ hjk, rot2, Matrix.of_apply, hjk, hjk.symm,
            and_self, and_false, false_and, ↓reduceIte, star_star, neg_mul]
          push_cast; ring
        · simp [D0, rot2, hjk, hjk.symm, hb, hbk, Ne.symm hb]
    · rw [Finset.sum_eq_add j a hjk (fun y _ ⟨hyj, hya⟩ =>
      by simp [rot2, hyj, hya, Ne.symm hya]) (by simp) (by simp)]
      by_cases hb : b = a
      · subst hb
        simp only [D0, Matrix.diagonal_apply_eq, rot2, Matrix.of_apply, hjk, hjk.symm,
          and_self, and_false, false_and, ↓reduceIte, star_star]
        have h1 : s * ((j.val + 1 : ℕ) : ℂ) * star s =
          ((j.val + 1 : ℕ) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_right_comm, mul_star_self_eq_norm_sq, mul_comm]
        have h2 : star c * ((b.val + 1 : ℕ) : ℂ) * c = ((b.val + 1 : ℕ) : ℂ) * (c * star c) :=
          by ring
        rw [h1, h2, hcsC'']; push_cast; ring
      · by_cases hbj : b = j
        · subst hbj
          simp only [D0, Matrix.diagonal_apply_ne _ hjk.symm, rot2, Matrix.of_apply, hjk, hjk.symm,
            and_self, and_false, false_and, ↓reduceIte, star_neg, star_star, mul_neg]
          push_cast; ring
        · simp [D0, rot2, hjk, hjk.symm, hb, hbj, Ne.symm hb]
  · push Not at ha
    rw [Finset.sum_eq_single a (fun y _ hya => by simp [rot2, ha.1, ha.2, Ne.symm hya]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp [D0, rot2, ha.1, ha.2]
    · simp [D0, rot2, ha.1, ha.2, hab, Ne.symm hab]

/-- Simple-spectrum matrix exists in the real span of a separating family of Hermitian matrices. -/
lemma exists_simple_spectrum_in_span {r m : ℕ} (_hr : 2 ≤ r)
    (F : Fin m → Matrix (Fin r) (Fin r) ℂ) (hF_herm : ∀ i, (F i).IsHermitian)
    (hsep : ∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R → ∃ i : Fin m,
      tracelessProj R (F i) ≠ 0) :
    ∃ t : Fin m → ℝ,
      let H := ∑ i : Fin m, (t i : ℂ) • F i
      ∃ hH : H.IsHermitian, Function.Injective hH.eigenvalues := by
  let S_U : Set (Matrix (Fin r) (Fin r) ℂ) := {U | Uᴴ * U = 1}
  have hSU_ne : S_U.Nonempty := ⟨1, by simp [S_U]⟩
  have hSU_closed : IsClosed S_U := by
    have hcont : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => Uᴴ * U) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      have h1 : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U k i) :=
        (continuous_apply i).comp (continuous_apply k)
      have h2 : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U k j) :=
        (continuous_apply j).comp (continuous_apply k)
      exact (continuous_star.comp h1).mul h2
    exact isClosed_eq hcont continuous_const
  let boxM : Set (Matrix (Fin r) (Fin r) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hboxM_compact : IsCompact boxM :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hSU_sub : S_U ⊆ boxM := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag := congr_fun (congr_fun hU j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hsum : ∑ k : Fin r, ‖U k j‖ ^ 2 = 1 := by
      have hre := congr_arg Complex.re hdiag
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => ‖U k j‖ ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (U i j)]
  have hSU_compact : IsCompact S_U :=
    hboxM_compact.of_isClosed_subset hSU_closed hSU_sub
  let D0 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun j : Fin r => ((j.val + 1 : ℕ) : ℂ))
  let M_of : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ := fun U => U * D0 * Uᴴ
  let obj : Matrix (Fin r) (Fin r) ℂ → ℝ := fun U =>
    ∑ i : Fin m, ((M_of U * F i).trace.re) ^ 2
  have hcont_M : Continuous M_of := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [M_of, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    have h2 : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U j k) :=
      (continuous_apply k).comp (continuous_apply j)
    refine (continuous_finsetSum _ fun l _ => ?_).mul (continuous_star.comp h2)
    have h1 : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U i l) :=
      (continuous_apply l).comp (continuous_apply i)
    exact h1.mul continuous_const
  have hcont_obj : Continuous obj := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.pow ?_ 2
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    have hMab : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => M_of U a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hcont_M)
    exact hMab.mul continuous_const
  obtain ⟨U0, hU0_mem, hU0_max⟩ := hSU_compact.exists_isMaxOn hSU_ne hcont_obj.continuousOn
  let M0 := M_of U0
  let t : Fin m → ℝ := fun i => (M0 * F i).trace.re
  let H : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin m, (t i : ℂ) • F i
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    simp only [H, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => by rw [(hF_herm i).eq]
  have hU0_mul_star : U0 * U0ᴴ = 1 := mul_eq_one_comm.mp hU0_mem
  have hmax_ineq : ∀ U ∈ S_U,
      ∑ i : Fin m, (((M_of U - M0) * F i).trace.re) ^ 2 ≤ 2 * (((M0 - M_of U) * H).trace.re) := by
    intro U hU
    have hle : obj U ≤ obj U0 := hU0_max hU
    have hexp : obj U - obj U0 =
        ∑ i : Fin m, (((M_of U - M0) * F i).trace.re) ^ 2 +
        2 * ∑ i : Fin m, t i * (((M_of U - M0) * F i).trace.re) := by
      dsimp only [obj, t, M0]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : ((M_of U - M_of U0) * F i).trace.re =
          (M_of U * F i).trace.re - (M_of U0 * F i).trace.re := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      rw [hsub]; ring
    have hH_tr : (((M0 - M_of U) * H).trace.re) =
        - ∑ i : Fin m, t i * (((M_of U - M0) * F i).trace.re) := by
      dsimp only [H]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have : ((M0 - M_of U) * F i).trace.re = - (((M_of U - M0) * F i).trace.re) := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
          Complex.sub_re]; ring
      rw [this]; ring
    linarith
  have hdiff_formula : ∀ (j k : Fin r) (hjk : j < k) (c s : ℂ) (_hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1)
      (A : Matrix (Fin r) (Fin r) ℂ) (_hA : A.IsHermitian),
      let A' := U0ᴴ * A * U0
      (((M0 - M_of (U0 * rot2 j k c s)) * A).trace.re) =
        ((k.val : ℝ) - (j.val : ℝ)) *
          (‖s‖ ^ 2 * ((A' k k).re - (A' j j).re) + 2 * (c * star s * A' k j).re) := by
    intro j k hjk c s hcs A hA A'
    have hne : j ≠ k := ne_of_lt hjk
    have htr1 : ((M0 - M_of (U0 * rot2 j k c s)) * A).trace =
        ((D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) * A').trace := by
      have hM : M0 - M_of (U0 * rot2 j k c s) =
        U0 * (D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) * U0ᴴ := by
        dsimp only [M0, M_of]
        rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      rw [hM]
      calc (U0 * (D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) * U0ᴴ * A).trace
          = (U0ᴴ * A * (U0 * (D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ))).trace := by
            rw [Matrix.mul_assoc _ U0ᴴ A, Matrix.trace_mul_comm]
        _ = ((D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) * (U0ᴴ * A * U0)).trace := by
            rw [← Matrix.mul_assoc (U0ᴴ * A), Matrix.trace_mul_comm]
    rw [htr1]
    have hWDW := rot2_diag_diff j k hne c s hcs
    have htr_eval : ((D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) * A').trace =
        (((k.val : ℝ) - (j.val : ℝ)) : ℂ) *
          (((‖s‖ ^ 2 : ℝ) : ℂ) * (A' k k - A' j j) + c * star s * A' k j + s * star c * A' j k) :=
            by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hsub : ∀ x y : Fin r,
          (D0 - rot2 j k c s * D0 * (rot2 j k c s)ᴴ) x y =
          if x = j ∧ y = j then -(((k.val : ℝ) - (j.val : ℝ)) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ)
          else if x = k ∧ y = k then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ)
          else if x = j ∧ y = k then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * (c * star s)
          else if x = k ∧ y = j then (((k.val : ℝ) - (j.val : ℝ)) : ℂ) * (s * star c)
          else 0 := hWDW
      simp_rw [hsub]
      rw [Finset.sum_eq_add j k hne (fun x _ ⟨hxj, hxk⟩ => Finset.sum_eq_zero fun y _ =>
        by simp [hxj, hxk]) (by simp) (by simp)]
      rw [Finset.sum_eq_add j k hne (fun y _ ⟨hyj, hyk⟩ => by simp [hyj, hyk]) (by simp) (by simp)]
      rw [Finset.sum_eq_add j k hne (fun y _ ⟨hyj, hyk⟩ => by simp [hyj, hyk]) (by simp) (by simp)]
      simp [hne, hne.symm]; ring
    rw [htr_eval, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
    congr 1
    have hA'_herm : A'.IsHermitian := by
      change (U0ᴴ * A * U0)ᴴ = U0ᴴ * A * U0
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
        Matrix.mul_assoc]
    have hconj_kj : A' j k = star (A' k j) := by
      have := congr_fun (congr_fun hA'_herm.eq j) k
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hre_pair : (s * star c * A' j k).re = (c * star s * A' k j).re := by
      rw [hconj_kj]
      have : s * star c * star (A' k j) = star (c * star s * A' k j) := by
        simp only [star_mul', star_star]; ring
      rw [this, Complex.star_def, Complex.conj_re]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, hre_pair]; ring
  let H' : Matrix (Fin r) (Fin r) ℂ := U0ᴴ * H * U0
  have hH'_herm : H'.IsHermitian := by
    change (U0ᴴ * H * U0)ᴴ = U0ᴴ * H * U0
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_herm.eq,
      Matrix.mul_assoc]
  have hH'_nonneg : ∀ (j k : Fin r), j < k → ∀ (c s : ℂ), ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 →
      0 ≤ ‖s‖ ^ 2 * ((H' k k).re - (H' j j).re) + 2 * (c * star s * H' k j).re := by
    intro j k hjk c s hcs
    have hU_mem : U0 * rot2 j k c s ∈ S_U := by
      change (U0 * rot2 j k c s)ᴴ * (U0 * rot2 j k c s) = 1
      calc (U0 * rot2 j k c s)ᴴ * (U0 * rot2 j k c s)
          = (rot2 j k c s)ᴴ * (U0ᴴ * U0) * rot2 j k c s := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU0_mem, Matrix.mul_one, rot2_unitary j k (ne_of_lt hjk) c s hcs]
    have hle := hmax_ineq (U0 * rot2 j k c s) hU_mem
    have hnn : (0 : ℝ) ≤ ∑ i : Fin m, (((M_of (U0 * rot2 j k c s) - M0) * F i).trace.re) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : (0 : ℝ) ≤ (((M0 - M_of (U0 * rot2 j k c s)) * H).trace.re) := by linarith
    rw [hdiff_formula j k hjk c s hcs H hH_herm] at hpos
    have hkj : (0 : ℝ) < (k.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (k.val : ℝ) := Nat.cast_lt.mpr hjk
      linarith
    nlinarith
  have hH'_diag_ord : ∀ (j k : Fin r), j < k → (H' j j).re ≤ (H' k k).re := by
    intro j k hjk
    have := hH'_nonneg j k hjk 0 1 (by norm_num)
    simp at this; linarith
  have hH'_off_zero : ∀ (j k : Fin r), j < k → H' k j = 0 := by
    intro j k hjk
    by_contra hne
    have hnorm_pos : 0 < ‖H' k j‖ := norm_pos_iff.mpr hne
    let d_val : ℝ := (H' k k).re - (H' j j).re
    let ε : ℝ := min (1 / 2) (‖H' k j‖ / (d_val + 1 + ‖H' k j‖))
    have hd_nn : 0 ≤ d_val := by linarith [hH'_diag_ord j k hjk]
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hnorm_pos (by linarith))
    have hε_le : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le2 : ε ≤ ‖H' k j‖ / (d_val + 1 + ‖H' k j‖) := min_le_right _ _
    let u : ℂ := - (H' k j) / (‖H' k j‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self hnorm_pos.ne']
    let c : ℂ := (Real.sqrt (1 - ε ^ 2) : ℂ)
    let s : ℂ := (ε : ℂ) * u
    have hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
      have h1e : 0 ≤ 1 - ε ^ 2 := by nlinarith
      simp only [c, s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hε_pos.le, hu_norm, mul_one, Real.sq_sqrt h1e]
      ring
    have hge := hH'_nonneg j k hjk c s hcs
    have hs_norm : ‖s‖ = ε := by
      simp [s, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, hu_norm]
    have hcross : (c * star s * H' k j).re = - (Real.sqrt (1 - ε ^ 2) * ε * ‖H' k j‖) := by
      have hprod : star u * H' k j = - ((‖H' k j‖ : ℝ) : ℂ) := by
        simp only [u, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
        have h1 : (starRingEnd ℂ) (H' k j) * H' k j = ((‖H' k j‖ ^ 2 : ℝ) : ℂ) := by
          simpa [Complex.star_def] using star_mul_self_eq_norm_sq (H' k j)
        field_simp [hnorm_pos.ne']
        rw [h1]; push_cast; ring
      have : c * star s * H' k j = ((Real.sqrt (1 - ε ^ 2) * ε : ℝ) : ℂ) * (star u * H' k j) := by
        simp only [c, s, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [this, hprod, mul_neg, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hs_norm, hcross] at hge
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - ε ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hεd : ε * d_val < ‖H' k j‖ := by
      have h1 : ε * (d_val + 1 + ‖H' k j‖) ≤ ‖H' k j‖ := by
        calc ε * (d_val + 1 + ‖H' k j‖) ≤
          (‖H' k j‖ / (d_val + 1 + ‖H' k j‖)) * (d_val + 1 + ‖H' k j‖) :=
              mul_le_mul_of_nonneg_right hε_le2 (by linarith)
          _ = ‖H' k j‖ := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hε2d : ε ^ 2 * d_val < ε * ‖H' k j‖ := by
      have := mul_lt_mul_of_pos_left hεd hε_pos
      linarith [show ε * (ε * d_val) = ε ^ 2 * d_val by ring]
    have h2sq : ε * ‖H' k j‖ ≤ 2 * (Real.sqrt (1 - ε ^ 2) * ε * ‖H' k j‖) := by
      nlinarith [mul_pos hε_pos hnorm_pos]
    dsimp only [d_val] at hε2d
    linarith
  have hH'_strict : ∀ (j k : Fin r), j < k → (H' j j).re < (H' k k).re := by
    intro j k hjk
    by_contra hnot
    have heq : (H' k k).re = (H' j j).re := le_antisymm (not_lt.mp hnot) (hH'_diag_ord j k hjk)
    have hzero_all : ∀ (c s : ℂ), ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 → ∀ i : Fin m,
        let F' := U0ᴴ * F i * U0
        ‖s‖ ^ 2 * ((F' k k).re - (F' j j).re) + 2 * (c * star s * F' k j).re = 0 := by
      intro c s hcs i F'
      have hU_mem : U0 * rot2 j k c s ∈ S_U := by
        change (U0 * rot2 j k c s)ᴴ * (U0 * rot2 j k c s) = 1
        calc (U0 * rot2 j k c s)ᴴ * (U0 * rot2 j k c s)
            = (rot2 j k c s)ᴴ * (U0ᴴ * U0) * rot2 j k c s := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU0_mem, Matrix.mul_one, rot2_unitary j k (ne_of_lt hjk) c s hcs]
      have hle := hmax_ineq (U0 * rot2 j k c s) hU_mem
      have hH_zero : (((M0 - M_of (U0 * rot2 j k c s)) * H).trace.re) = 0 := by
        rw [hdiff_formula j k hjk c s hcs H hH_herm]
        change ((k.val : ℝ) - (j.val : ℝ)) * (‖s‖ ^ 2 * ((H' k k).re - (H' j j).re) +
          2 * (c * star s * H' k j).re) = 0
        rw [heq, sub_self, mul_zero, hH'_off_zero j k hjk, mul_zero, Complex.zero_re, mul_zero,
          add_zero, mul_zero]
      rw [hH_zero, mul_zero] at hle
      have hterm : (((M_of (U0 * rot2 j k c s) - M0) * F i).trace.re) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (f := fun l => (((M_of (U0 * rot2 j k c s) - M0) * F l).trace.re) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hle
      have htr0 : (((M0 - M_of (U0 * rot2 j k c s)) * F i).trace.re) = 0 := by
        have hsq0 : (((M_of (U0 * rot2 j k c s) - M0) * F i).trace.re) = 0 := by nlinarith
        have hneg : ((M0 - M_of (U0 * rot2 j k c s)) * F i).trace.re =
            - (((M_of (U0 * rot2 j k c s) - M0) * F i).trace.re) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
            Complex.sub_re]; ring
        linarith
      rw [hdiff_formula j k hjk c s hcs (F i) (hF_herm i)] at htr0
      have hkj : ((k.val : ℝ) - (j.val : ℝ)) ≠ 0 := by
        have : (j.val : ℝ) < (k.val : ℝ) := Nat.cast_lt.mpr hjk
        linarith
      exact (mul_eq_zero.mp htr0).resolve_left hkj
    -- Build rank-2 projection `R = U0 * (E_jj + E_kk) * U0ᴴ` and contradict `hsep`.
    let P2 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a : Fin r =>
      if a = j ∨ a = k then (1 : ℂ) else 0)
    let R : Matrix (Fin r) (Fin r) ℂ := U0 * P2 * U0ᴴ
    have hP2_herm : P2.IsHermitian := by
      ext a b; simp only [P2, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; split_ifs <;> simp
      · simp [hab, Ne.symm hab]
    have hP2_idem : P2 * P2 = P2 := by
      unfold P2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext a; split_ifs <;> simp
    have hR_proj : IsRankTwoProj R := by
      refine ⟨?_, ?_, ?_⟩
      · change (U0 * P2 * U0ᴴ)ᴴ = U0 * P2 * U0ᴴ
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP2_herm.eq,
          Matrix.mul_assoc]
      · calc U0 * P2 * U0ᴴ * (U0 * P2 * U0ᴴ)
            = U0 * P2 * (U0ᴴ * U0) * P2 * U0ᴴ := by simp only [Matrix.mul_assoc]
          _ = U0 * (P2 * P2) * U0ᴴ := by rw [hU0_mem, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U0 * P2 * U0ᴴ := by rw [hP2_idem]
      · rw [Matrix.trace_mul_cycle, hU0_mem, Matrix.one_mul, Matrix.trace_diagonal]
        rw [Finset.sum_eq_add j k (ne_of_lt hjk) (fun x _ ⟨hxj, hxk⟩ =>
          by simp [hxj, hxk]) (by simp) (by simp)]
        simp; norm_num
    obtain ⟨i0, hi0⟩ := hsep R hR_proj
    apply hi0
    let F' := U0ᴴ * F i0 * U0
    have hF'_herm : F'.IsHermitian := by
      change (U0ᴴ * F i0 * U0)ᴴ = U0ᴴ * F i0 * U0
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hF_herm i0).eq,
        Matrix.mul_assoc]
    have hdiag_eq : (F' k k).re = (F' j j).re := by
      have h := hzero_all 0 1 (by norm_num) i0
      simp at h; linarith
    have hdiag_im : ∀ (M : Matrix (Fin r) (Fin r) ℂ), M.IsHermitian → ∀ a : Fin r,
      (M a a).im = 0 := by
      intro M hM a
      have h := congr_arg Complex.im (congr_fun (congr_fun hM.eq a) a)
      simp [Matrix.conjTranspose_apply] at h; linarith
    have hdiag_eqC : F' k k = F' j j := by
      apply Complex.ext hdiag_eq
      rw [hdiag_im F' hF'_herm k, hdiag_im F' hF'_herm j]
    have hcs_half : ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 + ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 =
      1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
    have hcs_halfI : ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 +
      ‖((Real.sqrt (1 / 2) : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
    have hre_kj : (F' k j).re = 0 := by
      have h := hzero_all (Real.sqrt (1 / 2) : ℝ) (Real.sqrt (1 / 2) : ℝ) hcs_half i0
      change ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 * ((F' k k).re - (F' j j).re) +
        2 * (((Real.sqrt (1 / 2) : ℝ) : ℂ) * star ((Real.sqrt (1 / 2) : ℝ) : ℂ) * F' k j).re =
          0 at h
      rw [hdiag_eq, sub_self, mul_zero, zero_add] at h
      have hsq : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * star ((Real.sqrt (1 / 2) : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [hsq, Complex.re_ofReal_mul] at h; linarith
    have him_kj : (F' k j).im = 0 := by
      have h := hzero_all (Real.sqrt (1 / 2) : ℝ) ((Real.sqrt (1 / 2) : ℝ) * Complex.I) hcs_halfI i0
      change ‖((Real.sqrt (1 / 2) : ℝ) : ℂ) * Complex.I‖ ^ 2 * ((F' k k).re - (F' j j).re) +
        2 * (((Real.sqrt (1 / 2) : ℝ) : ℂ) * star (((Real.sqrt (1 / 2) : ℝ) : ℂ) * Complex.I) *
          F' k j).re = 0 at h
      rw [hdiag_eq, sub_self, mul_zero, zero_add] at h
      have hsq : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * star (((Real.sqrt (1 / 2) : ℝ) : ℂ) * Complex.I) =
          - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        have hs2 : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (((Real.sqrt (1 / 2) : ℝ) : ℂ) * -Complex.I)
            = -(((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ)) * Complex.I :=
              by ring
          _ = -((1 / 2 : ℝ) : ℂ) * Complex.I := by rw [hs2]
      rw [hsq] at h
      have hreI : (-((1 / 2 : ℝ) : ℂ) * Complex.I * F' k j).re = (1 / 2 : ℝ) * (F' k j).im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hreI] at h; linarith
    have hkj0 : F' k j = 0 := Complex.ext hre_kj him_kj
    have hjk0 : F' j k = 0 := by
      have := congr_fun (congr_fun hF'_herm.eq j) k
      simp only [Matrix.conjTranspose_apply] at this
      rw [← this, hkj0, star_zero]
    -- Therefore `P2 * F' * P2 = (F' j j) • P2`, so `R * F i0 * R = (F' j j) • R`, hence
    -- `tracelessProj R (F i0) = 0`.
    have hP2F : P2 * F' * P2 = (F' j j) • P2 := by
      ext a b
      simp only [P2, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases ha : a = j ∨ a = k <;> by_cases hb : b = j ∨ b = k
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp [ne_of_lt hjk, hjk0]
        · simp [(ne_of_lt hjk).symm, hkj0]
        · simp [hdiag_eqC]
      · simp [ha, hb]; intro hab; subst hab; exact absurd ha hb
      · simp [ha, hb]
      · simp [ha, hb]
    have hRFR : R * F i0 * R = (F' j j) • R := by
      calc R * F i0 * R
          = U0 * (P2 * (U0ᴴ * F i0 * U0) * P2) * U0ᴴ := by
            dsimp only [R]; simp only [Matrix.mul_assoc]
        _ = U0 * ((F' j j) • P2) * U0ᴴ := by rw [hP2F]
        _ = (F' j j) • R := by simp [R]
    unfold tracelessProj
    rw [hRFR, Matrix.trace_smul, smul_eq_mul, hR_proj.2.2]
    have : (1 / 2 : ℂ) * (F' j j * 2) = F' j j := by ring
    rw [this, sub_self]
  -- Now `H = U0 * diag(h) * U0ᴴ` with strictly increasing real diagonal entries `h`, so
  -- `hH_herm.eigenvalues` is injective!
  refine ⟨t, hH_herm, ?_⟩
  have hH'_diag : H' = Matrix.diagonal (fun a : Fin r => ((H' a a).re : ℂ)) := by
    ext a b
    rw [Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      have him : (H' a a).im = 0 := by
        have h := congr_arg Complex.im (congr_fun (congr_fun hH'_herm.eq a) a)
        simp [Matrix.conjTranspose_apply] at h; linarith
      exact Complex.ext rfl him
    · rw [ite_eq_right hab]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have := congr_fun (congr_fun hH'_herm.eq a) b
        simp only [Matrix.conjTranspose_apply] at this
        rw [← this, hH'_off_zero a b hlt, star_zero]
      · exact hH'_off_zero b a hgt
  have hH_eq : H = U0 * Matrix.diagonal (fun a : Fin r => ((H' a a).re : ℂ)) * U0ᴴ := by
    calc H = (U0 * U0ᴴ) * H * (U0 * U0ᴴ) := by rw [hU0_mul_star, Matrix.one_mul, Matrix.mul_one]
      _ = U0 * H' * U0ᴴ := by dsimp only [H']; simp only [Matrix.mul_assoc]
      _ = U0 * Matrix.diagonal (fun a : Fin r => ((H' a a).re : ℂ)) * U0ᴴ := by
          conv_lhs => rw [hH'_diag]
  have htr_eq : ∀ k : ℕ, (H ^ k).trace = ∑ a : Fin r, ((H' a a).re : ℂ) ^ k := by
    intro k
    have hpow : H ^ k = U0 * Matrix.diagonal (fun a : Fin r => ((H' a a).re : ℂ) ^ k) * U0ᴴ := by
      induction k with
      | zero =>
        simp only [pow_zero]; rw [Matrix.diagonal_one, Matrix.mul_one, hU0_mul_star]
      | succ k ih =>
        rw [pow_succ, ih, hH_eq]
        calc U0 * Matrix.diagonal (fun a => ((H' a a).re : ℂ) ^ k) * U0ᴴ *
              (U0 * Matrix.diagonal (fun a => ((H' a a).re : ℂ)) * U0ᴴ)
            = U0 * Matrix.diagonal (fun a => ((H' a a).re : ℂ) ^ k) * (U0ᴴ * U0) *
              Matrix.diagonal (fun a => ((H' a a).re : ℂ)) * U0ᴴ := by simp only [Matrix.mul_assoc]
          _ = U0 * (Matrix.diagonal (fun a => ((H' a a).re : ℂ) ^ k) *
              Matrix.diagonal (fun a => ((H' a a).re : ℂ))) * U0ᴴ := by
              rw [hU0_mem, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfn : (fun a : Fin r => ((H' a a).re : ℂ) ^ k * ((H' a a).re : ℂ)) =
                  (fun a : Fin r => ((H' a a).re : ℂ) ^ (k + 1)) := by
                funext a; rw [pow_succ]
              rw [hfn]
    rw [hpow, Matrix.trace_mul_cycle, hU0_mem, Matrix.one_mul, Matrix.trace_diagonal]
  have hdet_ne : (Matrix.of (fun a b : Fin r => (H ^ (a.val + b.val)).trace)).det ≠ 0 := by
    let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde (fun a : Fin r => ((H' a a).re : ℂ))
    have hmat : Matrix.of (fun a b : Fin r => (H ^ (a.val + b.val)).trace) = Vᵀ * V := by
      ext a b
      simp only [Matrix.of_apply, htr_eq, Matrix.mul_apply, Matrix.transpose_apply, V,
        Matrix.vandermonde_apply]
      refine Finset.sum_congr rfl fun c _ => by rw [pow_add]
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_vandermonde]
    refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun b hb => ?_)
    rw [Finset.mem_Ioi] at hb
    intro h0
    have h1 : (H' b b).re = (H' a a).re := by
      have := sub_eq_zero.mp h0
      exact Complex.ofReal_inj.mp this
    exact (ne_of_lt (hH'_strict a b hb)) h1.symm
  rw [hankel_det_eq_prod_sq H hH_herm] at hdet_ne
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply hdet_ne
    have hzero : ∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
        ((hH_herm.eigenvalues j : ℂ) - (hH_herm.eigenvalues i : ℂ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
      rw [hab, sub_self]
    rw [hzero, zero_pow (by norm_num)]
  · apply hdet_ne
    have hzero : ∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
        ((hH_herm.eigenvalues j : ℂ) - (hH_herm.eigenvalues i : ℂ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
      rw [hab, sub_self]
    rw [hzero, zero_pow (by norm_num)]


/- ### 5.2 Sherman-Morrison Potential Step (Lemma 4.2 Core) -/

lemma cfc_hermitian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.cfc f =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def]

lemma isHermitian_cfc_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [cfc_hermitian_eq]
  change ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma sm_cfc_mul_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  rw [cfc_hermitian_eq hA f, cfc_hermitian_eq hA g, cfc_hermitian_eq hA (fun x => f x * g x)]
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i =>
          (g (hA.eigenvalues i) : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * Uᴴ := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; push_cast; rfl

lemma cfc_id_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.cfc id = A := by
  rw [cfc_hermitian_eq]
  have hst := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def] using hst.symm

lemma cfc_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = 1 := by
  rw [cfc_hermitian_eq]
  have h1 : Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) = 1 := by
    simp [Matrix.diagonal_one]
  rw [h1, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma cfc_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i : ι, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_hermitian_eq, Matrix.trace_mul_cycle]
  have hUU : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]

lemma quad_cfc_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : ι → ℂ) :
    dotProduct (star v) (hA.cfc f *ᵥ v) =
      ∑ i : ι, ((f (hA.eigenvalues i) : ℝ) : ℂ) *
        ((‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let w : ι → ℂ := Uᴴ *ᵥ v
  rw [cfc_hermitian_eq]
  have h1 : (U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) := by
    simp only [w, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec]
  have h2 : star v ᵥ* U = star w := by
    ext i
    simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq (w i)
  calc star (w i) * ((f (hA.eigenvalues i) : ℂ) * w i)
      = (f (hA.eigenvalues i) : ℂ) * (star (w i) * w i) := by ring
    _ = (f (hA.eigenvalues i) : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]

lemma norm_sq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (v : ι → ℂ) :
    ∑ i : ι, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  have hC : ((∑ i : ι, ‖(Uᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    have hL : dotProduct (star (Uᴴ *ᵥ v)) (Uᴴ *ᵥ v) = ((∑ i : ι, ‖(Uᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_norm_sq _
    have hR : dotProduct (star v) v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_norm_sq _
    rw [← hL, ← hR]
    have hstar : star (Uᴴ *ᵥ v) = star v ᵥ* U := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  exact Complex.ofReal_inj.mp hC

/-- Core Sherman-Morrison potential increment for Lemma 4.2. -/
lemma sherman_morrison_potential_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    (hT_psd : ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (T *ᵥ x)).re)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1)
    (v : ι → ℂ) (hv_norm : ∑ i : ι, ‖v i‖ ^ 2 ≤ 1) :
    let V : Matrix ι ι ℂ := Matrix.of (fun i j => v i * star (v j))
    let A : Matrix ι ι ℂ := T + (t : ℂ) • (1 : Matrix ι ι ℂ)
    let A' : Matrix ι ι ℂ := T + V + (t : ℂ) • (1 : Matrix ι ι ℂ)
    ∃ (hA : A.IsHermitian) (hA' : A'.IsHermitian),
      0 ≤ (Fintype.card ι : ℝ) - t * (hA.cfc (·⁻¹)).trace.re ∧
      (Fintype.card ι : ℝ) - t * (hA.cfc (·⁻¹)).trace.re ≤ (Fintype.card ι : ℝ) ∧
      0 ≤ t * ((hA.cfc (·⁻¹)).trace.re - (hA'.cfc (·⁻¹)).trace.re) ∧
      (∀ u : ι → ℂ, (dotProduct (star u) (A *ᵥ u)).re ≤ 2 * t →
        ‖dotProduct (star u) v‖ ^ 4 / 8 ≤
          t * ((hA.cfc (·⁻¹)).trace.re - (hA'.cfc (·⁻¹)).trace.re)) := by
  intro V A A'
  have hV_herm : V.IsHermitian := by
    ext i j; simp [V, Matrix.conjTranspose_apply, mul_comm]
  have hV_psd : ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (V *ᵥ x)).re := by
    intro x
    have hq : dotProduct (star x) (V *ᵥ x) = ((‖dotProduct (star v) x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, V, Matrix.of_apply, Pi.star_apply]
      have h1 : ∑ i : ι, star (x i) * ∑ j : ι, v i * star (v j) * x j =
          (∑ i : ι, star (x i) * v i) * (∑ j : ι, star (v j) * x j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have h2 : ∑ i : ι, star (x i) * v i = star (∑ j : ι, star (v j) * x j) := by
        simp only [star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2, star_mul_self_eq_norm_sq]
    rw [hq, Complex.ofReal_re]; exact sq_nonneg _
  have hA : A.IsHermitian := by
    change (T + (t : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = T + (t : ℂ) • 1
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hT.eq]
  have hA' : A'.IsHermitian := by
    change (T + V + (t : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = T + V + (t : ℂ) • 1
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hT.eq, hV_herm.eq]
  have hA_eig : ∀ i : ι, t ≤ hA.eigenvalues i := by
    intro i
    let e : ι → ℂ := (hA.eigenvectorBasis i).ofLp
    have he_norm : ∑ k : ι, ‖e k‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
      have h2 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [h2, one_pow] at h1; exact h1.symm
    have hAe : A *ᵥ e = (hA.eigenvalues i) • e := by
      simpa [e] using hA.mulVec_eigenvectorBasis i
    have hq1 : (dotProduct (star e) (A *ᵥ e)).re = hA.eigenvalues i := by
      rw [hAe]
      have : dotProduct (star e) ((hA.eigenvalues i) • e) =
          ((hA.eigenvalues i : ℝ) : ℂ) * ((∑ k : ι, ‖e k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.smul_apply, Complex.real_smul, Pi.star_apply, Complex.ofReal_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← star_mul_self_eq_norm_sq (e k)]; ring
      rw [this, he_norm]; simp
    have hq2 : (dotProduct (star e) (A *ᵥ e)).re =
        (dotProduct (star e) (T *ᵥ e)).re + t := by
      have : A *ᵥ e = T *ᵥ e + (t : ℂ) • e := by
        simp [A, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [this, dotProduct_add, Complex.add_re]
      congr 1
      have h3 : dotProduct (star e) ((t : ℂ) • e) = ((t : ℝ) : ℂ) * ((∑ k : ι,
        ‖e k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.ofReal_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← star_mul_self_eq_norm_sq (e k)]; ring
      rw [h3, he_norm]; simp
    linarith [hT_psd e]
  have hA'_eig : ∀ i : ι, t ≤ hA'.eigenvalues i := by
    intro i
    let e : ι → ℂ := (hA'.eigenvectorBasis i).ofLp
    have he_norm : ∑ k : ι, ‖e k‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hA'.eigenvectorBasis i)
      have h2 : ‖hA'.eigenvectorBasis i‖ = 1 := hA'.eigenvectorBasis.orthonormal.1 i
      rw [h2, one_pow] at h1; exact h1.symm
    have hAe : A' *ᵥ e = (hA'.eigenvalues i) • e := by
      simpa [e] using hA'.mulVec_eigenvectorBasis i
    have hq1 : (dotProduct (star e) (A' *ᵥ e)).re = hA'.eigenvalues i := by
      rw [hAe]
      have : dotProduct (star e) ((hA'.eigenvalues i) • e) =
          ((hA'.eigenvalues i : ℝ) : ℂ) * ((∑ k : ι, ‖e k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.smul_apply, Complex.real_smul, Pi.star_apply, Complex.ofReal_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← star_mul_self_eq_norm_sq (e k)]; ring
      rw [this, he_norm]; simp
    have hq2 : (dotProduct (star e) (A' *ᵥ e)).re =
        (dotProduct (star e) (T *ᵥ e)).re + (dotProduct (star e) (V *ᵥ e)).re + t := by
      have : A' *ᵥ e = T *ᵥ e + V *ᵥ e + (t : ℂ) • e := by
        simp [A', Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [this, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re]
      congr 1
      have h3 : dotProduct (star e) ((t : ℂ) • e) = ((t : ℝ) : ℂ) * ((∑ k : ι,
        ‖e k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.ofReal_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← star_mul_self_eq_norm_sq (e k)]; ring
      rw [h3, he_norm]; simp
    linarith [hT_psd e, hV_psd e]
  let Ainv : Matrix ι ι ℂ := hA.cfc (·⁻¹)
  let A'inv : Matrix ι ι ℂ := hA'.cfc (·⁻¹)
  have hAAinv : A * Ainv = 1 := by
    have h1 : A * Ainv = hA.cfc (fun x => x * x⁻¹) := by
      calc A * Ainv = hA.cfc id * hA.cfc (·⁻¹) := by rw [cfc_id_eq]
        _ = hA.cfc (fun x => x * x⁻¹) := sm_cfc_mul_cfc hA id (·⁻¹)
    rw [h1, ← cfc_one_eq hA, cfc_hermitian_eq, cfc_hermitian_eq]
    have hfn : (fun i => ((hA.eigenvalues i * (hA.eigenvalues i)⁻¹ : ℝ) : ℂ)) = fun _ =>
      ((1 : ℝ) : ℂ) := by
      funext i
      have hne : hA.eigenvalues i ≠ 0 := (lt_of_lt_of_le ht_pos (hA_eig i)).ne'
      simp [mul_inv_cancel₀ hne]
    rw [hfn]
  have hA'A'inv : A'inv * A' = 1 := by
    have h1 : A'inv * A' = hA'.cfc (fun x => x⁻¹ * x) := by
      calc A'inv * A' = hA'.cfc (·⁻¹) * hA'.cfc id := by rw [cfc_id_eq]
        _ = hA'.cfc (fun x => x⁻¹ * x) := sm_cfc_mul_cfc hA' (·⁻¹) id
    rw [h1, ← cfc_one_eq hA', cfc_hermitian_eq, cfc_hermitian_eq]
    have hfn : (fun i => (((hA'.eigenvalues i)⁻¹ * hA'.eigenvalues i : ℝ) : ℂ)) = fun _ =>
      ((1 : ℝ) : ℂ) := by
      funext i
      have hne : hA'.eigenvalues i ≠ 0 := (lt_of_lt_of_le ht_pos (hA'_eig i)).ne'
      simp [inv_mul_cancel₀ hne]
    rw [hfn]
  have htr_Ainv_bounds : 0 ≤ t * Ainv.trace.re ∧ t * Ainv.trace.re ≤ (Fintype.card ι : ℝ) := by
    have htr : Ainv.trace.re = ∑ i : ι, (hA.eigenvalues i)⁻¹ := by
      rw [cfc_trace_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [htr, Finset.mul_sum]
    constructor
    · refine Finset.sum_nonneg fun i _ =>
        mul_nonneg ht_pos.le (inv_nonneg.mpr (le_trans ht_pos.le (hA_eig i)))
    · calc ∑ i : ι, t * (hA.eigenvalues i)⁻¹
          ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hpos : 0 < hA.eigenvalues i := lt_of_lt_of_le ht_pos (hA_eig i)
            rw [← div_eq_mul_inv, div_le_one hpos]; exact hA_eig i
        _ = (Fintype.card ι : ℝ) := by simp
  let a : ℝ := (dotProduct (star v) (Ainv *ᵥ v)).re
  have ha_eq : dotProduct (star v) (Ainv *ᵥ v) = (a : ℂ) := by
    have hq := quad_cfc_eq hA (·⁻¹) v
    have him : (dotProduct (star v) (Ainv *ᵥ v)).im = 0 := by
      rw [hq, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => by
        rw [← Complex.ofReal_mul, Complex.ofReal_im]
    exact Complex.ext rfl him
  have ha_nn : 0 ≤ a := by
    dsimp only [a]; rw [quad_cfc_eq, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (le_trans ht_pos.le (hA_eig i))) (sq_nonneg _)
  have ha_le : a ≤ t⁻¹ := by
    dsimp only [a]; rw [quad_cfc_eq, Complex.re_sum]
    have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ =
      1 :=
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hrew : ∑ i : ι, ((((hA.eigenvalues i)⁻¹ : ℝ) : ℂ) *
          ((‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ)).re =
        ∑ i : ι, (hA.eigenvalues i)⁻¹ *
          ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrew]
    calc ∑ i : ι, (hA.eigenvalues i)⁻¹ *
            ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2
        ≤ ∑ i : ι, t⁻¹ * ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (inv_anti₀ ht_pos (hA_eig i)) (sq_nonneg _)
      _ = t⁻¹ * ∑ i : ι, ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = t⁻¹ * ∑ i : ι, ‖v i‖ ^ 2 := by rw [norm_sq_unitary_mulVec hU]
      _ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.mpr ht_pos.le)
      _ = t⁻¹ := mul_one _
  have h1a_pos : (0 : ℝ) < 1 + a := by linarith
  -- Sherman-Morrison exact identity: `A'inv = Ainv - (1 + a)⁻¹ • (Ainv * V * Ainv)`.
  have hSM : A'inv = Ainv - (((1 + a)⁻¹ : ℝ) : ℂ) • (Ainv * V * Ainv) := by
    let B : Matrix ι ι ℂ := Ainv - (((1 + a)⁻¹ : ℝ) : ℂ) • (Ainv * V * Ainv)
    have hVAV : V * Ainv * V = (a : ℂ) • V := by
      ext i j
      simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hL : ∑ k : ι, (∑ l : ι, v i * star (v l) * Ainv l k) * (v k * star (v j)) =
          (∑ l : ι, star (v l) * (∑ k : ι, Ainv l k * v k)) * (v i * star (v j)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, ← ha_eq]
      rfl
    have hA'eq : A' = A + V := by simp [A, A', add_assoc, add_comm, add_left_comm]
    have hA'B : A' * B = 1 := by
      rw [hA'eq]
      dsimp only [B]
      rw [Matrix.mul_sub, Matrix.add_mul A V Ainv, hAAinv, Matrix.mul_smul,
        Matrix.add_mul A V (Ainv * V * Ainv), smul_add]
      have h1 : A * (Ainv * V * Ainv) = V * Ainv := by
        calc A * (Ainv * V * Ainv) = (A * Ainv) * V * Ainv := by simp only [Matrix.mul_assoc]
          _ = V * Ainv := by rw [hAAinv, Matrix.one_mul]
      have h2 : V * (Ainv * V * Ainv) = (a : ℂ) • (V * Ainv) := by
        calc V * (Ainv * V * Ainv) = (V * Ainv * V) * Ainv := by simp only [Matrix.mul_assoc]
          _ = ((a : ℂ) • V) * Ainv := by rw [hVAV]
          _ = (a : ℂ) • (V * Ainv) := Matrix.smul_mul _ _ _
      rw [h1, h2]
      have hscal : (((1 + a)⁻¹ : ℝ) : ℂ) • (V * Ainv) +
          (((1 + a)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • (V * Ainv)) = V * Ainv := by
        rw [smul_smul, ← add_smul]
        have hc : (((1 + a)⁻¹ : ℝ) : ℂ) + (((1 + a)⁻¹ : ℝ) : ℂ) * (a : ℂ) = 1 := by
          norm_cast
          field_simp [h1a_pos.ne']
        rw [hc, one_smul]
      rw [add_sub_assoc]
      have : V * Ainv - ((((1 + a)⁻¹ : ℝ) : ℂ) • (V * Ainv) +
          (((1 + a)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • (V * Ainv))) = 0 := by
        rw [hscal, sub_self]
      rw [this, add_zero]
    calc A'inv = A'inv * 1 := (Matrix.mul_one _).symm
      _ = A'inv * (A' * B) := by rw [hA'B]
      _ = (A'inv * A') * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [hA'A'inv, Matrix.one_mul]
  -- Trace difference = `t / (1 + a) * ∑ i, ‖(Ainv *ᵥ v) i‖ ^ 2`.
  have htr_diff : Ainv.trace.re - A'inv.trace.re =
      (1 + a)⁻¹ * ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2 := by
    have htrV : (Ainv * V * Ainv).trace.re = ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2 := by
      have h1 : (Ainv * V * Ainv).trace = (V * (Ainv * Ainv)).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      have h2 : (V * (Ainv * Ainv)).trace = dotProduct (star (Ainv *ᵥ v)) (Ainv *ᵥ v) := by
        have hAinvH : Ainvᴴ = Ainv := (isHermitian_cfc_real hA (·⁻¹)).eq
        have h3 : (V * (Ainv * Ainv)).trace = dotProduct (star v) ((Ainv * Ainv) *ᵥ v) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V, Matrix.of_apply, dotProduct,
            Pi.star_apply, Matrix.mulVec]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h3, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : star (Ainv i j) = Ainv j i := by
          have := congr_fun (congr_fun hAinvH j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij, mul_comm]
      have h4 : (dotProduct (star (Ainv *ᵥ v)) (Ainv *ᵥ v)).re = ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1, h2, h4]
    rw [hSM, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, htrV]
    ring
  have hnorm_ge_asq : a ^ 2 ≤ ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2 := by
    have hcs : ‖dotProduct (star v) (Ainv *ᵥ v)‖ ^ 2 ≤
        (∑ i : ι, ‖v i‖ ^ 2) * (∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2) := by
      have hle : ‖dotProduct (star v) (Ainv *ᵥ v)‖ ≤ ∑ i : ι, ‖v i‖ * ‖(Ainv *ᵥ v) i‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => by simp
      have hsum_nn : 0 ≤ ∑ i : ι, ‖v i‖ * ‖(Ainv *ᵥ v) i‖ :=
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖dotProduct (star v) (Ainv *ᵥ v)‖ ^ 2 ≤ (∑ i : ι, ‖v i‖ * ‖(Ainv *ᵥ v) i‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (dotProduct (star v) (Ainv *ᵥ v))]) hle
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i =>
        ‖(Ainv *ᵥ v) i‖))
    rw [ha_eq, Complex.norm_real, Real.norm_of_nonneg ha_nn] at hcs
    have hAnorm_nn : 0 ≤ ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hinc_ge_a : t ^ 2 * a ^ 2 / 2 ≤ t * (Ainv.trace.re - A'inv.trace.re) := by
    rw [htr_diff]
    have h1a_le : 1 + a ≤ 2 * t⁻¹ := by
      have : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le
      linarith
    have hinv_ge : t / 2 ≤ (1 + a)⁻¹ := by
      rw [le_inv_comm₀ (by positivity : (0 : ℝ) < t / 2) h1a_pos]
      have : (t / 2)⁻¹ = 2 * t⁻¹ := by field_simp [ht_pos.ne']
      linarith
    have h1 : t * ((1 + a)⁻¹ * ∑ i : ι, ‖(Ainv *ᵥ v) i‖ ^ 2) ≥ t * ((t / 2) * a ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      exact mul_le_mul hinv_ge hnorm_ge_asq (sq_nonneg a) (inv_nonneg.mpr h1a_pos.le)
    linarith
  refine ⟨hA, hA', by linarith, by linarith, ?_, ?_⟩
  · rw [htr_diff]
    exact mul_nonneg ht_pos.le (mul_nonneg (inv_nonneg.mpr h1a_pos.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro u hu
    -- Cauchy-Schwarz in `A^{1/2}`-metric: `|uᴴ v|² ≤ (uᴴ A u) * (vᴴ A⁻¹ v) ≤ 2 t a`.
    let Ahalf : Matrix ι ι ℂ := hA.cfc Real.sqrt
    let Aihalf : Matrix ι ι ℂ := hA.cfc (fun x => (Real.sqrt x)⁻¹)
    have hprod_id : Ahalf * Aihalf = 1 := by
      rw [sm_cfc_mul_cfc, ← cfc_one_eq hA, cfc_hermitian_eq, cfc_hermitian_eq]
      have hfn : (fun i =>
        ((Real.sqrt (hA.eigenvalues i) * (Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
          fun _ => ((1 : ℝ) : ℂ) := by
        funext i
        have hpos : 0 < Real.sqrt (hA.eigenvalues i) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le ht_pos (hA_eig i))
        simp [mul_inv_cancel₀ hpos.ne']
      rw [hfn]
    have hAhalf_sq : Ahalf * Ahalf = A := by
      rw [sm_cfc_mul_cfc]
      conv_rhs => rw [← cfc_id_eq hA]
      rw [cfc_hermitian_eq, cfc_hermitian_eq]
      have hfn : (fun i =>
        ((Real.sqrt (hA.eigenvalues i) * Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) =
          fun i => ((id (hA.eigenvalues i) : ℝ) : ℂ) := by
        funext i
        have hnn : 0 ≤ hA.eigenvalues i := le_trans ht_pos.le (hA_eig i)
        simp [Real.mul_self_sqrt hnn]
      rw [hfn]
    have hAihalf_sq : Aihalf * Aihalf = Ainv := by
      dsimp only [Ainv]
      rw [sm_cfc_mul_cfc, cfc_hermitian_eq, cfc_hermitian_eq]
      have hfn : (fun i =>
        (((Real.sqrt (hA.eigenvalues i))⁻¹ * (Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
          fun i => (((hA.eigenvalues i)⁻¹ : ℝ) : ℂ) := by
        funext i
        have hnn : 0 ≤ hA.eigenvalues i := le_trans ht_pos.le (hA_eig i)
        simp [← mul_inv, Real.mul_self_sqrt hnn]
      rw [hfn]
    have huv_eq : dotProduct (star u) v = dotProduct (star (Ahalf *ᵥ u)) (Aihalf *ᵥ v) := by
      have hAhalfH : Ahalfᴴ = Ahalf := (isHermitian_cfc_real hA Real.sqrt).eq
      have hstar : star (Ahalf *ᵥ u) = star u ᵥ* Ahalf := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : star (Ahalf i j) = Ahalf j i := by
          have := congr_fun (congr_fun hAhalfH j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij, mul_comm]
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hprod_id, Matrix.one_mulVec]
    have hnorm_u : ∑ i : ι, ‖(Ahalf *ᵥ u) i‖ ^ 2 = (dotProduct (star u) (A *ᵥ u)).re := by
      have hAhalfH : Ahalfᴴ = Ahalf := (isHermitian_cfc_real hA Real.sqrt).eq
      have h1 : (dotProduct (star (Ahalf *ᵥ u)) (Ahalf *ᵥ u)).re = ∑ i : ι,
        ‖(Ahalf *ᵥ u) i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
      rw [← h1]
      congr 1
      have hstar : star (Ahalf *ᵥ u) = star u ᵥ* Ahalf := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : star (Ahalf i j) = Ahalf j i := by
          have := congr_fun (congr_fun hAhalfH j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij, mul_comm]
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAhalf_sq]
    have hnorm_v : ∑ i : ι, ‖(Aihalf *ᵥ v) i‖ ^ 2 = a := by
      have hAihalfH : Aihalfᴴ = Aihalf := (isHermitian_cfc_real hA (fun x => (Real.sqrt x)⁻¹)).eq
      have h1 : (dotProduct (star (Aihalf *ᵥ v)) (Aihalf *ᵥ v)).re = ∑ i : ι,
        ‖(Aihalf *ᵥ v) i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
      rw [← h1]; dsimp only [a]; congr 1
      have hstar : star (Aihalf *ᵥ v) = star v ᵥ* Aihalf := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : star (Aihalf i j) = Aihalf j i := by
          have := congr_fun (congr_fun hAihalfH j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij, mul_comm]
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAihalf_sq]
    have hcs_uv : ‖dotProduct (star u) v‖ ^ 2 ≤ (2 * t) * a := by
      rw [huv_eq]
      have hle : ‖dotProduct (star (Ahalf *ᵥ u)) (Aihalf *ᵥ v)‖ ≤
          ∑ i : ι, ‖(Ahalf *ᵥ u) i‖ * ‖(Aihalf *ᵥ v) i‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => by simp
      have hsum_nn : 0 ≤ ∑ i : ι, ‖(Ahalf *ᵥ u) i‖ * ‖(Aihalf *ᵥ v) i‖ :=
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖dotProduct (star (Ahalf *ᵥ u)) (Aihalf *ᵥ v)‖ ^ 2 ≤
          (∑ i : ι, ‖(Ahalf *ᵥ u) i‖ * ‖(Aihalf *ᵥ v) i‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (dotProduct (star (Ahalf *ᵥ u)) (Aihalf *ᵥ v))]) hle
      have hcs2 := hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => ‖(Ahalf *ᵥ u) i‖) (fun i => ‖(Aihalf *ᵥ v) i‖))
      rw [hnorm_u, hnorm_v] at hcs2
      exact hcs2.trans (mul_le_mul_of_nonneg_right hu ha_nn)
    have h4 : ‖dotProduct (star u) v‖ ^ 4 ≤ 4 * t ^ 2 * a ^ 2 := by
      have hsq2 : (‖dotProduct (star u) v‖ ^ 2) ^ 2 ≤ ((2 * t) * a) ^ 2 :=
        sq_le_sq' (by nlinarith [sq_nonneg ‖dotProduct (star u) v‖]) hcs_uv
      linarith [show (‖dotProduct (star u) v‖ ^ 2) ^ 2 = ‖dotProduct (star u) v‖ ^ 4 by ring,
        show ((2 * t) * a) ^ 2 = 4 * t ^ 2 * a ^ 2 by ring]
    linarith


/- ### 5.3 Uniform Spectral Gap on Finite Grid (Lemma 4.3) -/

/-- Minimum consecutive eigenvalue gap of a Hermitian `r × r` matrix (`r ≥ 2`). -/
noncomputable def mingapM {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  if hH : H.IsHermitian then
    if hr : 2 ≤ r then
      Finset.inf' (Finset.univ : Finset (Fin (r - 1)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j => |hH.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
          hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|)
    else 0
  else 0

lemma mingapM_nonneg {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ mingapM H := by
  unfold mingapM
  split_ifs with hH hr
  · exact Finset.le_inf' _ _ fun j _ => abs_nonneg _
  · exact le_rfl
  · exact le_rfl

lemma mingapM_le_gap {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (j k : Fin (Fintype.card (Fin r))) (hjk : j ≠ k) :
    mingapM H ≤ |hH.eigenvalues₀ j - hH.eigenvalues₀ k| := by
  have hanti := hH.eigenvalues₀_antitone
  have hstep : ∀ a : Fin (Fintype.card (Fin r)), (ha : a.val + 1 < r) →
      mingapM H ≤ hH.eigenvalues₀ a - hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩ := by
    intro a ha
    have hinf : mingapM H ≤ |hH.eigenvalues₀ ⟨a.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩| := by
      unfold mingapM
      rw [dite_eq_left hH, dite_eq_left hr]
      exact Finset.inf'_le (fun i : Fin (r - 1) => |hH.eigenvalues₀ ⟨i.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨i.val + 1, by simp; omega⟩|) (Finset.mem_univ ⟨a.val, by omega⟩)
    have hle : hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩ ≤ hH.eigenvalues₀ a :=
      hanti (show a ≤ ⟨a.val + 1, by simp; omega⟩ from Nat.le_succ _)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hinf
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hja : j.val + 1 < r := by
      have hk := k.isLt; simp at hk; have : j.val < k.val := hlt; omega
    have h1 := hstep j hja
    have h2 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩ :=
      hanti (show (⟨j.val + 1, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≤ k from hlt)
    have h3 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ j := hanti hlt.le
    rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    linarith
  · have hka : k.val + 1 < r := by
      have hj := j.isLt; simp at hj; have : k.val < j.val := hgt; omega
    have h1 := hstep k hka
    have h2 : hH.eigenvalues₀ j ≤ hH.eigenvalues₀ ⟨k.val + 1, by simp; omega⟩ :=
      hanti (show (⟨k.val + 1, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≤ j from hgt)
    have h3 : hH.eigenvalues₀ j ≤ hH.eigenvalues₀ k := hanti hgt.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h3)]
    linarith

lemma mingapM_pos_of_injective {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (hinj : Function.Injective hH.eigenvalues) :
    0 < mingapM H := by
  unfold mingapM
  rw [dite_eq_left hH, dite_eq_left hr]
  rw [Finset.lt_inf'_iff]
  intro j _
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hinj0 : Function.Injective hH.eigenvalues₀ := by
    intro a b hab
    let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
    have h1 : hH.eigenvalues (e.symm a) = hH.eigenvalues (e.symm b) := by
      change hH.eigenvalues₀ (e (e.symm a)) = hH.eigenvalues₀ (e (e.symm b))
      simpa using hab
    exact e.symm.injective (hinj h1)
  have hne : (⟨j.val, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≠
      ⟨j.val + 1, by simp; omega⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp only at hv
    omega
  exact hne (hinj0 heq)

lemma abs_mingapM_sub_le {r : ℕ} (hr : 2 ≤ r) {H H' : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {w : ℝ}
    (hweyl : ∀ j : Fin (Fintype.card (Fin r)), |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| ≤ w) :
    |mingapM H - mingapM H'| ≤ 2 * w := by
  have hone : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ j, |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ w) →
      mingapM A - mingapM B ≤ 2 * w := by
    intro A B hA hB hw
    unfold mingapM
    rw [dite_eq_left hA, dite_eq_left hr, dite_eq_left hB, dite_eq_left hr]
    have hne : (Finset.univ : Finset (Fin (r - 1))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_mem_eq_inf' hne
      (fun j : Fin (r - 1) => |hB.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
        hB.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|)
    rw [hmin]
    have hle : Finset.inf' Finset.univ hne
        (fun j : Fin (r - 1) => |hA.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|) ≤
        |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| :=
      Finset.inf'_le _ hj0
    have hw1 := hw ⟨j0.val, by simp; omega⟩
    have hw2 := hw ⟨j0.val + 1, by simp; omega⟩
    have htri : |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| -
        |hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| ≤ 2 * w := by
      have h1 := abs_sub_abs_le_abs_sub
        (hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ - hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)
        (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ - hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)
      have h2 : |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
            hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩) -
          (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
            hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)| ≤ 2 * w := by
        calc |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
              hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩) -
            (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
              hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)|
            = |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩) -
              (hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)| := by ring_nf
          _ ≤ |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩| +
              |hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| := abs_sub _ _
          _ ≤ w + w := add_le_add hw1 hw2
          _ = 2 * w := by ring
      linarith
    linarith
  rw [abs_le]
  constructor
  · have := hone hH' hH (fun j => by rw [abs_sub_comm]; exact hweyl j)
    linarith
  · exact hone hH hH' hweyl

lemma antitone_eq_of_map_eq {k : ℕ} {f g : Fin k → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hle : ∀ (a b : Fin k → ℝ), Antitone a → Antitone b →
      Finset.univ.val.map a = Finset.univ.val.map b → ∀ i : Fin k, a i ≤ b i := by
    intro a b ha hb hm i
    by_contra hlt; push Not at hlt
    have hcnt : (Finset.univ.filter fun j : Fin k => a i ≤ a j).card =
        (Finset.univ.filter fun j : Fin k => a i ≤ b j).card := by
      have h1 : ∀ c : Fin k → ℝ,
          (Finset.univ.filter fun j : Fin k => a i ≤ c j).card =
          Multiset.countP (fun x : ℝ => a i ≤ x) (Finset.univ.val.map c) := by
        intro c
        rw [Multiset.countP_map]
        rfl
      rw [h1 a, h1 b, hm]
    have hge_a : i.val + 1 ≤ (Finset.univ.filter fun j : Fin k => a i ≤ a j).card := by
      have hsub : Finset.univ.filter (fun j : Fin k => j ≤ i) ⊆
          Finset.univ.filter (fun j : Fin k => a i ≤ a j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ha hj
      have hcard_le : (Finset.univ.filter fun j : Fin k => j ≤ i).card = i.val + 1 := by
        have heq : Finset.univ.filter (fun j : Fin k => j ≤ i) = Finset.Iic i := by
          ext j; simp
        rw [heq, Fin.card_Iic]
      rw [← hcard_le]; exact Finset.card_le_card hsub
    have hle_b : (Finset.univ.filter fun j : Fin k => a i ≤ b j).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j : Fin k => a i ≤ b j) ⊆
          Finset.univ.filter (fun j : Fin k => j < i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge; push Not at hge
        have := hb hge
        linarith
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j < i).card = i.val := by
        have heq : Finset.univ.filter (fun j : Fin k => j < i) = Finset.Iio i := by
          ext j; simp
        rw [heq, Fin.card_Iio]
      rw [← hcard_lt]; exact Finset.card_le_card hsub
    omega
  funext i
  exact le_antisymm (hle f g hf hg hmap i) (hle g f hg hf hmap.symm i)

lemma hermitian_eigenvalues₀_map_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvalues₀ = Finset.univ.val.map hA.eigenvalues := by
  let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
  have h2 : Finset.univ.val.map hA.eigenvalues =
      (Finset.univ.val.map e).map hA.eigenvalues₀ := by
    rw [Multiset.map_map]; rfl
  rw [h2]
  congr 1
  have hbij : (Finset.univ : Finset (Fin r)).map e.toEmbedding = Finset.univ := by
    ext x; simp
  have hval := congr_arg Finset.val hbij.symm
  rw [Finset.map_val] at hval
  exact hval

lemma roots_prod_X_sub_C_eq {α : Type*} [Fintype α] (f : α → ℂ) :
    (∏ i : α, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Polynomial.X_sub_C_ne_zero (f i))]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

lemma mingapM_conj_unitary {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    mingapM ((U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) = mingapM H := by
  let H' : Matrix (Fin r) (Fin r) ℂ :=
    (U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ
  have hH' : H'.IsHermitian := by
    change ((U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᴴ = _
    simp only [H', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have hchar_eq : H'.charpoly = H.charpoly := by
    dsimp only [H']
    have hUU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hchar_herm : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian),
      A.charpoly = ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    intro A hA
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  rw [hchar_herm H' hH', hchar_herm H hH] at hchar_eq
  have hroots := congr_arg Polynomial.roots hchar_eq
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i =>
        ((g i : ℝ) : ℂ)) = (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms : Finset.univ.val.map hH'.eigenvalues₀ = Finset.univ.val.map hH.eigenvalues₀ := by
    rw [hermitian_eigenvalues₀_map_eq hH', hermitian_eigenvalues₀_map_eq hH]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  have heig : hH'.eigenvalues₀ = hH.eigenvalues₀ :=
    antitone_eq_of_map_eq hH'.eigenvalues₀_antitone hH.eigenvalues₀_antitone hms
  unfold mingapM
  rw [dite_eq_left hH', dite_eq_left hr, dite_eq_left hH, dite_eq_left hr, heig]

lemma mingapM_smul_pos {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c) :
    mingapM ((c : ℂ) • H) = c * mingapM H := by
  have hcH : ((c : ℂ) • H).IsHermitian := by
    change ((c : ℂ) • H)ᴴ = (c : ℂ) • H
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  have heig : ∀ j : Fin (Fintype.card (Fin r)),
      hcH.eigenvalues₀ j = c * hH.eigenvalues₀ j := by
    have hchar : ((c : ℂ) • H).charpoly =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C ((c * hH.eigenvalues i : ℝ) : ℂ)) := by
      have hdiag : (c : ℂ) • H =
          (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) *
            (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
        conv_lhs => rw [hH.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp [Complex.ofReal_mul]
      rw [hdiag]
      have hU : (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    have hchar2 : ((c : ℂ) • H).charpoly =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hcH.eigenvalues i : ℝ) : ℂ)) := by
      conv_lhs => rw [hcH.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      have hU : (hcH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (hcH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
        Unitary.coe_star_mul_self hcH.eigenvectorUnitary
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        Matrix.charpoly_diagonal]
      rfl
    have hroots := congr_arg Polynomial.roots (hchar2.symm.trans hchar)
    rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
    have hmap : ∀ (g : Fin r → ℝ),
        Finset.univ.val.map (fun i => ((g i : ℝ) : ℂ)) =
        (Finset.univ.val.map g).map Complex.ofReal := by
      intro g; rw [Multiset.map_map]; rfl
    rw [hmap, hmap] at hroots
    have hms_eq : Finset.univ.val.map hcH.eigenvalues₀ =
        Finset.univ.val.map (fun j => c * hH.eigenvalues₀ j) := by
      rw [hermitian_eigenvalues₀_map_eq hcH]
      have h1 : Finset.univ.val.map hcH.eigenvalues =
          Finset.univ.val.map (fun i => c * hH.eigenvalues i) :=
        Multiset.map_injective Complex.ofReal_injective hroots
      rw [h1]
      have h3 : Finset.univ.val.map (fun i => c * hH.eigenvalues i) =
          (Finset.univ.val.map hH.eigenvalues).map (c * ·) := by rw [Multiset.map_map]; rfl
      have h4 : Finset.univ.val.map (fun j => c * hH.eigenvalues₀ j) =
          (Finset.univ.val.map hH.eigenvalues₀).map (c * ·) := by rw [Multiset.map_map]; rfl
      rw [h3, h4, hermitian_eigenvalues₀_map_eq hH]
    have hanti2 : Antitone (fun j => c * hH.eigenvalues₀ j) :=
      fun a b hab => mul_le_mul_of_nonneg_left (hH.eigenvalues₀_antitone hab) hc.le
    exact congr_fun (antitone_eq_of_map_eq hcH.eigenvalues₀_antitone hanti2 hms_eq)
  unfold mingapM
  rw [dite_eq_left hcH, dite_eq_left hr, dite_eq_left hH, dite_eq_left hr]
  have hne : (Finset.univ : Finset (Fin (r - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hfn : (fun j : Fin (r - 1) =>
      |hcH.eigenvalues₀ ⟨j.val, by simp; omega⟩ - hcH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|) =
      fun j => c * |hH.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩| := by
    funext j
    rw [heig ⟨j.val, by simp; omega⟩, heig ⟨j.val + 1, by simp; omega⟩, ← mul_sub, abs_mul,
      abs_of_pos hc]
  rw [hfn]
  apply le_antisymm
  · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_mem_eq_inf' hne
      (fun j : Fin (r - 1) => |hH.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|)
    rw [hmin]
    exact Finset.inf'_le (fun j : Fin (r - 1) => c * |hH.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
      hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|) hj0
  · rw [Finset.le_inf'_iff]
    intro j hj
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hc.le

/-- Lemma 4.3 (Compactness + finite-grid Schwartz-Zippel uniform gap):
for fixed `r ≥ 2`, `m ≥ 1`, `ν > 0`, `η > 0`, there exist a grid size `N > 0` and
uniform gap `γ0 > 0` (depending ONLY on `r, m, ν, η`) such that for EVERY
`ν`-separating `m`-tuple `F` of Hermitian `r × r` matrices with `frobSq (F i) ≤ 1`,
the fraction of grid points `t : Fin m → Fin N` with `mingapM (∑ i, (t i / N) • F i) ≤ γ0`
is at most `η / 4`. -/
lemma exists_uniform_grid_gap {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η)
    (hweyl_frob : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (Fin r))), |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ frobNorm (A - B))
    (hsz_grid : ∀ (F : Fin m → Matrix (Fin r) (Fin r) ℂ) (N : ℕ),
      (∀ i, (F i).IsHermitian) →
      (∀ R, IsRankTwoProj R → ∃ i, tracelessProj R (F i) ≠ 0) →
      0 < N →
      (Finset.univ.filter fun t : Fin m → Fin N =>
        mingapM (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i) ≤ 0).card ≤
        (r * (r - 1)) * N ^ (m - 1)) :
    ∃ (N : ℕ) (γ0 : ℝ), 0 < N ∧ 0 < γ0 ∧
      ∀ (F : Fin m → Matrix (Fin r) (Fin r) ℂ),
        (∀ i, (F i).IsHermitian) →
        (∀ i, frobSq (F i) ≤ 1) →
        (∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R →
          ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessProj R (F i))) →
        ravg (fun t : Fin m → Fin N =>
          if mingapM (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i) ≤ γ0
          then (1 : ℝ) else 0) ≤ η / 4 := by
  let Ddeg : ℕ := r * (r - 1)
  let N : ℕ := Nat.ceil ((Ddeg : ℝ) / (η / 4)) + Ddeg + 1
  have hN_pos : 0 < N := by omega
  have hN_gt_D : Ddeg < N := by omega
  have hN_ratio : (Ddeg : ℝ) / (N : ℝ) ≤ η / 4 := by
    have h1 : (Ddeg : ℝ) / (η / 4) ≤ (N : ℝ) := by
      calc (Ddeg : ℝ) / (η / 4) ≤ (Nat.ceil ((Ddeg : ℝ) / (η / 4)) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Ddeg]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h2 := (div_le_iff₀ (by positivity : 0 < η / 4)).mp h1
    linarith
  let K_set : Set (Fin m → Matrix (Fin r) (Fin r) ℂ) :=
    { F | (∀ i, (F i).IsHermitian) ∧ (∀ i, frobSq (F i) ≤ 1) ∧
          (∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R →
            ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessProj R (F i))) }
  have hcont_entry : ∀ (i : Fin m) (a b : Fin r),
      Continuous (fun F : Fin m → Matrix (Fin r) (Fin r) ℂ => F i a b) := fun i a b =>
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i))
  have hcont_frobSq : ∀ (i : Fin m),
      Continuous (fun F : Fin m → Matrix (Fin r) (Fin r) ℂ => frobSq (F i)) := fun i =>
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_norm.comp (hcont_entry i a b)).pow 2
  have hK_closed : IsClosed K_set := by
    have h1 : IsClosed { F : Fin m → Matrix (Fin r) (Fin r) ℂ | ∀ i, (F i).IsHermitian } := by
      have heq : { F : Fin m → Matrix (Fin r) (Fin r) ℂ | ∀ i, (F i).IsHermitian } =
          ⋂ i : Fin m, ⋂ a : Fin r, ⋂ b : Fin r,
            { F | star (F i b a) = F i a b } := by
        ext F; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i a b
          have := congr_fun (congr_fun (h i).eq a) b
          simpa [Matrix.conjTranspose_apply] using this
        · intro h i; ext a b
          simpa [Matrix.conjTranspose_apply] using h i a b
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_star.comp (hcont_entry i b a)) (hcont_entry i a b)
    have h2 : IsClosed { F : Fin m → Matrix (Fin r) (Fin r) ℂ | ∀ i, frobSq (F i) ≤ 1 } := by
      have heq : { F : Fin m → Matrix (Fin r) (Fin r) ℂ | ∀ i, frobSq (F i) ≤ 1 } =
          ⋂ i : Fin m, { F | frobSq (F i) ≤ 1 } := by ext F; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le (hcont_frobSq i) continuous_const
    have h3 : IsClosed { F : Fin m → Matrix (Fin r) (Fin r) ℂ |
        ∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R →
          ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessProj R (F i)) } := by
      have heq : { F : Fin m → Matrix (Fin r) (Fin r) ℂ |
          ∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R →
            ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessProj R (F i)) } =
          ⋂ (R : Matrix (Fin r) (Fin r) ℂ), ⋂ (_ : IsRankTwoProj R),
            { F | ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessProj R (F i)) } := by ext F; simp
      rw [heq]
      refine isClosed_iInter fun R => isClosed_iInter fun _ => ?_
      have hcont_sum : Continuous (fun F : Fin m → Matrix (Fin r) (Fin r) ℂ =>
          ∑ i : Fin m, frobSq (tracelessProj R (F i))) := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
          continuous_finsetSum _ fun b _ => (continuous_norm.comp ?_).pow 2
        have hRFR : ∀ x y : Fin r, Continuous (fun F : Fin m → Matrix (Fin r) (Fin r) ℂ =>
            (R * F i * R) x y) := fun x y => by
          simp only [Matrix.mul_apply]
          refine continuous_finsetSum _ fun c _ => ?_
          exact (continuous_finsetSum _ fun d _ =>
            continuous_const.mul (hcont_entry i d c)).mul continuous_const
        have htr : Continuous (fun F : Fin m → Matrix (Fin r) (Fin r) ℂ =>
            (R * F i * R).trace) :=
          continuous_finsetSum _ fun x _ => hRFR x x
        exact (hRFR a b).sub ((continuous_const.mul htr).mul continuous_const)
      exact isClosed_le continuous_const hcont_sum
    exact h1.inter (h2.inter h3)
  let box_m : Set (Fin m → Matrix (Fin r) (Fin r) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox_compact : IsCompact box_m :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : ℂ) 1
  have hK_sub : K_set ⊆ box_m := by
    intro F hF i _ a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖F i a b‖ ^ 2 ≤ 1 := by
      calc ‖F i a b‖ ^ 2 ≤ ∑ y : Fin r, ‖F i a y‖ ^ 2 :=
            Finset.single_le_sum (f := fun y => ‖F i a y‖ ^ 2) (fun _ _ =>
              sq_nonneg _) (Finset.mem_univ b)
        _ ≤ frobSq (F i) := by
            unfold frobSq
            exact Finset.single_le_sum (f := fun x => ∑ y : Fin r, ‖F i x y‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        _ ≤ 1 := hF.2.1 i
    nlinarith [norm_nonneg (F i a b)]
  have hK_compact : IsCompact K_set := hbox_compact.of_isClosed_subset hK_closed hK_sub
  -- For each `F ∈ K_set`, find `γ_F > 0` and open ball `U_F`.
  let H_grid : (Fin m → Matrix (Fin r) (Fin r) ℂ) → (Fin m → Fin N) → Matrix (Fin r) (Fin r) ℂ :=
    fun F t => ∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i
  have hH_herm : ∀ (F : Fin m → Matrix (Fin r) (Fin r) ℂ), (∀ i, (F i).IsHermitian) →
      ∀ t : Fin m → Fin N, (H_grid F t).IsHermitian := by
    intro F hF t
    change (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_div, Complex.conj_ofReal,
      (hF i).eq]
  have hgood_of_K : ∀ F ∈ K_set, ∃ γF : ℝ, 0 < γF ∧
      (Finset.univ.filter fun t : Fin m → Fin N => mingapM (H_grid F t) < γF).card ≤
        Ddeg * N ^ (m - 1) := by
    intro F hF
    have hsep : ∀ R, IsRankTwoProj R → ∃ i, tracelessProj R (F i) ≠ 0 := by
      intro R hR
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin m, frobSq (tracelessProj R (F i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hall i, frobSq]
      have hge := hF.2.2 R hR
      nlinarith [sq_pos_of_pos hν]
    have hbad_card := hsz_grid F N hF.1 hsep hN_pos
    let bad := Finset.univ.filter (fun t : Fin m → Fin N => mingapM (H_grid F t) ≤ 0)
    let good := Finset.univ.filter (fun t : Fin m → Fin N => 0 < mingapM (H_grid F t))
    have hpart : bad.card + good.card = N ^ m := by
      have h1 : bad.card + good.card = (Finset.univ : Finset (Fin m → Fin N)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext t; simp [bad, good]; exact le_or_gt _ _
        · rw [Finset.disjoint_filter]; intro t _ hle hgt; linarith
      rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hgood_ne : good.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hgood0 : good.card = 0 := by rw [hemp]; rfl
      have hbad_le : bad.card ≤ Ddeg * N ^ (m - 1) := hbad_card
      have hle : N ^ m ≤ Ddeg * N ^ (m - 1) := by omega
      have hpow : N ^ m = N * N ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow] at hle
      have hpos : 0 < N ^ (m - 1) := pow_pos hN_pos _
      have := Nat.le_of_mul_le_mul_right hle hpos
      omega
    let γF : ℝ := good.inf' hgood_ne (fun t => mingapM (H_grid F t))
    have hγF_pos : 0 < γF := by
      rw [Finset.lt_inf'_iff]
      intro t ht; exact (Finset.mem_filter.mp ht).2
    refine ⟨γF, hγF_pos, ?_⟩
    calc (Finset.univ.filter fun t : Fin m → Fin N => mingapM (H_grid F t) < γF).card
        ≤ bad.card := by
          refine Finset.card_le_card fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at ht ⊢
          by_contra hpos; push Not at hpos
          have hmem : t ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpos⟩
          have hge : γF ≤ mingapM (H_grid F t) := Finset.inf'_le _ hmem
          linarith
      _ ≤ Ddeg * N ^ (m - 1) := hbad_card
  -- Cover `K_set` by open Frobenius balls.
  by_cases hKne : K_set.Nonempty
  · choose γF hγF_pos hγF_card using fun (F : K_set) => hgood_of_K F.1 F.2
    let U : K_set → Set (Fin m → Matrix (Fin r) (Fin r) ℂ) := fun F =>
      { F' | ∀ i : Fin m, frobNorm (F' i - F.1 i) < γF F / (4 * (m : ℝ)) }
    have hU_open : ∀ F : K_set, IsOpen (U F) := by
      intro F
      have heq : U F = ⋂ i : Fin m, { F' | frobNorm (F' i - F.1 i) < γF F / (4 * (m : ℝ)) } := by
        ext F'; simp [U]
      rw [heq]
      refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ => (continuous_norm.comp ?_).pow 2)
      exact (hcont_entry i a b).sub continuous_const
    have hU_cover : K_set ⊆ ⋃ F : K_set, U F := by
      intro F hF
      refine Set.mem_iUnion.mpr ⟨⟨F, hF⟩, ?_⟩
      intro i
      have h0 : frobNorm (F i - F i) = 0 := by simp [frobNorm, frobSq]
      rw [h0]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact div_pos (hγF_pos ⟨F, hF⟩) (by positivity)
    obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover U hU_open hU_cover
    have hs_ne : s.Nonempty := by
      obtain ⟨F0, hF0⟩ := hKne
      have hmem := hs hF0
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨F1, hF1s, _⟩ := hmem
      exact ⟨F1, hF1s⟩
    let γ0 : ℝ := s.inf' hs_ne (fun F => γF F / 2)
    have hγ0_pos : 0 < γ0 := by
      rw [Finset.lt_inf'_iff]; intro F _; exact half_pos (hγF_pos F)
    refine ⟨N, γ0, hN_pos, hγ0_pos, ?_⟩
    intro F' hF'_herm hF'_frob hF'_sep
    have hF'_mem : F' ∈ K_set := ⟨hF'_herm, hF'_frob, hF'_sep⟩
    have hcov := hs hF'_mem
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨F0, hF0s, hF'_in⟩ := hcov
    have hγ0_le : γ0 ≤ γF F0 / 2 := Finset.inf'_le (fun F => γF F / 2) hF0s
    -- For every `t`, `frobNorm (H_grid F' t - H_grid F0 t) < γF F0 / 4`.
    have hdiff_lt : ∀ t : Fin m → Fin N, frobNorm (H_grid F' t - H_grid F0.1 t) < γF F0 / 4 := by
      intro t
      have htri_sum : ∀ (S : Finset (Fin m)) (M : Fin m → Matrix (Fin r) (Fin r) ℂ),
          frobNorm (∑ i ∈ S, M i) ≤ ∑ i ∈ S, frobNorm (M i) := by
        intro S M
        induction S using Finset.induction_on with
        | empty => simp [frobNorm, frobSq]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          -- Frobenius triangle inequality
          have hadd : ∀ (X Y : Matrix (Fin r) (Fin r) ℂ),
              frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
            intro X Y
            unfold frobNorm
            have hX : 0 ≤ frobSq X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              sq_nonneg _
            have hY : 0 ≤ frobSq Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              sq_nonneg _
            rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            apply Real.sqrt_le_sqrt
            rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
            have hcs : ∑ a : Fin r, ∑ b : Fin r, ‖X a b‖ * ‖Y a b‖ ≤
                Real.sqrt (frobSq X) * Real.sqrt (frobSq Y) := by
              rw [← Real.sqrt_mul hX]
              have hnn : 0 ≤ ∑ a : Fin r, ∑ b : Fin r, ‖X a b‖ * ‖Y a b‖ :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (norm_nonneg _) (norm_nonneg _)
              rw [← Real.sqrt_sq hnn]
              apply Real.sqrt_le_sqrt
              have hrew : (∑ a : Fin r, ∑ b : Fin r, ‖X a b‖ * ‖Y a b‖) =
                  ∑ p : Fin r × Fin r, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
                rw [Fintype.sum_prod_type]
              rw [hrew]
              have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun p : Fin r × Fin r => ‖X p.1 p.2‖) (fun p : Fin r × Fin r => ‖Y p.1 p.2‖)
              simpa [frobSq, Fintype.sum_prod_type] using this
            have hexp : frobSq (X + Y) ≤ frobSq X + 2 * (∑ a : Fin r, ∑ b : Fin r,
              ‖X a b‖ * ‖Y a b‖) + frobSq Y := by
              unfold frobSq
              have hpt : ∀ a b,
                ‖(X + Y) a b‖ ^ 2 ≤ ‖X a b‖ ^ 2 + 2 * (‖X a b‖ * ‖Y a b‖) + ‖Y a b‖ ^ 2 := by
                intro a b
                rw [Matrix.add_apply]
                have h1 : ‖X a b + Y a b‖ ≤ ‖X a b‖ + ‖Y a b‖ := norm_add_le _ _
                have h2 : ‖X a b + Y a b‖ ^ 2 ≤ (‖X a b‖ + ‖Y a b‖) ^ 2 := by
                  refine sq_le_sq' ?_ h1
                  linarith [norm_nonneg (X a b + Y a b), norm_nonneg (X a b), norm_nonneg (Y a b)]
                linarith
              calc ∑ a : Fin r, ∑ b : Fin r, ‖(X + Y) a b‖ ^ 2
                  ≤ ∑ a : Fin r, ∑ b : Fin r,
                    (‖X a b‖ ^ 2 + 2 * (‖X a b‖ * ‖Y a b‖) + ‖Y a b‖ ^ 2) :=
                    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
                _ = _ := by
                    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            linarith
          exact (hadd _ _).trans (add_le_add_right ih _)
      have hsub_eq : H_grid F' t - H_grid F0.1 t =
          ∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • (F' i - F0.1 i) := by
        simp only [H_grid, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [hsub_eq]
      have hterm : ∀ i : Fin m,
          frobNorm ((((t i).val : ℝ) / (N : ℝ) : ℂ) • (F' i - F0.1 i)) ≤
            frobNorm (F' i - F0.1 i) := by
        intro i
        unfold frobNorm frobSq
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Complex.ofReal_div,
          Complex.norm_real, Real.norm_eq_abs]
        have hle1 : |(t i).val / (N : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one (Nat.cast_pos.mpr hN_pos)]
          exact_mod_cast (t i).isLt.le
        have hsq1 : |(t i).val / (N : ℝ)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ((t i).val / (N : ℝ))]
        rw [mul_pow]
        nlinarith [sq_nonneg ‖(F' i - F0.1 i) a b‖]
      calc frobNorm (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • (F' i - F0.1 i))
          ≤ ∑ i : Fin m, frobNorm ((((t i).val : ℝ) / (N : ℝ) : ℂ) • (F' i - F0.1 i)) :=
            htri_sum _ _
        _ ≤ ∑ i : Fin m, frobNorm (F' i - F0.1 i) := Finset.sum_le_sum fun i _ => hterm i
        _ < ∑ _i : Fin m, (γF F0 / (4 * (m : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
              fun i _ => hF'_in i
        _ = γF F0 / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hm_ne]
    -- Bound the bad count using `hγF_card F0`.
    have hcard_le : (Finset.univ.filter fun t : Fin m → Fin N =>
        mingapM (H_grid F' t) ≤ γ0).card ≤ Ddeg * N ^ (m - 1) := by
      calc (Finset.univ.filter fun t : Fin m → Fin N => mingapM (H_grid F' t) ≤ γ0).card
          ≤ (Finset.univ.filter fun t : Fin m → Fin N => mingapM (H_grid F0.1 t) < γF F0).card := by
            refine Finset.card_le_card fun t ht => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hgap := abs_mingapM_sub_le hr (hH_herm F' hF'_herm t) (hH_herm F0.1 F0.2.1 t)
              (hweyl_frob (hH_herm F' hF'_herm t) (hH_herm F0.1 F0.2.1 t))
            have hd := hdiff_lt t
            rw [abs_le] at hgap
            linarith
        _ ≤ Ddeg * N ^ (m - 1) := hγF_card F0
    unfold ravg
    rw [Finset.sum_boole]
    have hcard_fun : (Fintype.card (Fin m → Fin N) : ℝ) = (N : ℝ) ^ m := by
      simp [Fintype.card_fin]
    rw [hcard_fun]
    have hleR : ((Finset.univ.filter fun t : Fin m → Fin N =>
      mingapM (H_grid F' t) ≤ γ0).card : ℝ) ≤
        (Ddeg : ℝ) * (N : ℝ) ^ (m - 1) := by exact_mod_cast hcard_le
    have hpowR : (N : ℝ) ^ m = (N : ℝ) * (N : ℝ) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ']
    calc ((N : ℝ) ^ m)⁻¹ *
          ((Finset.univ.filter fun t : Fin m → Fin N => mingapM (H_grid F' t) ≤ γ0).card : ℝ)
        ≤ ((N : ℝ) ^ m)⁻¹ * ((Ddeg : ℝ) * (N : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hleR (by positivity)
      _ = (Ddeg : ℝ) / (N : ℝ) := by
          rw [hpowR]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          have hp_ne : (N : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hN_ne
          field_simp [hN_ne, hp_ne]
      _ ≤ η / 4 := hN_ratio
  · -- `K_set` is empty: any `γ0 = 1` works vacuously.
    refine ⟨N, 1, hN_pos, zero_lt_one, ?_⟩
    intro F h1 h2 h3
    exact False.elim (hKne ⟨F, h1, h2, h3⟩)


/- ### 5.4 Covariance Selection (Lemma 4.2) -/

/-- Flatten a matrix into a vector on `Fin r × Fin r`. -/
def matVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Fin r × Fin r → ℂ :=
  fun p => M p.1 p.2

/-- Frobenius inner product equals `dotProduct (star (matVec A)) (matVec B)`
and `(Aᴴ * B).trace`. -/
lemma dotProduct_matVec_eq_trace {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) :
    dotProduct (star (matVec A)) (matVec B) = (Aᴴ * B).trace := by
  simp only [dotProduct, Pi.star_apply, matVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma tracelessProj_self_adjoint {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (A B : Matrix (Fin r) (Fin r) ℂ) :
    ((tracelessProj R A)ᴴ * B).trace = (Aᴴ * tracelessProj R B).trace := by
  have hRh : Rᴴ = R := hR.1.eq
  have hRR : R * R = R := hR.2.1
  have h1 : (tracelessProj R A)ᴴ = R * Aᴴ * R - ((1 / 2 : ℂ) * star (R * A * R).trace) • R := by
    unfold tracelessProj
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, hRh, Matrix.mul_assoc, star_mul']
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf, mul_comm, Matrix.mul_assoc]
  have htr_conj : star (R * A * R).trace = (R * Aᴴ * R).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh,
      Matrix.mul_assoc]
  rw [h1, htr_conj, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  unfold tracelessProj
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hterm1 : (R * Aᴴ * R * B).trace = (Aᴴ * (R * B * R)).trace := by
    calc (R * Aᴴ * R * B).trace = (R * (Aᴴ * R * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Aᴴ * R * B) * R).trace := Matrix.trace_mul_comm _ _
      _ = (Aᴴ * (R * B * R)).trace := by simp only [Matrix.mul_assoc]
  have hterm2 : (R * Aᴴ * R).trace * (R * B).trace = (R * B * R).trace * (Aᴴ * R).trace := by
    have hA : (R * Aᴴ * R).trace = (Aᴴ * R).trace := by
      rw [Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]
    have hB : (R * B * R).trace = (R * B).trace := by
      rw [Matrix.trace_mul_cycle, hRR]
    rw [hA, hB, mul_comm]
  rw [hterm1]
  linear_combination -(1 / 2 : ℂ) * hterm2

lemma tracelessProj_idem {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (A : Matrix (Fin r) (Fin r) ℂ) :
    tracelessProj R (tracelessProj R A) = tracelessProj R A := by
  have hRR : R * R = R := hR.2.1
  have hRtr : R.trace = 2 := hR.2.2
  have hRDR : R * tracelessProj R A * R = tracelessProj R A := by
    unfold tracelessProj
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : R * (R * A * R) * R = R * A * R := by
      calc R * (R * A * R) * R = (R * R) * A * (R * R) := by simp only [Matrix.mul_assoc]
        _ = R * A * R := by rw [hRR]
    have h2 : R * R * R = R := by rw [hRR, hRR]
    rw [h1, h2]
  have htr0 : (tracelessProj R A).trace = 0 := by
    unfold tracelessProj
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hRtr]
    ring
  change R * tracelessProj R A * R - ((1 / 2 : ℂ) * (R * tracelessProj R A * R).trace) • R =
    tracelessProj R A
  rw [hRDR, htr0, mul_zero, zero_smul, sub_zero]

lemma ravg_pow_four_ge {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (ravg g) ^ 4 ≤ ravg (fun x => (g x) ^ 4) := by
  have hcs : ∀ f : α → ℝ, (ravg f) ^ 2 ≤ ravg (fun x => (f x) ^ 2) := by
    intro f
    unfold ravg
    have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [mul_pow]
    have h2 : ((Fintype.card α : ℝ)⁻¹) ^ 2 * (∑ x : α, f x) ^ 2 ≤
        ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((Fintype.card α : ℝ) * ∑ x : α, f x ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((Fintype.card α : ℝ) * ∑ x : α, f x ^ 2) =
        (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x ^ 2 := by
      field_simp [hN.ne']
    linarith
  have h1 : (ravg g) ^ 2 ≤ ravg (fun x => (g x) ^ 2) := hcs g
  have h2 : (ravg (fun x => (g x) ^ 2)) ^ 2 ≤ ravg (fun x => ((g x) ^ 2) ^ 2) := hcs (fun x =>
    (g x) ^ 2)
  have hnn : 0 ≤ ravg g :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hg x)
  have hsq : ((ravg g) ^ 2) ^ 2 ≤ (ravg (fun x => (g x) ^ 2)) ^ 2 :=
    sq_le_sq' (by nlinarith) h1
  have hrew : (fun x : α => ((g x) ^ 2) ^ 2) = fun x => (g x) ^ 4 := by funext x; ring
  rw [hrew] at h2
  nlinarith

/-- Lemma 4.2 (Covariance selection): fixed-length padded version using
`sherman_morrison_potential_step`. -/
lemma covariance_selection {G α : Type*} [Fintype G] [Nonempty G] [Nonempty α]
    {r : ℕ} (V : α → G → Matrix (Fin r) (Fin r) ℂ)
    (hV_frob : ∀ a d, frobSq (V a d) ≤ 1)
    {q0 ν : ℝ} (_hq0 : 0 < q0) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hdetect : ∀ (Q : G → Prop) [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ),
      q0 ≤ ravg (fun d => if Q d then (1 : ℝ) else 0) →
      (∀ d, Q d → IsRankTwoProj (R d)) →
      ∃ a : α, ν < ravg (fun d => if Q d then frobNorm (tracelessProj (R d) (V a d)) else 0))
    (hSM : ∀ (T : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ), T.IsHermitian →
      (∀ x, 0 ≤ (dotProduct (star x) (T *ᵥ x)).re) →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ (v : Fin r × Fin r → ℂ), ∑ i, ‖v i‖ ^ 2 ≤ 1 →
      let Vm : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ := Matrix.of (fun i j => v i * star (v j))
      let A : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ := T + (t : ℂ) • 1
      let A' : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ := T + Vm + (t : ℂ) • 1
      ∃ (hA : A.IsHermitian) (hA' : A'.IsHermitian),
        0 ≤ (Fintype.card (Fin r × Fin r) : ℝ) - t * (hA.cfc (·⁻¹)).trace.re ∧
        (Fintype.card (Fin r × Fin r) : ℝ) - t * (hA.cfc (·⁻¹)).trace.re ≤
          (Fintype.card (Fin r × Fin r) : ℝ) ∧
        0 ≤ t * ((hA.cfc (·⁻¹)).trace.re - (hA'.cfc (·⁻¹)).trace.re) ∧
        (∀ u, (dotProduct (star u) (A *ᵥ u)).re ≤ 2 * t →
          ‖dotProduct (star u) v‖ ^ 4 / 8 ≤
            t * ((hA.cfc (·⁻¹)).trace.re - (hA'.cfc (·⁻¹)).trace.re))) :
    let m_max := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
    ∃ a : Fin m_max → α,
      ravg (fun d : G =>
        @ite ℝ (∃ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R ∧
          ∑ i : Fin m_max, frobSq (tracelessProj R (V (a i) d)) ≤ ν ^ 2)
          (Classical.propDecidable _) 1 0) < q0 := by
  classical
  intro m_max
  let t : ℝ := ν ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos hν
  have ht_le : t ≤ 1 := by dsimp only [t]; nlinarith
  let rankOne : (Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
    fun v => Matrix.of (fun i j => v i * star (v j))
  let T_of : ∀ (k : ℕ), (Fin k → α) → G → Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
    fun k a d => ∑ i : Fin k, rankOne (matVec (V (a i) d))
  have hT_herm : ∀ (k : ℕ) (a : Fin k → α) (d : G), (T_of k a d).IsHermitian := by
    intro k a d
    change (∑ i : Fin k, rankOne (matVec (V (a i) d)))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext p q; simp [rankOne, Matrix.conjTranspose_apply, mul_comm]
  have hT_quad : ∀ (k : ℕ) (a : Fin k → α) (d : G) (x : Fin r × Fin r → ℂ),
      (dotProduct (star x) (T_of k a d *ᵥ x)).re =
        ∑ i : Fin k, ‖dotProduct (star (matVec (V (a i) d))) x‖ ^ 2 := by
    intro k a d x
    simp only [T_of, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v := matVec (V (a i) d)
    have hq : dotProduct (star x) (rankOne v *ᵥ x) = ((‖dotProduct (star v) x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, Pi.star_apply]
      have h1 : ∑ p, star (x p) * ∑ q, v p * star (v q) * x q =
          (∑ p, star (x p) * v p) * (∑ q, star (v q) * x q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [h1]
      have h2 : ∑ p, star (x p) * v p = star (∑ q, star (v q) * x q) := by
        simp only [star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [h2, star_mul_self_eq_norm_sq]
    rw [hq, Complex.ofReal_re]
  have hT_psd : ∀ (k : ℕ) (a : Fin k → α) (d : G) (x : Fin r × Fin r → ℂ),
      0 ≤ (dotProduct (star x) (T_of k a d *ᵥ x)).re := fun k a d x => by
    rw [hT_quad]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA_herm : ∀ (k : ℕ) (a : Fin k → α) (d : G),
      (T_of k a d + (t : ℂ) • (1 : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ)).IsHermitian := by
    intro k a d
    change (T_of k a d + (t : ℂ) • 1)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (hT_herm k a d).eq, Complex.star_def, Complex.conj_ofReal]
  let Psi_pt : ∀ (k : ℕ), (Fin k → α) → G → ℝ := fun k a d =>
    (Fintype.card (Fin r × Fin r) : ℝ) - t * ((hA_herm k a d).cfc (·⁻¹)).trace.re
  let Psi : ∀ (k : ℕ), (Fin k → α) → ℝ := fun k a => ravg (Psi_pt k a)
  let isBad : ∀ (k : ℕ), (Fin k → α) → G → Prop := fun k a d =>
    ∃ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R ∧
      ∑ i : Fin k, frobSq (tracelessProj R (V (a i) d)) ≤ t
  have hPsi_bounds : ∀ (k : ℕ) (a : Fin k → α) (d : G),
      0 ≤ Psi_pt k a d ∧ Psi_pt k a d ≤ (r : ℝ) ^ 2 := by
    intro k a d
    have hv0 : ∑ i : Fin r × Fin r, ‖(0 : Fin r × Fin r → ℂ) i‖ ^ 2 ≤ 1 := by simp
    obtain ⟨hA, _, h0, hle, _, _⟩ :=
      hSM (T_of k a d) (hT_herm k a d) (hT_psd k a d) ht_pos ht_le 0 hv0
    have hcard : (Fintype.card (Fin r × Fin r) : ℝ) = (r : ℝ) ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_fin, sq]
    have heq : Psi_pt k a d = (Fintype.card (Fin r × Fin r) : ℝ) - t * (hA.cfc (·⁻¹)).trace.re :=
      rfl
    rw [heq]
    exact ⟨h0, hle.trans (le_of_eq hcard)⟩
  -- Main induction: at each step `k`, either `ravg (isBad k a) < q0` or `Psi k a ≥ k * ν^4 / 8`.
  have hind : ∀ k : ℕ, ∃ a : Fin k → α,
      ravg (fun d => if isBad k a d then (1 : ℝ) else 0) < q0 ∨
      (k : ℝ) * (ν ^ 4 / 8) ≤ Psi k a := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Or.inr ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun d _ => (hPsi_bounds 0 Fin.elim0 d).1)
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      rcases ha with hdone | hpsi
      · -- Already below `q0`: pad with arbitrary `a0 : α`.
        obtain ⟨a0⟩ := ‹Nonempty α›
        let a' : Fin (k + 1) → α := Fin.snoc a a0
        refine ⟨a', Or.inl ?_⟩
        refine lt_of_le_of_lt ?_ hdone
        unfold ravg
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ =>
          ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          obtain ⟨R, hR, hsum⟩ := h1
          refine ⟨R, hR, ?_⟩
          have hle : ∑ i : Fin k, frobSq (tracelessProj R (V (a i) d)) ≤
              ∑ i : Fin (k + 1), frobSq (tracelessProj R (V (a' i) d)) := by
            rw [Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin k, a' i.castSucc = a i := fun i => by simp [a']
            simp_rw [hcast]
            have hnn : 0 ≤ frobSq (tracelessProj R (V (a' (Fin.last k)) d)) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
          exact hle.trans hsum
        · norm_num
        · exact le_rfl
      · by_cases hlt : ravg (fun d => if isBad k a d then (1 : ℝ) else 0) < q0
        · obtain ⟨a0⟩ := ‹Nonempty α›
          let a' : Fin (k + 1) → α := Fin.snoc a a0
          refine ⟨a', Or.inl (lt_of_le_of_lt ?_ hlt)⟩
          unfold ravg
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ =>
            ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨R, hR, hsum⟩ := h1
            refine ⟨R, hR, ?_⟩
            rw [Fin.sum_univ_castSucc] at hsum
            have hcast : ∀ i : Fin k, a' i.castSucc = a i := fun i => by simp [a']
            simp_rw [hcast] at hsum
            have hnn : 0 ≤ frobSq (tracelessProj R (V (a' (Fin.last k)) d)) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
          · norm_num
          · exact le_rfl
        · push Not at hlt
          -- Pick a witness rank-2 projection `R d` for each bad `d`.
          let R : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
            if h : isBad k a d then Classical.choose h else 0
          have hR_spec : ∀ d, isBad k a d →
              IsRankTwoProj (R d) ∧ ∑ i : Fin k, frobSq (tracelessProj (R d) (V (a i) d)) ≤ t := by
            intro d hd
            simp only [R, dite_eq_left hd]
            exact Classical.choose_spec hd
          obtain ⟨a_new, ha_new⟩ := hdetect (isBad k a) R hlt (fun d hd => (hR_spec d hd).1)
          let a' : Fin (k + 1) → α := Fin.snoc a a_new
          refine ⟨a', Or.inr ?_⟩
          -- Pointwise potential gain via `hSM`.
          have hT_step : ∀ d : G,
              T_of (k + 1) a' d = T_of k a d + rankOne (matVec (V a_new d)) := by
            intro d
            simp only [T_of, Fin.sum_univ_castSucc, a', Fin.snoc_castSucc, Fin.snoc_last]
          have hgain : ∀ d : G,
              (if isBad k a d then frobNorm (tracelessProj (R d) (V a_new d)) else 0) ^ 4 / 8 ≤
                Psi_pt (k + 1) a' d - Psi_pt k a d := by
            intro d
            have hv_norm : ∑ p : Fin r × Fin r, ‖matVec (V a_new d) p‖ ^ 2 ≤ 1 := by
              rw [Fintype.sum_prod_type]; exact hV_frob a_new d
            obtain ⟨hA, hA', _, _, hdiff_nn, hstep_lb⟩ :=
              hSM (T_of k a d) (hT_herm k a d) (hT_psd k a d) ht_pos ht_le (matVec (V a_new d))
                hv_norm
            have hdiff_eq : Psi_pt (k + 1) a' d - Psi_pt k a d =
                t * ((hA.cfc (·⁻¹)).trace.re - (hA'.cfc (·⁻¹)).trace.re) := by
              have hA'_eq : T_of (k + 1) a' d + (t : ℂ) • 1 =
                  T_of k a d + rankOne (matVec (V a_new d)) + (t : ℂ) • 1 := by
                rw [hT_step d]
              have htr_eq : ((hA_herm (k + 1) a' d).cfc (·⁻¹)).trace.re =
                (hA'.cfc (·⁻¹)).trace.re := by
                have hcast : ∀ {M N : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ}
                    (hM : M.IsHermitian) (hN : N.IsHermitian), M = N →
                    (hM.cfc (·⁻¹)).trace.re = (hN.cfc (·⁻¹)).trace.re := by
                  intro M N hM hN hMN; subst hMN; rfl
                exact hcast (hA_herm (k + 1) a' d) hA' hA'_eq
              dsimp only [Psi_pt]
              rw [htr_eq]
              have htrA : ((hA_herm k a d).cfc (·⁻¹)).trace.re = (hA.cfc (·⁻¹)).trace.re := by
                have hcast : ∀ {M : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ}
                    (hM hN : M.IsHermitian), (hM.cfc (·⁻¹)).trace.re = (hN.cfc (·⁻¹)).trace.re :=
                  fun _ _ => rfl
                exact hcast _ _
              rw [htrA]; ring
            rw [hdiff_eq]
            by_cases hbd : isBad k a d
            · rw [ite_eq_left hbd]
              set D := tracelessProj (R d) (V a_new d)
              by_cases hD0 : frobNorm D = 0
              · rw [hD0]; norm_num; exact hdiff_nn
              · have hD_pos : 0 < frobNorm D :=
                  lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
                let u : Fin r × Fin r → ℂ := (((frobNorm D)⁻¹ : ℝ) : ℂ) • matVec D
                have hu_norm : ∑ p : Fin r × Fin r, ‖u p‖ ^ 2 = 1 := by
                  simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), mul_pow, ← Finset.mul_sum,
                    Fintype.sum_prod_type]
                  have hfsq : ∑ x : Fin r, ∑ y : Fin r, ‖matVec D (x, y)‖ ^ 2 = frobNorm D ^ 2 := by
                    dsimp only [frobNorm, matVec]
                    have hDnn : 0 ≤ frobSq D :=
                      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                    rw [Real.sq_sqrt hDnn]
                    rfl
                  rw [hfsq, ← mul_pow, inv_mul_cancel₀ hD_pos.ne', one_pow]
                have hu_A : (dotProduct (star u) ((T_of k a d + (t : ℂ) • 1) *ᵥ u)).re ≤ 2 * t := by
                  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
                    Complex.add_re, hT_quad]
                  have hterm2 : (dotProduct (star u) ((t : ℂ) • u)).re = t := by
                    have h1 : dotProduct (star u) ((t : ℂ) • u) =
                        (t : ℂ) * ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
                      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
                        Complex.ofReal_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun p _ => by
                        rw [← star_mul_self_eq_norm_sq (u p)]; ring
                    rw [h1, hu_norm]; simp
                  rw [hterm2]
                  have hterm1 : ∑ i : Fin k, ‖dotProduct (star (matVec (V (a i) d))) u‖ ^ 2 ≤ t :=
                    by
                    calc ∑ i : Fin k, ‖dotProduct (star (matVec (V (a i) d))) u‖ ^ 2
                        ≤ ∑ i : Fin k, frobSq (tracelessProj (R d) (V (a i) d)) := by
                          refine Finset.sum_le_sum fun i _ => ?_
                          have hdot : dotProduct (star (matVec (V (a i) d))) u =
                              (((frobNorm D)⁻¹ : ℝ) : ℂ) *
                                ((V (a i) d)ᴴ * D).trace := by
                            simp only [u, dotProduct_smul, smul_eq_mul, dotProduct_matVec_eq_trace]
                          have hself : ((V (a i) d)ᴴ * D).trace =
                              ((tracelessProj (R d) (V (a i) d))ᴴ * D).trace := by
                            dsimp only [D]
                            rw [tracelessProj_self_adjoint (hR_spec d hbd).1 (V (a i) d)
                              (tracelessProj (R d) (V a_new d)),
                              tracelessProj_idem (hR_spec d hbd).1 (V a_new d)]
                          rw [hdot, hself, ← dotProduct_matVec_eq_trace]
                          -- Cauchy-Schwarz: `|⟨D_R V_i, D⟩|^2 ≤ frobSq (D_R V_i) * frobSq D`
                          have hcs : ‖dotProduct (star (matVec (tracelessProj (R d) (V (a i) d))))
                            (matVec D)‖ ^ 2 ≤
                              frobSq (tracelessProj (R d) (V (a i) d)) * frobNorm D ^ 2 := by
                            have hle1 : ‖dotProduct (star (matVec (tracelessProj (R d) (V (a i)
                              d)))) (matVec D)‖ ≤
                                ∑ p : Fin r × Fin r,
                                  ‖matVec (tracelessProj (R d) (V (a i) d)) p‖ * ‖matVec D p‖ := by
                              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by simp)
                            have hnn1 : 0 ≤ ∑ p : Fin r × Fin r,
                              ‖matVec (tracelessProj (R d) (V (a i) d)) p‖ * ‖matVec D p‖ :=
                              Finset.sum_nonneg fun _ _ =>
                                mul_nonneg (norm_nonneg _) (norm_nonneg _)
                            have hsq1 : ‖dotProduct (star (matVec (tracelessProj (R d) (V (a i)
                              d)))) (matVec D)‖ ^ 2 ≤
                                (∑ p : Fin r × Fin r,
                                  ‖matVec (tracelessProj (R d) (V (a i) d)) p‖ *
                                    ‖matVec D p‖) ^ 2 :=
                              sq_le_sq' (by linarith [norm_nonneg (dotProduct (star (matVec
                                (tracelessProj (R d) (V (a i) d)))) (matVec D))]) hle1
                            have hcs2 := hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                              (fun p : Fin r × Fin r =>
                                ‖matVec (tracelessProj (R d) (V (a i) d)) p‖)
                              (fun p : Fin r × Fin r => ‖matVec D p‖))
                            have hfsq1 : ∑ p : Fin r × Fin r,
                              ‖matVec (tracelessProj (R d) (V (a i) d)) p‖ ^ 2 =
                                frobSq (tracelessProj (R d) (V (a i) d)) := by
                              rw [Fintype.sum_prod_type]; rfl
                            have hfsq2 : ∑ p : Fin r × Fin r, ‖matVec D p‖ ^ 2 = frobNorm D ^ 2 :=
                              by
                              rw [Fintype.sum_prod_type]; dsimp only [frobNorm]
                              rw [Real.sq_sqrt (by unfold frobSq; exact Finset.sum_nonneg fun _ _
                                => Finset.sum_nonneg fun _ _ => sq_nonneg _)]; rfl
                            rwa [hfsq1, hfsq2] at hcs2
                          rw [norm_mul, Complex.norm_real,
                            Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), mul_pow]
                          calc ((frobNorm D)⁻¹) ^ 2 *
                                ‖dotProduct (star (matVec (tracelessProj (R d) (V (a i) d))))
                                  (matVec D)‖ ^ 2
                              ≤ ((frobNorm D)⁻¹) ^ 2 * (frobSq (tracelessProj (R d) (V (a i) d)) *
                                frobNorm D ^ 2) :=
                                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
                            _ = frobSq (tracelessProj (R d) (V (a i) d)) := by
                                field_simp [hD_pos.ne']
                      _ ≤ t := (hR_spec d hbd).2
                  linarith
                have huv_eq : ‖dotProduct (star u) (matVec (V a_new d))‖ = frobNorm D := by
                  have h1 : dotProduct (star u) (matVec (V a_new d)) =
                      (((frobNorm D)⁻¹ : ℝ) : ℂ) * (Dᴴ * V a_new d).trace := by
                    rw [← dotProduct_matVec_eq_trace]
                    simp only [u, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
                      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p _ => by ring
                  have h2 : (Dᴴ * V a_new d).trace = (Dᴴ * D).trace := by
                    dsimp only [D]
                    rw [tracelessProj_self_adjoint (hR_spec d hbd).1 (V a_new d) (V a_new d)]
                    rw [← tracelessProj_idem (hR_spec d hbd).1 (V a_new d)]
                    rw [← tracelessProj_self_adjoint (hR_spec d hbd).1 (V a_new d)
                      (tracelessProj (R d) (V a_new d))]
                    rw [tracelessProj_idem (hR_spec d hbd).1 (V a_new d)]
                  have h3 : (Dᴴ * D).trace = ((frobNorm D ^ 2 : ℝ) : ℂ) := by
                    rw [← dotProduct_matVec_eq_trace]
                    simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq,
                      ← Complex.ofReal_sum, Fintype.sum_prod_type]
                    congr 1; dsimp only [frobNorm]
                    have hDnn : 0 ≤ frobSq D :=
                      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                    rw [Real.sq_sqrt hDnn]; rfl
                  rw [h1, h2, h3, ← Complex.ofReal_mul, Complex.norm_real,
                    Real.norm_of_nonneg (by positivity)]
                  field_simp [hD_pos.ne']
                have hlb := hstep_lb u hu_A
                rwa [huv_eq] at hlb
            · rw [ite_eq_right hbd]; norm_num; exact hdiff_nn
          -- Average `hgain` over `d : G` and apply `ravg_pow_four_ge`.
          let g_fun : G → ℝ := fun d =>
            if isBad k a d then frobNorm (tracelessProj (R d) (V a_new d)) else 0
          have hg_nn : ∀ d, 0 ≤ g_fun d := fun d => by
            dsimp only [g_fun]; split_ifs
            · exact Real.sqrt_nonneg _
            · exact le_rfl
          have havg_gain : ravg (fun d => (g_fun d) ^ 4 / 8) ≤ Psi (k + 1) a' - Psi k a := by
            have hsub : Psi (k + 1) a' - Psi k a = ravg (fun d =>
              Psi_pt (k + 1) a' d - Psi_pt k a d) := by
              unfold Psi ravg; rw [← mul_sub, ← Finset.sum_sub_distrib]
            rw [hsub]
            unfold ravg
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hgain d)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hdiv8 : ravg (fun d => (g_fun d) ^ 4 / 8) = ravg (fun d => (g_fun d) ^ 4) / 8 := by
            unfold ravg; simp only [div_eq_mul_inv, ← Finset.sum_mul]; ring
          have hjensen := ravg_pow_four_ge g_fun hg_nn
          have hν4 : ν ^ 4 ≤ (ravg g_fun) ^ 4 := by
            have hlt' : ν ≤ ravg g_fun := le_of_lt ha_new
            exact pow_le_pow_left₀ hν.le hlt' 4
          push_cast
          linarith
  -- Instantiate at `m_max`.
  obtain ⟨a, ha⟩ := hind m_max
  rcases ha with hdone | hpsi
  · exact ⟨a, hdone⟩
  · exfalso
    have hpsi_le : Psi m_max a ≤ (r : ℝ) ^ 2 := by
      unfold Psi ravg
      have hN : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card G : ℝ)⁻¹ * ∑ d : G, Psi_pt m_max a d
          ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _d : G, (r : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ =>
              (hPsi_bounds m_max a d).2) (by positivity)
        _ = (r : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hN.ne']
    have hm_gt : 8 * (r : ℝ) ^ 2 / ν ^ 4 < (m_max : ℝ) := by
      dsimp only [m_max]; push_cast
      linarith [Nat.le_ceil (8 * (r : ℝ) ^ 2 / ν ^ 4)]
    have hmul : (r : ℝ) ^ 2 < (m_max : ℝ) * (ν ^ 4 / 8) := by
      have hpos : (0 : ℝ) < ν ^ 4 / 8 := by positivity
      have := (div_lt_iff₀ (pow_pos hν 4)).mp hm_gt
      linarith
    linarith


/- ### 5.5 Anticommuting Plane Unitaries (Lemma 4.1 Helper) -/

/-- For any rank-2 orthogonal projection `R`, there exist unitaries `A, B` that preserve `R`
(`A * R * Aᴴ = R`, `B * R * Bᴴ = R`), commute with `R`, and satisfy `(A * B + B * A) * R = 0`. -/
lemma exists_anticommuting_plane_unitaries {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) :
    ∃ A B : Matrix.unitaryGroup (Fin r) ℂ,
      (A : Matrix (Fin r) (Fin r) ℂ) * R = R * (A : Matrix (Fin r) (Fin r) ℂ) ∧
      (B : Matrix (Fin r) (Fin r) ℂ) * R = R * (B : Matrix (Fin r) (Fin r) ℂ) ∧
      ((A : Matrix (Fin r) (Fin r) ℂ) * (B : Matrix (Fin r) (Fin r) ℂ) +
       (B : Matrix (Fin r) (Fin r) ℂ) * (A : Matrix (Fin r) (Fin r) ℂ)) * R = 0 := by
  have hRh : R.IsHermitian := hR.1
  have hRR : R * R = R := hR.2.1
  have hRtr : R.trace = 2 := hR.2.2
  let Q : Matrix (Fin r) (Fin r) ℂ := (hRh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hQQh : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hRh.eigenvectorUnitary
  have hQhQ : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hRh.eigenvectorUnitary
  have hR_spec : R = Q * Matrix.diagonal (fun i : Fin r => (hRh.eigenvalues i : ℂ)) * Qᴴ := by
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hRh.spectral_theorem
  have heig01 : ∀ i : Fin r, hRh.eigenvalues i = 0 ∨ hRh.eigenvalues i = 1 := by
    intro i
    have hdiag : Matrix.diagonal (fun k : Fin r =>
      (hRh.eigenvalues k : ℂ) * (hRh.eigenvalues k : ℂ)) =
        Matrix.diagonal (fun k : Fin r => (hRh.eigenvalues k : ℂ)) := by
      have h1 : Qᴴ * (R * R) * Q = Qᴴ * R * Q := by rw [hRR]
      have h2 : Qᴴ * R * Q = Matrix.diagonal (fun k : Fin r => (hRh.eigenvalues k : ℂ)) := by
        conv_lhs => rw [hR_spec]
        calc Qᴴ * (Q * Matrix.diagonal (fun k => (hRh.eigenvalues k : ℂ)) * Qᴴ) * Q
            = (Qᴴ * Q) * Matrix.diagonal (fun k => (hRh.eigenvalues k : ℂ)) * (Qᴴ * Q) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
      have h3 : Qᴴ * (R * R) * Q =
          Matrix.diagonal (fun k : Fin r => (hRh.eigenvalues k : ℂ) * (hRh.eigenvalues k : ℂ)) := by
        calc Qᴴ * (R * R) * Q = (Qᴴ * R * Q) * (Qᴴ * R * Q) := by
              calc Qᴴ * (R * R) * Q = Qᴴ * R * (Q * Qᴴ) * R * Q := by
                    rw [hQQh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (hRh.eigenvalues k : ℂ)) *
              Matrix.diagonal (fun k => (hRh.eigenvalues k : ℂ)) := by rw [h2]
          _ = _ := Matrix.diagonal_mul_diagonal _ _
      rw [← h3, h1, h2]
    have hi := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hR_eq : hRh.eigenvalues i * hRh.eigenvalues i = hRh.eigenvalues i := by
      exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_mul] using hi)
    rcases mul_eq_zero.mp (by linear_combination hR_eq : hRh.eigenvalues i *
      (hRh.eigenvalues i - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Fin r) := Finset.univ.filter (fun i => hRh.eigenvalues i = 1)
  have hS_card : S.card = 2 := by
    have htr : R.trace = (S.card : ℂ) := by
      conv_lhs => rw [hR_spec]
      rw [Matrix.trace_mul_cycle, hQhQ, Matrix.one_mul, Matrix.trace_diagonal]
      have hsum : ∑ i : Fin r, (hRh.eigenvalues i : ℂ) = ∑ i : Fin r,
        if i ∈ S then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases heig01 i with h0 | h1
        · have hnot : i ∉ S := by simp [S, h0]
          rw [ite_eq_right hnot, h0]; simp
        · have hmem : i ∈ S := by simp [S, h1]
          rw [ite_eq_left hmem, h1]; simp
      rw [hsum, Finset.sum_boole]
      simp
    have h2 : (S.card : ℂ) = 2 := htr.symm.trans hRtr
    exact_mod_cast h2
  obtain ⟨i1, i2, hne, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hi1_mem : i1 ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self i1 {i2}
  have hi2_mem : i2 ∈ S :=
    by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i2)
  have hi1 : hRh.eigenvalues i1 = 1 := (Finset.mem_filter.mp hi1_mem).2
  have hi2 : hRh.eigenvalues i2 = 1 := (Finset.mem_filter.mp hi2_mem).2
  have hother : ∀ i : Fin r, i ≠ i1 → i ≠ i2 → hRh.eigenvalues i = 0 := by
    intro i h1 h2
    rcases heig01 i with h0 | hone
    · exact h0
    · exfalso
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hone⟩
      rw [hS_eq] at hmem
      simp [h1, h2] at hmem
  let DA : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i => if i = i2 then (-1 : ℂ) else 1)
  let σ : Equiv.Perm (Fin r) := Equiv.swap i1 i2
  let DB : Matrix (Fin r) (Fin r) ℂ := Matrix.of (fun i j => if i = σ j then (1 : ℂ) else 0)
  have hDA_unit : DAᴴ * DA = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DA, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (by simp)]
      split_ifs <;> simp
    · rw [Finset.sum_eq_zero]
      · simp [hab]
      · intro x _; by_cases hxa : x = a
        · subst hxa; simp [hab]
        · simp [hxa]
  have hDB_unit : DBᴴ * DB = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DB, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a) (fun x _ hxa => by simp [hxa]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp
    · have : σ a ≠ σ b := fun h => hab (σ.injective h)
      simp [hab, this]
  let A_mat : Matrix (Fin r) (Fin r) ℂ := Q * DA * Qᴴ
  let B_mat : Matrix (Fin r) (Fin r) ℂ := Q * DB * Qᴴ
  have hA_mem : A_mat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Q * DA * Qᴴ)ᴴ * (Q * DA * Qᴴ) = 1
    calc (Q * DA * Qᴴ)ᴴ * (Q * DA * Qᴴ)
        = Q * DAᴴ * (Qᴴ * Q) * DA * Qᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Q * (DAᴴ * DA) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDA_unit, Matrix.mul_one, hQQh]
  have hB_mem : B_mat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Q * DB * Qᴴ)ᴴ * (Q * DB * Qᴴ) = 1
    calc (Q * DB * Qᴴ)ᴴ * (Q * DB * Qᴴ)
        = Q * DBᴴ * (Qᴴ * Q) * DB * Qᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Q * (DBᴴ * DB) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDB_unit, Matrix.mul_one, hQQh]
  let DR : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i => (hRh.eigenvalues i : ℂ))
  have hDA_DR : DA * DR = DR * DA := by
    dsimp only [DA, DR]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hDB_DR : DB * DR = DR * DB := by
    ext a b
    simp only [Matrix.mul_apply, DB, DR, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (by simp)]
    rw [Finset.sum_eq_single a (fun x _ hxa => by simp [Ne.symm hxa]) (by simp)]
    simp only [↓reduceIte]
    by_cases hab : a = σ b
    · rw [ite_eq_left hab, mul_one, one_mul, hab]
      by_cases hb1 : b = i1
      · subst hb1; simp [σ, hi1, hi2]
      · by_cases hb2 : b = i2
        · subst hb2; simp [σ, hi1, hi2]
        · have : σ b = b := Equiv.swap_apply_of_ne_of_ne hb1 hb2
          rw [this]
    · simp [hab]
  have hanti_D : (DA * DB + DB * DA) * DR = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.add_apply, DR, Matrix.diagonal_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (by simp)]
    simp only [↓reduceIte]
    by_cases hb1 : b = i1
    · rw [hb1, hi1]
      simp only [DA, DB, Matrix.diagonal_apply, Matrix.of_apply, Complex.ofReal_one, mul_one]
      rw [Finset.sum_eq_single a (fun x _ hxa => by simp [Ne.symm hxa]) (by simp)]
      rw [Finset.sum_eq_single i1 (fun x _ hxb => by simp [hxb]) (by simp)]
      simp only [↓reduceIte, mul_one, σ, Equiv.swap_apply_left, hne]
      by_cases ha : a = i2 <;> simp [ha]
    · by_cases hb2 : b = i2
      · rw [hb2, hi2]
        simp only [DA, DB, Matrix.diagonal_apply, Matrix.of_apply, Complex.ofReal_one, mul_one]
        rw [Finset.sum_eq_single a (fun x _ hxa => by simp [Ne.symm hxa]) (by simp)]
        rw [Finset.sum_eq_single i2 (fun x _ hxb => by simp [hxb]) (by simp)]
        simp only [↓reduceIte, σ, Equiv.swap_apply_right]
        by_cases ha : a = i1
        · subst ha; simp [hne]
        · simp [ha]
      · rw [hother b hb1 hb2]; simp
  refine ⟨⟨A_mat, hA_mem⟩, ⟨B_mat, hB_mem⟩, ?_, ?_, ?_⟩
  · change A_mat * R = R * A_mat
    conv_lhs => rw [hR_spec]
    conv_rhs => rw [hR_spec]
    dsimp only [A_mat]
    calc Q * DA * Qᴴ * (Q * DR * Qᴴ)
        = Q * DA * (Qᴴ * Q) * DR * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (DA * DR) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (DR * DA) * Qᴴ := by rw [hDA_DR]
      _ = Q * DR * (Qᴴ * Q) * DA * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * DR * Qᴴ * (Q * DA * Qᴴ) := by simp only [Matrix.mul_assoc]
  · change B_mat * R = R * B_mat
    conv_lhs => rw [hR_spec]
    conv_rhs => rw [hR_spec]
    dsimp only [B_mat]
    calc Q * DB * Qᴴ * (Q * DR * Qᴴ)
        = Q * DB * (Qᴴ * Q) * DR * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (DB * DR) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (DR * DB) * Qᴴ := by rw [hDB_DR]
      _ = Q * DR * (Qᴴ * Q) * DB * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * DR * Qᴴ * (Q * DB * Qᴴ) := by simp only [Matrix.mul_assoc]
  · change (A_mat * B_mat + B_mat * A_mat) * R = 0
    conv_lhs => rw [hR_spec]
    dsimp only [A_mat, B_mat]
    have hAB : Q * DA * Qᴴ * (Q * DB * Qᴴ) = Q * (DA * DB) * Qᴴ := by
      calc Q * DA * Qᴴ * (Q * DB * Qᴴ)
          = Q * DA * (Qᴴ * Q) * DB * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = Q * (DA * DB) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hBA : Q * DB * Qᴴ * (Q * DA * Qᴴ) = Q * (DB * DA) * Qᴴ := by
      calc Q * DB * Qᴴ * (Q * DA * Qᴴ)
          = Q * DB * (Qᴴ * Q) * DA * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = Q * (DB * DA) * Qᴴ := by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hAB, hBA, ← Matrix.add_mul, ← Matrix.mul_add]
    calc Q * (DA * DB + DB * DA) * Qᴴ * (Q * DR * Qᴴ)
        = Q * (DA * DB + DB * DA) * (Qᴴ * Q) * DR * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * ((DA * DB + DB * DA) * DR) * Qᴴ :=
        by rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hanti_D, Matrix.mul_zero, Matrix.zero_mul]


/- ### 5.6 Plane Contradiction Step (Lemma 4.1 Linear-Algebra Core) -/

/-- Lift an `r × r` matrix `M` to act on the first coordinate of `Fin r × α`. -/
def liftFirst {r : ℕ} {α : Type*} [DecidableEq α] (M : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r × α) (Fin r × α) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0

lemma liftFirst_mul {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M N : Matrix (Fin r) (Fin r) ℂ) :
    liftFirst (α := α) M * liftFirst (α := α) N = liftFirst (α := α) (M * N) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, liftFirst, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hzx => by simp [Ne.symm hzx]) (by simp)]
    simp
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxy]
    · simp [hxz]

lemma liftFirst_conjTranspose {r : ℕ} {α : Type*} [DecidableEq α]
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (liftFirst (α := α) M)ᴴ = liftFirst (α := α) Mᴴ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.conjTranspose_apply, liftFirst, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma liftFirst_one {r : ℕ} {α : Type*} [DecidableEq α] :
    liftFirst (α := α) (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftFirst, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

lemma liftFirst_mem_unitary {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    liftFirst (α := α) (U : Matrix (Fin r) (Fin r) ℂ) ∈ Matrix.unitaryGroup (Fin r × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (liftFirst (U : Matrix (Fin r) (Fin r) ℂ))ᴴ * liftFirst (U : Matrix (Fin r) (Fin r) ℂ) = 1
  rw [liftFirst_conjTranspose, liftFirst_mul, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, liftFirst_one]

/-- Blockwise `tracelessProj R` on the first coordinate of a `(Fin r × α) × (Fin r × α)` matrix. -/
noncomputable def blockTraceless {r : ℕ} {α : Type*} (R : Matrix (Fin r) (Fin r) ℂ)
    (M : Matrix (Fin r × α) (Fin r × α) ℂ) : Matrix (Fin r × α) (Fin r × α) ℂ :=
  Matrix.of fun p q => tracelessProj R (Matrix.of fun a b => M (a, p.2) (b, q.2)) p.1 q.1

/-- For any unitary `A` commuting with rank-2 projection `R`,
`A₀ * (R₀ M R₀) * A₀ᴴ - R₀ M R₀ = A₀ * (blockTraceless R M) * A₀ᴴ - blockTraceless R M`. -/
lemma conj_block_eq_conj_traceless {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix (Fin r) (Fin r) ℂ}
    (A : Matrix.unitaryGroup (Fin r) ℂ)
    (hAR : (A : Matrix (Fin r) (Fin r) ℂ) * R = R * (A : Matrix (Fin r) (Fin r) ℂ))
    (M : Matrix (Fin r × α) (Fin r × α) ℂ) :
    let A0 := liftFirst (α := α) (A : Matrix (Fin r) (Fin r) ℂ)
    let R0 := liftFirst (α := α) R
    A0 * (R0 * M * R0) * A0ᴴ - R0 * M * R0 =
      A0 * blockTraceless R M * A0ᴴ - blockTraceless R M := by
  intro A0 R0
  have hARA : (A : Matrix (Fin r) (Fin r) ℂ) * R * (A : Matrix (Fin r) (Fin r) ℂ)ᴴ = R := by
    have hAA : (A : Matrix (Fin r) (Fin r) ℂ) * (A : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self A
    rw [hAR, Matrix.mul_assoc, hAA, Matrix.mul_one]
  -- Pointwise on each `(x, y)` block: `R * B * R = tracelessProj R B + c • R`, and `A * (c • R) *
  -- Aᴴ = c • R`.
  have hblock : ∀ (X : Matrix (Fin r × α) (Fin r × α) ℂ) (a b : Fin r) (x y : α),
      (A0 * X * A0ᴴ) (a, x) (b, y) =
        ((A : Matrix (Fin r) (Fin r) ℂ) * Matrix.of (fun u v => X (u, x) (v, y)) *
          (A : Matrix (Fin r) (Fin r) ℂ)ᴴ) a b := by
    intro X a b x y
    rw [liftFirst_conjTranspose]
    simp only [Matrix.mul_apply, A0, liftFirst, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y (fun z _ hzy => by simp [hzy]) (by simp)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single x (fun w _ hwx => by simp [Ne.symm hwx]) (by simp)]
    simp
  have hRMR : ∀ (a b : Fin r) (x y : α),
      (R0 * M * R0) (a, x) (b, y) =
        (R * Matrix.of (fun u v => M (u, x) (v, y)) * R) a b := by
    intro a b x y
    simp only [Matrix.mul_apply, R0, liftFirst, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y (fun z _ hzy => by simp [hzy]) (by simp)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single x (fun w _ hwx => by simp [Ne.symm hwx]) (by simp)]
    simp
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.sub_apply, hblock]
  let B : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun u v => M (u, x) (v, y)
  have h1 : Matrix.of (fun u v => (R0 * M * R0) (u, x) (v, y)) = R * B * R := by
    ext u v; exact hRMR u v x y
  have h2 : Matrix.of (fun u v => blockTraceless R M (u, x) (v, y)) = tracelessProj R B := by
    ext u v; rfl
  rw [h1, h2]
  have h3 : (R0 * M * R0) (a, x) (b, y) = (R * B * R) a b := hRMR a b x y
  have h4 : blockTraceless R M (a, x) (b, y) = tracelessProj R B a b := rfl
  rw [h3, h4]
  have hdecomp : R * B * R = tracelessProj R B + ((1 / 2 : ℂ) * (R * B * R).trace) • R := by
    unfold tracelessProj; abel
  rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hARA]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma norm_four_sub_sq_le (a b c d : ℂ) :
    ‖a + b - c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
  have h2 : ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
  have h3 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  have htri : ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith only [h1, h2, h3]
  have hsq : ‖a + b - c - d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
    nlinarith only [htri, norm_nonneg (a + b - c - d), norm_nonneg a, norm_nonneg b,
      norm_nonneg c, norm_nonneg d]
  nlinarith only [hsq, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Core Lemma 4.1 linear-algebra contradiction step:
for any rank-2 projection `R` and 4-tensor `ψ`, writing `ξ = (R ⊗ I ⊗ I ⊗ I) ψ`,
`‖ξ‖² ≤ 4 r^{3/2} (‖P_R (Z₀₁(ψ) Z₀₁(ψ)ᴴ)‖_F + ‖P_R (Z₁₀(ψ) Z₁₀(ψ)ᴴ)‖_F)`. -/
lemma plane_contradiction_step {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R)
    (hanti : ∃ A B : Matrix.unitaryGroup (Fin r) ℂ,
      (A : Matrix (Fin r) (Fin r) ℂ) * R = R * (A : Matrix (Fin r) (Fin r) ℂ) ∧
      (B : Matrix (Fin r) (Fin r) ℂ) * R = R * (B : Matrix (Fin r) (Fin r) ℂ) ∧
      ((A : Matrix (Fin r) (Fin r) ℂ) * (B : Matrix (Fin r) (Fin r) ℂ) +
       (B : Matrix (Fin r) (Fin r) ℂ) * (A : Matrix (Fin r) (Fin r) ℂ)) * R = 0)
    (halign : ∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
      (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
      ∃ D : Matrix.unitaryGroup (Fin r) ℂ,
        frobSq ((U : Matrix _ _ ℂ) * Z - Z * (D : Matrix (Fin r) (Fin r) ℂ)) ≤
          Real.sqrt ((r : ℝ) ^ 3) *
            frobNorm ((U : Matrix _ _ ℂ) * (Z * Zᴴ) * (U : Matrix _ _ ℂ)ᴴ - Z * Zᴴ))
    (hfrob_tri : ∀ (X Y : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ),
      frobNorm (X - Y) ≤ frobNorm X + frobNorm Y)
    (hfrob_conj : ∀ (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ)
      (X : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ),
      frobNorm ((U : Matrix _ _ ℂ) * X * (U : Matrix _ _ ℂ)ᴴ) = frobNorm X)
    (ψ : Fin r × Fin r × Fin r × Fin r → ℂ) :
    let ξ : Fin r × Fin r × Fin r × Fin r → ℂ :=
      liftFirst (α := Fin r × Fin r × Fin r) R *ᵥ ψ
    let Z01 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
      fun v => Matrix.of fun p j => v (p.1, j, p.2.1, p.2.2)
    let Z10 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
      fun v => Matrix.of fun p j => v (p.1, p.2.1, j, p.2.2)
    ∑ p, ‖ξ p‖ ^ 2 ≤
      4 * Real.sqrt ((r : ℝ) ^ 3) *
        (frobNorm (blockTraceless R (Z01 ψ * (Z01 ψ)ᴴ)) +
         frobNorm (blockTraceless R (Z10 ψ * (Z10 ψ)ᴴ))) := by
  intro ξ Z01 Z10
  obtain ⟨A, B, hAR, hBR, hAB⟩ := hanti
  let A3 : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ :=
    ⟨liftFirst (α := Fin r × Fin r) (A : Matrix (Fin r) (Fin r) ℂ), liftFirst_mem_unitary A⟩
  let B3 : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ :=
    ⟨liftFirst (α := Fin r × Fin r) (B : Matrix (Fin r) (Fin r) ℂ), liftFirst_mem_unitary B⟩
  -- `Z01 ξ = R3 * Z01 ψ` and `Z10 ξ = R3 * Z10 ψ`.
  let R3 : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
    liftFirst (α := Fin r × Fin r) R
  have hZ01_ξ : Z01 ξ = R3 * Z01 ψ := by
    ext ⟨a, c, d⟩ b
    simp only [Z01, ξ, R3, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      liftFirst, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun _ _ =>
      by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single d (fun d' _ hd => by simp [Ne.symm hd]) (by simp)]
    rw [Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun _ _ =>
      by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single d (fun d' _ hd => by simp [Ne.symm hd]) (by simp)]
    simp
  have hZ10_ξ : Z10 ξ = R3 * Z10 ψ := by
    ext ⟨a, b, d⟩ c
    simp only [Z10, ξ, R3, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      liftFirst, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun _ _ =>
      by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single d (fun d' _ hd => by simp [Ne.symm hd]) (by simp)]
    rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ =>
      by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single d (fun d' _ hd => by simp [Ne.symm hd]) (by simp)]
    simp
  have hR3h : R3ᴴ = R3 := by
    dsimp only [R3]; rw [liftFirst_conjTranspose, hR.1.eq]
  have hρ01 : Z01 ξ * (Z01 ξ)ᴴ = R3 * (Z01 ψ * (Z01 ψ)ᴴ) * R3 := by
    rw [hZ01_ξ, Matrix.conjTranspose_mul, hR3h]; simp only [Matrix.mul_assoc]
  have hρ10 : Z10 ξ * (Z10 ξ)ᴴ = R3 * (Z10 ψ * (Z10 ψ)ᴴ) * R3 := by
    rw [hZ10_ξ, Matrix.conjTranspose_mul, hR3h]; simp only [Matrix.mul_assoc]
  obtain ⟨U01, hU01⟩ := halign (Z01 ξ) A3
  obtain ⟨V10, hV10⟩ := halign (Z10 ξ) B3
  have hU01_bd : frobSq ((A3 : Matrix _ _ ℂ) * Z01 ξ - Z01 ξ * (U01 : Matrix (Fin r) (Fin r) ℂ)) ≤
      2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockTraceless R (Z01 ψ * (Z01 ψ)ᴴ)) := by
    refine hU01.trans ?_
    rw [hρ01, conj_block_eq_conj_traceless A hAR]
    have htri := hfrob_tri
      ((A3 : Matrix _ _ ℂ) * blockTraceless R (Z01 ψ * (Z01 ψ)ᴴ) * (A3 : Matrix _ _ ℂ)ᴴ)
      (blockTraceless R (Z01 ψ * (Z01 ψ)ᴴ))
    rw [hfrob_conj A3] at htri
    nlinarith [Real.sqrt_nonneg ((r : ℝ) ^ 3)]
  have hV10_bd : frobSq ((B3 : Matrix _ _ ℂ) * Z10 ξ - Z10 ξ * (V10 : Matrix (Fin r) (Fin r) ℂ)) ≤
      2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockTraceless R (Z10 ψ * (Z10 ψ)ᴴ)) := by
    refine hV10.trans ?_
    rw [hρ10, conj_block_eq_conj_traceless B hBR]
    have htri := hfrob_tri
      ((B3 : Matrix _ _ ℂ) * blockTraceless R (Z10 ψ * (Z10 ψ)ᴴ) * (B3 : Matrix _ _ ℂ)ᴴ)
      (blockTraceless R (Z10 ψ * (Z10 ψ)ᴴ))
    rw [hfrob_conj B3] at htri
    nlinarith [Real.sqrt_nonneg ((r : ℝ) ^ 3)]
  -- Lift `A, B, U01ᵀ, V10ᵀ` to the 4-tensor space `ι4 = Fin r × Fin r × Fin r × Fin r`.
  let ι4 := Fin r × Fin r × Fin r × Fin r
  let A4 : Matrix ι4 ι4 ℂ := liftFirst (α := Fin r × Fin r × Fin r) (A : Matrix (Fin r) (Fin r) ℂ)
  let B4 : Matrix ι4 ι4 ℂ := liftFirst (α := Fin r × Fin r × Fin r) (B : Matrix (Fin r) (Fin r) ℂ)
  let U4 : Matrix ι4 ι4 ℂ := Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.2 = q.2.2 then (U01 : Matrix (Fin r) (Fin r) ℂ) q.2.1 p.2.1 else 0
  let V4 : Matrix ι4 ι4 ℂ := Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.2 = q.2.2.2 then
      (V10 : Matrix (Fin r) (Fin r) ℂ) q.2.2.1 p.2.2.1
    else 0
  -- Helper: unitary matrix preserves `∑ p, ‖(M *ᵥ v) p‖ ^ 2`.
  have hunit_norm : ∀ (M : Matrix ι4 ι4 ℂ), Mᴴ * M = 1 → ∀ v : ι4 → ℂ,
      ∑ p : ι4, ‖(M *ᵥ v) p‖ ^ 2 = ∑ p : ι4, ‖v p‖ ^ 2 := by
    intro M hM v
    have hC : ((∑ p : ι4, ‖(M *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) = ((∑ p : ι4, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ w : ι4 → ℂ, ((∑ p : ι4, ‖w p‖ ^ 2 : ℝ) : ℂ) = dotProduct (star w) w := by
        intro w; simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, h1]
      have hstar : star (M *ᵥ v) = star v ᵥ* Mᴴ := by
        ext p
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    exact Complex.ofReal_inj.mp hC
  have hA4_u : A4ᴴ * A4 = 1 := by
    dsimp only [A4]; rw [liftFirst_conjTranspose, liftFirst_mul, ← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self, liftFirst_one]
  have hB4_u : B4ᴴ * B4 = 1 := by
    dsimp only [B4]; rw [liftFirst_conjTranspose, liftFirst_mul, ← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self, liftFirst_one]
  have hU4_u : U4ᴴ * U4 = 1 := by
    have hU01_uu : (U01 : Matrix (Fin r) (Fin r) ℂ) * (U01 : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U01
    ext ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U4, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : a1 = a2 ∧ c1 = c2 ∧ d1 = d2
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      have hinner : ∑ x : ι4,
          star (if x.1 = a1 ∧ x.2.2 = (c1, d1) then (U01 : Matrix _ _ ℂ) b1 x.2.1 else 0) *
          (if x.1 = a1 ∧ x.2.2 = (c1, d1) then (U01 : Matrix _ _ ℂ) b2 x.2.1 else 0) =
          ∑ b : Fin r, (U01 : Matrix _ _ ℂ) b2 b * star ((U01 : Matrix _ _ ℂ) b1 b) := by
        dsimp only [ι4]; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a1 (fun a _ ha => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single c1 (fun c _ hc => Finset.sum_eq_zero fun _ _ =>
          by simp [hc]) (by simp)]
        rw [Finset.sum_eq_single d1 (fun d _ hd => by simp [hd]) (by simp)]
        simp [mul_comm]
      rw [hinner]
      have hmul := congr_fun (congr_fun hU01_uu b2) b1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hmul
      rw [hmul]
      by_cases hb : b1 = b2 <;> simp [hb, Ne.symm]
    · rw [ite_eq_right (by tauto)]
      refine Finset.sum_eq_zero fun ⟨a, b, c, d⟩ _ => ?_
      simp only [Prod.mk.injEq]
      split_ifs with h1 h2
      · exfalso; exact hrest ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
        h1.2.2.symm.trans h2.2.2⟩
      · simp
      · simp
      · simp
  have hV4_u : V4ᴴ * V4 = 1 := by
    have hV10_uu : (V10 : Matrix (Fin r) (Fin r) ℂ) * (V10 : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self V10
    ext ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V4, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : a1 = a2 ∧ b1 = b2 ∧ d1 = d2
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      have hinner : ∑ x : ι4,
          star (if x.1 = a1 ∧ x.2.1 = b1 ∧
            x.2.2.2 = d1 then (V10 : Matrix _ _ ℂ) c1 x.2.2.1 else 0) *
          (if x.1 = a1 ∧ x.2.1 = b1 ∧ x.2.2.2 = d1 then (V10 : Matrix _ _ ℂ) c2 x.2.2.1 else 0) =
          ∑ c : Fin r, (V10 : Matrix _ _ ℂ) c2 c * star ((V10 : Matrix _ _ ℂ) c1 c) := by
        dsimp only [ι4]; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a1 (fun a _ ha => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
        rw [Finset.sum_eq_single b1 (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single d1 (fun d _ hd => by simp [hd]) (by simp)]
        simp [mul_comm]
      rw [hinner]
      have hmul := congr_fun (congr_fun hV10_uu c2) c1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hmul
      rw [hmul]
      by_cases hc : c1 = c2 <;> simp [hc, Ne.symm]
    · rw [ite_eq_right (by tauto)]
      refine Finset.sum_eq_zero fun ⟨a, b, c, d⟩ _ => ?_
      by_cases h1 : a = a1 ∧ b = b1 ∧ d = d1
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have h2 : ¬ (a = a2 ∧ b = b2 ∧ d = d2) := by tauto
        simp [h2]
      · simp [h1]
  -- Commutation of disjoint-slot actions: `A4 * V4 = V4 * A4`, `B4 * U4 = U4 * B4`, `U4 * V4 = V4
  -- * U4`.
  have hAV : A4 * V4 = V4 * A4 := by
    ext ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp only [Matrix.mul_apply, A4, V4, liftFirst, Matrix.of_apply]
    rw [Finset.sum_eq_single (a2, b1, c1, d1)
      (fun ⟨a, b, c, d⟩ _ hne => by
        by_cases h1 : (b1, c1, d1) = (b, c, d)
        · rcases Prod.mk.inj h1 with ⟨rfl, hcd⟩
          rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
          have ha : a ≠ a2 := fun h => hne (by subst h; rfl)
          simp [ha]
        · simp [h1]) (by simp)]
    rw [Finset.sum_eq_single (a1, b2, c2, d2)
      (fun ⟨a, b, c, d⟩ _ hne => by
        by_cases h1 : (b, c, d) = (b2, c2, d2)
        · rcases Prod.mk.inj h1 with ⟨rfl, hcd⟩
          rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
          have ha : a1 ≠ a := fun h => hne (by subst h; rfl)
          simp [ha]
        · simp [h1]) (by simp)]
    by_cases hbd : b1 = b2 ∧ d1 = d2
    · rcases hbd with ⟨rfl, rfl⟩; simp [mul_comm]
    · simp [show ¬ (b1 = b2 ∧ d1 = d2) from hbd]
  have hBU : B4 * U4 = U4 * B4 := by
    ext ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp only [Matrix.mul_apply, B4, U4, liftFirst, Matrix.of_apply]
    rw [Finset.sum_eq_single (a2, b1, c1, d1)
      (fun ⟨a, b, c, d⟩ _ hne => by
        by_cases h1 : (b1, c1, d1) = (b, c, d)
        · rcases Prod.mk.inj h1 with ⟨rfl, hcd⟩
          rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
          have ha : a ≠ a2 := fun h => hne (by subst h; rfl)
          simp [ha]
        · simp [h1]) (by simp)]
    rw [Finset.sum_eq_single (a1, b2, c2, d2)
      (fun ⟨a, b, c, d⟩ _ hne => by
        by_cases h1 : (b, c, d) = (b2, c2, d2)
        · rcases Prod.mk.inj h1 with ⟨rfl, hcd⟩
          rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
          have ha : a1 ≠ a := fun h => hne (by subst h; rfl)
          simp [ha]
        · simp [h1]) (by simp)]
    by_cases hcd : c1 = c2 ∧ d1 = d2
    · rcases hcd with ⟨rfl, rfl⟩; simp [mul_comm]
    · simp [show ¬ ((c1, d1) = (c2, d2)) from fun h => hcd (Prod.mk.inj h)]
  have hUV : U4 * V4 = V4 * U4 := by
    ext ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp only [Matrix.mul_apply, U4, V4, Matrix.of_apply]
    rw [Finset.sum_eq_single (a1, b2, c1, d1)
      (fun ⟨a, b, c, d⟩ _ hne => by
        simp only [Prod.mk.injEq]
        split_ifs with h1 h2
        · exfalso; exact hne (by rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨_, rfl, _⟩; rfl)
        · simp
        · simp
        · simp) (by simp)]
    rw [Finset.sum_eq_single (a1, b1, c2, d1)
      (fun ⟨a, b, c, d⟩ _ hne => by
        simp only [Prod.mk.injEq]
        split_ifs with h1 h2
        · exfalso; exact hne (by rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨_, rfl, _⟩; rfl)
        · simp
        · simp
        · simp) (by simp)]
    by_cases had : a1 = a2 ∧ d1 = d2
    · rcases had with ⟨rfl, rfl⟩; simp [mul_comm]
    · simp [show ¬ (a1 = a2 ∧ d1 = d2) from had]
  -- Norm of `(A4 * B4 - B4 * A4) *ᵥ ξ` equals `4 * ∑ p, ‖ξ p‖ ^ 2`.
  have hcomm_norm : ∑ p : ι4, ‖((A4 * B4 - B4 * A4) *ᵥ ξ) p‖ ^ 2 = 4 * ∑ p : ι4, ‖ξ p‖ ^ 2 := by
    have hR4 : liftFirst (α := Fin r × Fin r × Fin r) R *ᵥ ξ = ξ := by
      dsimp only [ξ]; rw [Matrix.mulVec_mulVec, liftFirst_mul, hR.2.1]
    have h2AB : (A4 * B4 - B4 * A4) *ᵥ ξ = (2 : ℂ) • ((A4 * B4) *ᵥ ξ) := by
      have hsum0 : (A4 * B4 + B4 * A4) *ᵥ ξ = 0 := by
        rw [← hR4, Matrix.mulVec_mulVec]
        have hmat : (A4 * B4 + B4 * A4) * liftFirst (α := Fin r × Fin r × Fin r) R = 0 := by
          dsimp only [A4, B4]
          rw [Matrix.add_mul, liftFirst_mul, liftFirst_mul, liftFirst_mul, liftFirst_mul]
          ext ⟨a, x⟩ ⟨b, y⟩
          simp only [Matrix.add_apply, liftFirst, Matrix.of_apply, Matrix.zero_apply]
          split_ifs
          · have := congr_fun (congr_fun hAB a) b
            simpa [Matrix.add_mul, Matrix.mul_assoc] using this
          · simp
        rw [hmat, Matrix.zero_mulVec]
      ext p
      have h0 := congr_fun hsum0 p
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul] at h0 ⊢
      linear_combination -h0
    rw [h2AB]
    have hscale : ∑ p : ι4, ‖((2 : ℂ) • ((A4 * B4) *ᵥ ξ)) p‖ ^ 2 =
        4 * ∑ p : ι4, ‖((A4 * B4) *ᵥ ξ) p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat, mul_pow]
      norm_num
    rw [hscale, hunit_norm (A4 * B4) (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc A4ᴴ, hA4_u, Matrix.one_mul, hB4_u]) ξ]
  -- Relate `‖(A4 - U4) *ᵥ ξ‖²` to `frobSq (A3 * Z01 ξ - Z01 ξ * U01)` and `‖(B4 - V4) *ᵥ ξ‖²` to
  -- `Z10`.
  have hAU_eq : ∑ p : ι4, ‖((A4 - U4) *ᵥ ξ) p‖ ^ 2 =
      frobSq ((A3 : Matrix _ _ ℂ) * Z01 ξ - Z01 ξ * (U01 : Matrix (Fin r) (Fin r) ℂ)) := by
    have hpt : ∀ a b c d : Fin r,
        ((A4 - U4) *ᵥ ξ) (a, b, c, d) =
          (((A3 : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z01 ξ -
            Z01 ξ * (U01 : Matrix (Fin r) (Fin r) ℂ))) (a, c, d) b := by
      intro a b c d
      rw [Matrix.sub_mulVec]
      simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, A4, U4, A3, Z01, liftFirst, Matrix.of_apply]
      dsimp only [ι4]; simp only [Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]) (by simp)]
        rw [Finset.sum_eq_single c (fun z _ hz => Finset.sum_eq_zero fun _ _ =>
          by simp [Ne.symm hz]) (by simp)]
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        rw [Finset.sum_eq_single c (fun z _ hz => Finset.sum_eq_zero fun _ _ =>
          by simp [Ne.symm hz]) (by simp)]
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        simp
      · rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]) (by simp)]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single c (fun z _ hz => Finset.sum_eq_zero fun _ _ =>
          by simp [Ne.symm hz]) (by simp)]
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        simp [mul_comm]
    let g4 : Fin r → Fin r → Fin r → Fin r → ℝ := fun a b c d => ‖((A4 - U4) *ᵥ ξ) (a, b, c, d)‖ ^ 2
    have hlhs : ∑ p : ι4, ‖((A4 - U4) *ᵥ ξ) p‖ ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, g4 a b c d := by
      dsimp only [ι4, g4]; simp only [Fintype.sum_prod_type]
    have hrhs : frobSq ((A3 : Matrix _ _ ℂ) * Z01 ξ - Z01 ξ * (U01 : Matrix (Fin r) (Fin r) ℂ)) =
        ∑ a : Fin r, ∑ c : Fin r, ∑ d : Fin r, ∑ b : Fin r, g4 a b c d := by
      unfold frobSq
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by
          dsimp only [g4]; congr 2; exact (hpt a b c d).symm
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have hBV_eq : ∑ p : ι4, ‖((B4 - V4) *ᵥ ξ) p‖ ^ 2 =
      frobSq ((B3 : Matrix _ _ ℂ) * Z10 ξ - Z10 ξ * (V10 : Matrix (Fin r) (Fin r) ℂ)) := by
    have hpt : ∀ a b c d : Fin r,
        ((B4 - V4) *ᵥ ξ) (a, b, c, d) =
          (((B3 : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z10 ξ -
            Z10 ξ * (V10 : Matrix (Fin r) (Fin r) ℂ))) (a, b, d) c := by
      intro a b c d
      rw [Matrix.sub_mulVec]
      simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, B4, V4, B3, Z10, liftFirst, Matrix.of_apply]
      dsimp only [ι4]; simp only [Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]) (by simp)]
        rw [Finset.sum_eq_single c (fun z _ hz => Finset.sum_eq_zero fun _ _ =>
          by simp [Ne.symm hz]) (by simp)]
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun _ _ =>
          by simp [Ne.symm hy]) (by simp)]
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        simp
      · rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]) (by simp)]
        rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]) (by simp)]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_eq_single d (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
        simp [mul_comm]
    let g4 : Fin r → Fin r → Fin r → Fin r → ℝ := fun a b c d => ‖((B4 - V4) *ᵥ ξ) (a, b, c, d)‖ ^ 2
    have hlhs : ∑ p : ι4, ‖((B4 - V4) *ᵥ ξ) p‖ ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, g4 a b c d := by
      dsimp only [ι4, g4]; simp only [Fintype.sum_prod_type]
    have hrhs : frobSq ((B3 : Matrix _ _ ℂ) * Z10 ξ - Z10 ξ * (V10 : Matrix (Fin r) (Fin r) ℂ)) =
        ∑ a : Fin r, ∑ b : Fin r, ∑ d : Fin r, ∑ c : Fin r, g4 a b c d := by
      unfold frobSq
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
          dsimp only [g4]; congr 2; exact (hpt a b c d).symm
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  -- Algebraic decomposition:
  -- `(A4 B4 - B4 A4) = A4 (B4 - V4) + V4 (A4 - U4) - B4 (A4 - U4) - U4 (B4 - V4)`.
  have hdecomp : A4 * B4 - B4 * A4 =
      A4 * (B4 - V4) + V4 * (A4 - U4) - B4 * (A4 - U4) - U4 * (B4 - V4) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hAV, hBU, hUV]
    abel
  let w1 := A4 *ᵥ ((B4 - V4) *ᵥ ξ)
  let w2 := V4 *ᵥ ((A4 - U4) *ᵥ ξ)
  let w3 := B4 *ᵥ ((A4 - U4) *ᵥ ξ)
  let w4 := U4 *ᵥ ((B4 - V4) *ᵥ ξ)
  have h4pt : ∀ p : ι4, ‖((A4 * B4 - B4 * A4) *ᵥ ξ) p‖ ^ 2 ≤
      4 * (‖w1 p‖ ^ 2 + ‖w2 p‖ ^ 2 + ‖w3 p‖ ^ 2 + ‖w4 p‖ ^ 2) := by
    intro p
    have heq : ((A4 * B4 - B4 * A4) *ᵥ ξ) p = w1 p + w2 p - w3 p - w4 p := by
      rw [hdecomp]
      simp only [w1, w2, w3, w4, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Pi.sub_apply, Pi.add_apply]
    rw [heq]
    exact norm_four_sub_sq_le (w1 p) (w2 p) (w3 p) (w4 p)
  have hsum_le : 4 * ∑ p : ι4, ‖ξ p‖ ^ 2 ≤
      8 * ∑ p : ι4, ‖((A4 - U4) *ᵥ ξ) p‖ ^ 2 + 8 * ∑ p : ι4, ‖((B4 - V4) *ᵥ ξ) p‖ ^ 2 := by
    rw [← hcomm_norm]
    calc ∑ p : ι4, ‖((A4 * B4 - B4 * A4) *ᵥ ξ) p‖ ^ 2
        ≤ ∑ p : ι4, 4 * (‖w1 p‖ ^ 2 + ‖w2 p‖ ^ 2 + ‖w3 p‖ ^ 2 + ‖w4 p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => h4pt p
      _ = 4 * (∑ p : ι4, ‖w1 p‖ ^ 2 + ∑ p : ι4, ‖w2 p‖ ^ 2 + ∑ p : ι4, ‖w3 p‖ ^ 2 +
            ∑ p : ι4, ‖w4 p‖ ^ 2) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 8 * ∑ p : ι4, ‖((A4 - U4) *ᵥ ξ) p‖ ^ 2 + 8 * ∑ p : ι4, ‖((B4 - V4) *ᵥ ξ) p‖ ^ 2 := by
          dsimp only [w1, w2, w3, w4]
          rw [hunit_norm A4 hA4_u, hunit_norm V4 hV4_u, hunit_norm B4 hB4_u, hunit_norm U4 hU4_u]
          ring
  rw [hAU_eq, hBV_eq] at hsum_le
  linarith


/- ### 5.7 Invariant 4-Tensor Step Approximation (Paper Eq. 20-23) -/

lemma norm_sq_mulVec_le_frobSq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) :
    ∑ i : Fin r, ‖(M *ᵥ v) i‖ ^ 2 ≤ frobSq M * ∑ j : Fin r, ‖v j‖ ^ 2 := by
  unfold frobSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(M *ᵥ v) i‖ ≤ ∑ j : Fin r, ‖M i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun j => ‖M i j‖) (fun j => ‖v j‖)
  nlinarith [norm_nonneg ((M *ᵥ v) i)]

lemma norm_sq_unitary_conjTranspose_mulVec {r : ℕ}
    (U : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ) :
    ∑ i : Fin r, ‖((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ v) i‖ ^ 2 = ∑ i : Fin r, ‖v i‖ ^ 2 := by
  have hUU : (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have hC : ((∑ i : Fin r, ‖((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin r, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    have hdot : ∀ w : Fin r → ℂ, ((∑ i : Fin r, ‖w i‖ ^ 2 : ℝ) : ℂ) = dotProduct (star w) w := by
      intro w; simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [hdot, hdot]
    have hstar : star ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ v) =
        star v ᵥ* (U : Matrix (Fin r) (Fin r) ℂ) := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  exact Complex.ofReal_inj.mp hC

lemma norm_sq_tensor4 {r : ℕ} (a0 a1 a2 a3 : Fin r → ℂ) :
    ∑ p : Fin r × Fin r × Fin r × Fin r,
      ‖a0 p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2‖ ^ 2 =
    (∑ i, ‖a0 i‖ ^ 2) * (∑ i, ‖a1 i‖ ^ 2) * (∑ i, ‖a2 i‖ ^ 2) * (∑ i, ‖a3 i‖ ^ 2) := by
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

lemma norm_sq_tensor4_sub_le {r : ℕ}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Fin r → ℂ)
    (ha1 : ∑ i, ‖a1 i‖ ^ 2 ≤ 1)
    (ha2 : ∑ i, ‖a2 i‖ ^ 2 ≤ 1) (ha3 : ∑ i, ‖a3 i‖ ^ 2 ≤ 1)
    (hb0 : ∑ i, ‖b0 i‖ ^ 2 ≤ 1) (hb1 : ∑ i, ‖b1 i‖ ^ 2 ≤ 1)
    (hb2 : ∑ i, ‖b2 i‖ ^ 2 ≤ 1) :
    ∑ p : Fin r × Fin r × Fin r × Fin r,
      ‖a0 p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2 -
       b0 p.1 * b1 p.2.1 * b2 p.2.2.1 * b3 p.2.2.2‖ ^ 2 ≤
    4 * ((∑ i, ‖a0 i - b0 i‖ ^ 2) + (∑ i, ‖a1 i - b1 i‖ ^ 2) +
         (∑ i, ‖a2 i - b2 i‖ ^ 2) + (∑ i, ‖a3 i - b3 i‖ ^ 2)) := by
  have h4 : ∀ x1 x2 x3 x4 : ℂ,
      ‖x1 + x2 + x3 + x4‖ ^ 2 ≤ 4 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 + ‖x4‖ ^ 2) := by
    intro x1 x2 x3 x4
    have htri : ‖x1 + x2 + x3 + x4‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by
      linarith only [norm_add_le (x1 + x2 + x3) x4, norm_add_le (x1 + x2) x3, norm_add_le x1 x2]
    have hsq : ‖x1 + x2 + x3 + x4‖ ^ 2 ≤ (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) ^ 2 := by
      nlinarith only [htri, norm_nonneg (x1 + x2 + x3 + x4), norm_nonneg x1, norm_nonneg x2,
        norm_nonneg x3, norm_nonneg x4]
    nlinarith only [hsq, sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (‖x1‖ - ‖x3‖),
      sq_nonneg (‖x1‖ - ‖x4‖), sq_nonneg (‖x2‖ - ‖x3‖), sq_nonneg (‖x2‖ - ‖x4‖),
      sq_nonneg (‖x3‖ - ‖x4‖)]
  let t1 : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
    (a0 - b0) p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2
  let t2 : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
    b0 p.1 * (a1 - b1) p.2.1 * a2 p.2.2.1 * a3 p.2.2.2
  let t3 : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
    b0 p.1 * b1 p.2.1 * (a2 - b2) p.2.2.1 * a3 p.2.2.2
  let t4 : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
    b0 p.1 * b1 p.2.1 * b2 p.2.2.1 * (a3 - b3) p.2.2.2
  have hpt : ∀ p, a0 p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2 -
      b0 p.1 * b1 p.2.1 * b2 p.2.2.1 * b3 p.2.2.2 = t1 p + t2 p + t3 p + t4 p := by
    intro p; simp only [t1, t2, t3, t4, Pi.sub_apply]; ring
  have hsum : ∑ p : Fin r × Fin r × Fin r × Fin r,
      ‖a0 p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2 -
       b0 p.1 * b1 p.2.1 * b2 p.2.2.1 * b3 p.2.2.2‖ ^ 2 ≤
      4 * ((∑ p, ‖t1 p‖ ^ 2) + (∑ p, ‖t2 p‖ ^ 2) + (∑ p, ‖t3 p‖ ^ 2) + (∑ p, ‖t4 p‖ ^ 2)) := by
    calc ∑ p, ‖a0 p.1 * a1 p.2.1 * a2 p.2.2.1 * a3 p.2.2.2 -
            b0 p.1 * b1 p.2.1 * b2 p.2.2.1 * b3 p.2.2.2‖ ^ 2
        ≤ ∑ p, 4 * (‖t1 p‖ ^ 2 + ‖t2 p‖ ^ 2 + ‖t3 p‖ ^ 2 + ‖t4 p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => by rw [hpt p]; exact h4 _ _ _ _
      _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have hnn : ∀ v : Fin r → ℂ, 0 ≤ ∑ i, ‖v i‖ ^ 2 := fun _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _
  have hprod_le : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → y ≤ 1 → z ≤ 1 → w ≤ 1 →
      x * y * z * w ≤ x := fun x y z w hx hy hz hw hy1 hz1 hw1 => by
    have h1 : x * y ≤ x := by nlinarith
    have h2 : x * y * z ≤ x * y := by nlinarith [mul_nonneg hx hy]
    have h3 : x * y * z * w ≤ x * y * z := by nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
    linarith
  have ht1 : ∑ p, ‖t1 p‖ ^ 2 ≤ ∑ i, ‖a0 i - b0 i‖ ^ 2 := by
    dsimp only [t1]; rw [norm_sq_tensor4]
    exact hprod_le _ _ _ _ (hnn _) (hnn _) (hnn _) (hnn _) ha1 ha2 ha3
  have ht2 : ∑ p, ‖t2 p‖ ^ 2 ≤ ∑ i, ‖a1 i - b1 i‖ ^ 2 := by
    dsimp only [t2]; rw [norm_sq_tensor4]
    have h := hprod_le (∑ i, ‖(a1 - b1) i‖ ^ 2) (∑ i, ‖b0 i‖ ^ 2) (∑ i, ‖a2 i‖ ^ 2)
      (∑ i, ‖a3 i‖ ^ 2) (hnn _) (hnn _) (hnn _) (hnn _) hb0 ha2 ha3
    exact le_trans (by ring_nf; exact le_rfl) h
  have ht3 : ∑ p, ‖t3 p‖ ^ 2 ≤ ∑ i, ‖a2 i - b2 i‖ ^ 2 := by
    dsimp only [t3]; rw [norm_sq_tensor4]
    have h := hprod_le (∑ i, ‖(a2 - b2) i‖ ^ 2) (∑ i, ‖b0 i‖ ^ 2) (∑ i, ‖b1 i‖ ^ 2)
      (∑ i, ‖a3 i‖ ^ 2) (hnn _) (hnn _) (hnn _) (hnn _) hb0 hb1 ha3
    exact le_trans (by ring_nf; exact le_rfl) h
  have ht4 : ∑ p, ‖t4 p‖ ^ 2 ≤ ∑ i, ‖a3 i - b3 i‖ ^ 2 := by
    dsimp only [t4]; rw [norm_sq_tensor4]
    have h := hprod_le (∑ i, ‖(a3 - b3) i‖ ^ 2) (∑ i, ‖b0 i‖ ^ 2) (∑ i, ‖b1 i‖ ^ 2)
      (∑ i, ‖b2 i‖ ^ 2) (hnn _) (hnn _) (hnn _) (hnn _) hb0 hb1 hb2
    exact le_trans (by ring_nf; exact le_rfl) h
  linarith only [hsum, ht1, ht2, ht3, ht4]

/-- Step 1 helper for `separating_tensor_approx`: `L²` error of `sTilde` vs `sBase`. -/
lemma sTilde_l2_err {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (cRow cRowTilde : G × G → Fin r → ℂ)
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ) {ζ : ℝ}
    (hc_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1)
    (hc_err : ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2)
    (hσ_err : ∀ h, ravg (fun z : G × G =>
      frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
      ζ ^ 2)
    (h : G) :
    ravg (fun z : G × G => ∑ k : Fin r,
      ‖((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRowTilde (z + (h, h)) k))) k -
       ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))) k‖ ^ 2) ≤
      4 * ζ ^ 2 := by
  have hpt : ∀ z : G × G, ∑ k : Fin r,
      ‖((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRowTilde (z + (h, h)) k))) k -
       ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))) k‖ ^ 2 ≤
      2 * (∑ k : Fin r, ‖cRowTilde (z + (h, h)) k - cRow (z + (h, h)) k‖ ^ 2) +
      2 * frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
        (σ h z : Matrix (Fin r) (Fin r) ℂ)) := by
    intro z
    let v1 : Fin r → ℂ := (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ
      ((fun k => star (cRowTilde (z + (h, h)) k)) - (fun k => star (cRow (z + (h, h)) k)))
    let v2 : Fin r → ℂ := ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
      (σ h z : Matrix (Fin r) (Fin r) ℂ))ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
    have heq : ∀ k,
        ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k =>
          star (cRowTilde (z + (h, h)) k))) k -
        ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))) k =
        v1 k + v2 k := by
      intro k
      simp only [v1, v2, Matrix.conjTranspose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub,
        Pi.sub_apply]
      ring
    have h2 : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
        nlinarith only [htri, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
      nlinarith only [hsq, sq_nonneg (‖a‖ - ‖b‖)]
    have hsum : ∑ k, ‖((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ
          (fun k => star (cRowTilde (z + (h, h)) k))) k -
        ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))) k‖ ^ 2 ≤
        2 * (∑ k, ‖v1 k‖ ^ 2) + 2 * (∑ k, ‖v2 k‖ ^ 2) := by
      calc _ ≤ ∑ k, (2 * ‖v1 k‖ ^ 2 + 2 * ‖v2 k‖ ^ 2) :=
            Finset.sum_le_sum fun k _ => by rw [heq k]; exact h2 _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hv1 : ∑ k, ‖v1 k‖ ^ 2 =
        ∑ k, ‖cRowTilde (z + (h, h)) k - cRow (z + (h, h)) k‖ ^ 2 := by
      dsimp only [v1]; rw [norm_sq_unitary_conjTranspose_mulVec]
      refine Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; rw [← star_sub, norm_star]
    have hv2 : ∑ k, ‖v2 k‖ ^ 2 ≤ frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
        (σ h z : Matrix (Fin r) (Fin r) ℂ)) := by
      dsimp only [v2]
      have hle := norm_sq_mulVec_le_frobSq
        ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))ᴴ
        (fun k => star (cRow (z + (h, h)) k))
      have hfc : frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
          (σ h z : Matrix (Fin r) (Fin r) ℂ))ᴴ =
          frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ)) := by
        unfold frobSq
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp only [Matrix.conjTranspose_apply, norm_star]
      rw [hfc] at hle
      have hcn : ∑ k, ‖star (cRow (z + (h, h)) k)‖ ^ 2 ≤ 1 := by
        simpa only [norm_star] using hc_norm (z + (h, h))
      have hfnn : 0 ≤ frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
          (σ h z : Matrix (Fin r) (Fin r) ℂ)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [hle, hcn, hfnn]
    linarith only [hsum, hv1, hv2]
  calc ravg (fun z : G × G => ∑ k : Fin r,
          ‖((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k =>
            star (cRowTilde (z + (h, h)) k))) k -
           ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))) k‖ ^ 2)
      ≤ ravg (fun z : G × G =>
          2 * (∑ k : Fin r, ‖cRowTilde (z + (h, h)) k - cRow (z + (h, h)) k‖ ^ 2) +
          2 * frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ))) :=
        ravg_mono hpt
    _ = 2 * ravg (fun z : G × G =>
            ∑ k : Fin r, ‖cRowTilde (z + (h, h)) k - cRow (z + (h, h)) k‖ ^ 2) +
        2 * ravg (fun z : G × G => frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ))) := by
        rw [ravg_add, ravg_const_mul, ravg_const_mul]
    _ = 2 * ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) +
        2 * ravg (fun z : G × G => frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ))) := by
        rw [ravg_add_right (h, h) (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2)]
    _ ≤ 2 * ζ ^ 2 + 2 * ζ ^ 2 := by linarith only [hc_err, hσ_err h]
    _ = 4 * ζ ^ 2 := by ring

/-- Step 2 helper: `L²` distance between 4-tensor averages `FTensor` and `FTilde`. -/
lemma tensor4_avg_l2_err {G : Type*} [Fintype G] [Nonempty G] {r : ℕ}
    (sBase sTilde : G → G × G → Fin r → ℂ) {c : ℝ}
    (hs_norm : ∀ h z, ∑ k : Fin r, ‖sBase h z k‖ ^ 2 ≤ 1)
    (hsT_norm : ∀ h z, ∑ k : Fin r, ‖sTilde h z k‖ ^ 2 ≤ 1)
    (hs_err : ∀ h : G, ravg (fun z : G × G => ∑ k : Fin r, ‖sTilde h z k - sBase h z k‖ ^ 2) ≤ c) :
    ravg (fun w : G × G × G × G => ∑ p : Fin r × Fin r × Fin r × Fin r,
      ‖avg (fun h : G =>
          sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
          star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2) -
       avg (fun h : G =>
          sTilde h (w.1, w.2.2.1) p.1 * star (sTilde h (w.1, w.2.2.2) p.2.1) *
          star (sTilde h (w.2.1, w.2.2.1) p.2.2.1) * sTilde h (w.2.1, w.2.2.2) p.2.2.2)‖ ^ 2) ≤
      16 * c := by
  let TBase : G → G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun h w p =>
    sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
    star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2
  let TTilde : G → G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun h w p =>
    sTilde h (w.1, w.2.2.1) p.1 * star (sTilde h (w.1, w.2.2.2) p.2.1) *
    star (sTilde h (w.2.1, w.2.2.1) p.2.2.1) * sTilde h (w.2.1, w.2.2.2) p.2.2.2
  have hpt : ∀ w : G × G × G × G,
      ∑ p, ‖avg (fun h : G => TBase h w p) - avg (fun h : G => TTilde h w p)‖ ^ 2 ≤
      ravg (fun h : G => ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2) := by
    intro w
    have hrhs : ravg (fun h : G => ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2) =
        ∑ p, ravg (fun h : G => ‖TBase h w p - TTilde h w p‖ ^ 2) := by
      unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_le_sum fun p _ => ?_
    have hsub : avg (fun h : G => TBase h w p) - avg (fun h : G => TTilde h w p) =
        avg (fun h : G => TBase h w p - TTilde h w p) := by
      unfold avg; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    exact norm_avg_sq_le _
  have havg_h : ∀ h : G, ravg (fun w : G × G × G × G =>
      ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2) ≤ 16 * c := by
    intro h
    let err : G × G → ℝ := fun z => ∑ k : Fin r, ‖sBase h z k - sTilde h z k‖ ^ 2
    have herr_avg : ravg err ≤ c := by
      have heq : err = fun z => ∑ k : Fin r, ‖sTilde h z k - sBase h z k‖ ^ 2 := by
        funext z; refine Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
      rw [heq]; exact hs_err h
    have htele : ∀ w : G × G × G × G, ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2 ≤
        4 * (err (w.1, w.2.2.1) + err (w.1, w.2.2.2) +
             err (w.2.1, w.2.2.1) + err (w.2.1, w.2.2.2)) := by
      intro w
      have h1 := norm_sq_tensor4_sub_le
        (sBase h (w.1, w.2.2.1)) (fun k => star (sBase h (w.1, w.2.2.2) k))
        (fun k => star (sBase h (w.2.1, w.2.2.1) k)) (sBase h (w.2.1, w.2.2.2))
        (sTilde h (w.1, w.2.2.1)) (fun k => star (sTilde h (w.1, w.2.2.2) k))
        (fun k => star (sTilde h (w.2.1, w.2.2.1) k)) (sTilde h (w.2.1, w.2.2.2))
        (by simpa only [norm_star] using hs_norm h _)
        (by simpa only [norm_star] using hs_norm h _) (hs_norm h _)
        (hsT_norm h _) (by simpa only [norm_star] using hsT_norm h _)
        (by simpa only [norm_star] using hsT_norm h _)
      have hs1 : ∑ i, ‖star (sBase h (w.1, w.2.2.2) i) - star (sTilde h (w.1, w.2.2.2) i)‖ ^ 2 =
          err (w.1, w.2.2.2) :=
        Finset.sum_congr rfl fun i _ => by rw [← star_sub, norm_star]
      have hs2 : ∑ i, ‖star (sBase h (w.2.1, w.2.2.1) i) - star (sTilde h (w.2.1, w.2.2.1) i)‖ ^ 2 =
          err (w.2.1, w.2.2.1) :=
        Finset.sum_congr rfl fun i _ => by rw [← star_sub, norm_star]
      rw [hs1, hs2] at h1
      exact h1
    have hmarg00 : ravg (fun w : G × G × G × G => err (w.1, w.2.2.1)) = ravg err := by
      rw [ravg_prod]
      have h1 : ∀ a0 : G, ravg (fun x : G × G × G => err (a0, x.2.1)) =
          ravg (fun b0 : G => err (a0, b0)) := by
        intro a0
        rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only
        simp_rw [ravg_const]
      simp_rw [h1]; rw [← ravg_prod]
    have hmarg01 : ravg (fun w : G × G × G × G => err (w.1, w.2.2.2)) = ravg err := by
      rw [ravg_prod]
      have h1 : ∀ a0 : G, ravg (fun x : G × G × G => err (a0, x.2.2)) =
          ravg (fun b1 : G => err (a0, b1)) := by
        intro a0
        rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; rw [ravg_const]
      simp_rw [h1]; rw [← ravg_prod]
    have hmarg10 : ravg (fun w : G × G × G × G => err (w.2.1, w.2.2.1)) = ravg err := by
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]
      have h1 : ∀ a1 : G, ravg (fun x : G × G => err (a1, x.1)) =
          ravg (fun b0 : G => err (a1, b0)) := by
        intro a1; rw [ravg_prod]; dsimp only; simp_rw [ravg_const]
      simp_rw [h1]; rw [← ravg_prod]
    have hmarg11 : ravg (fun w : G × G × G × G => err (w.2.1, w.2.2.2)) = ravg err := by
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]
      have h1 : ∀ a1 : G, ravg (fun x : G × G => err (a1, x.2)) =
          ravg (fun b1 : G => err (a1, b1)) := by
        intro a1; rw [ravg_prod]; dsimp only; rw [ravg_const]
      simp_rw [h1]; rw [← ravg_prod]
    calc ravg (fun w : G × G × G × G => ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2)
        ≤ ravg (fun w : G × G × G × G =>
            4 * (err (w.1, w.2.2.1) + err (w.1, w.2.2.2) +
                 err (w.2.1, w.2.2.1) + err (w.2.1, w.2.2.2))) := ravg_mono htele
      _ = 4 * (ravg (fun w : G × G × G × G => err (w.1, w.2.2.1)) +
               ravg (fun w : G × G × G × G => err (w.1, w.2.2.2)) +
               ravg (fun w : G × G × G × G => err (w.2.1, w.2.2.1)) +
               ravg (fun w : G × G × G × G => err (w.2.1, w.2.2.2))) := by
          rw [ravg_const_mul, ravg_add, ravg_add, ravg_add]
      _ = 16 * ravg err := by rw [hmarg00, hmarg01, hmarg10, hmarg11]; ring
      _ ≤ 16 * c := by linarith
  calc ravg (fun w : G × G × G × G => ∑ p, ‖avg (fun h => TBase h w p) - avg (fun h =>
    TTilde h w p)‖ ^ 2)
      ≤ ravg (fun w : G × G × G × G =>
          ravg (fun h : G => ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2)) := ravg_mono hpt
    _ = ravg (fun h : G =>
          ravg (fun w : G × G × G × G => ∑ p, ‖TBase h w p - TTilde h w p‖ ^ 2)) := ravg_comm _
    _ ≤ ravg (fun _ : G => 16 * c) := ravg_mono havg_h
    _ = 16 * c := ravg_const _

/-- Hilbert sampling for `ι`-valued vectors with unnormalized `ℓ²` norm `≤ 1`. -/
lemma hilbert_sample_vec {Ω W α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype W] [Nonempty W] [Fintype α] [Nonempty α]
    (T : Ω → W → α → ℂ) (hT : ∀ ω w, ∑ p : α, ‖T ω w p‖ ^ 2 ≤ 1)
    {q : ℕ} (hq : 0 < q)
    (hsamp : ∀ (X : Ω → (W × α) → ℂ), ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
      ∀ {q' : ℕ}, 0 < q' →
        ∃ s : Fin q' → Ω,
          ravg (fun i : W × α =>
            ‖(q' : ℂ)⁻¹ * (∑ j : Fin q', X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q' : ℝ)⁻¹) :
    ∃ s : Fin q → Ω,
      ravg (fun w : W => ∑ p : α,
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, T (s j) w p) - avg (fun ω => T ω w p)‖ ^ 2) ≤ (q : ℝ)⁻¹ := by
  let c : ℝ := Real.sqrt (Fintype.card α : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c ^ 2 = (Fintype.card α : ℝ) := Real.sq_sqrt hcard_pos.le
  let X : Ω → (W × α) → ℂ := fun ω i => (c : ℂ) * T ω i.1 i.2
  have hX_norm : ravg (fun ω : Ω => ravg (fun i : W × α => ‖X ω i‖ ^ 2)) ≤ 1 := by
    have hpt : ∀ ω : Ω, ravg (fun i : W × α => ‖X ω i‖ ^ 2) ≤ 1 := by
      intro ω
      rw [ravg_prod]
      have hinner : ∀ w : W, ravg (fun p : α => ‖X ω (w, p)‖ ^ 2) = ∑ p : α, ‖T ω w p‖ ^ 2 := by
        intro w
        unfold ravg X
        have hrew : ∑ p : α, ‖(c : ℂ) * T ω w p‖ ^ 2 = c ^ 2 * ∑ p : α, ‖T ω w p‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        rw [hrew, hc_sq, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      simp_rw [hinner]
      exact (ravg_mono (hT ω)).trans (le_of_eq (ravg_const 1))
    exact (ravg_mono hpt).trans (le_of_eq (ravg_const 1))
  obtain ⟨s, hs⟩ := hsamp X hX_norm hq
  refine ⟨s, ?_⟩
  rw [ravg_prod] at hs
  have hrew : ∀ w : W,
      ravg (fun p : α =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (w, p)) - avg (fun ω => X ω (w, p))‖ ^ 2) =
      ∑ p : α, ‖(q : ℂ)⁻¹ * (∑ j : Fin q, T (s j) w p) - avg (fun ω => T ω w p)‖ ^ 2 := by
    intro w
    unfold ravg
    have hterm : ∀ p : α,
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (w, p)) - avg (fun ω => X ω (w, p))‖ ^ 2 =
        c ^ 2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, T (s j) w p) - avg (fun ω => T ω w p)‖ ^ 2 := by
      intro p
      have heq : (q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (w, p)) - avg (fun ω => X ω (w, p)) =
          (c : ℂ) * ((q : ℂ)⁻¹ * (∑ j : Fin q, T (s j) w p) - avg (fun ω => T ω w p)) := by
        dsimp only [X, avg]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hc_sq, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  simp_rw [hrew] at hs
  exact hs

/-- Paper Eq. (20)-(23): Approximate the 4-tensor `FTensor` by a 1-bounded tensor `F0` measurable
with respect to a single partition `P : G → Fin K` with `K = L ^ (4 * q)` depending only on
`(L, ε)`. -/
lemma separating_tensor_approx {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r L : ℕ} (hr : 0 < r)
    (cRow cRowTilde : G × G → Fin r → ℂ)
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) (hζε : 16 * ζ ≤ ε)
    (hc_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1)
    (hcT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1)
    (hc_step : IsStep L cRowTilde)
    (hc_err : ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2)
    (hσ_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_err : ∀ h, ravg (fun z : G × G =>
      frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
      ζ ^ 2)
    (hsamp : ∀ (X : G → ((G × G × G × G) × (Fin r × Fin r × Fin r × Fin r)) → ℂ),
      ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
      ∀ {q : ℕ}, 0 < q →
        ∃ s : Fin q → G,
          ravg (fun i =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) :
    let sBase : G → G × G → Fin r → ℂ := fun h z =>
      (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
    let FTensor : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
      avg (fun h : G =>
        sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
        star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2)
    let q := Nat.ceil (4 / ε ^ 2) + 1
    let K := L ^ (4 * q)
    ∃ (P : PartFn G K) (tbl : TensorTab K r),
      let F0 : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ :=
        fun w => tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2)
      (∀ w, ∑ p, ‖F0 w p‖ ^ 2 ≤ 1) ∧
      ravg (fun w : G × G × G × G => ∑ p, ‖FTensor w p - F0 w p‖ ^ 2) ≤ ε ^ 2 := by
  intro sBase FTensor q K
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let sTilde : G → G × G → Fin r → ℂ := fun h z =>
    (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRowTilde (z + (h, h)) k))
  have hs_norm : ∀ h z, ∑ k : Fin r, ‖sBase h z k‖ ^ 2 ≤ 1 := by
    intro h z
    dsimp only [sBase]
    rw [norm_sq_unitary_conjTranspose_mulVec]
    simpa only [norm_star] using hc_norm (z + (h, h))
  have hsT_norm : ∀ h z, ∑ k : Fin r, ‖sTilde h z k‖ ^ 2 ≤ 1 := by
    intro h z
    dsimp only [sTilde]
    rw [norm_sq_unitary_conjTranspose_mulVec]
    simpa only [norm_star] using hcT_norm (z + (h, h))
  have hs_err : ∀ h : G, ravg (fun z : G × G => ∑ k : Fin r, ‖sTilde h z k - sBase h z k‖ ^ 2) ≤
      4 * ζ ^ 2 := fun h => sTilde_l2_err cRow cRowTilde σ σ_tilde hc_norm hc_err hσ_err h
  let TBase : G → G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun h w p =>
    sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
    star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2
  let TTilde : G → G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun h w p =>
    sTilde h (w.1, w.2.2.1) p.1 * star (sTilde h (w.1, w.2.2.2) p.2.1) *
    star (sTilde h (w.2.1, w.2.2.1) p.2.2.1) * sTilde h (w.2.1, w.2.2.2) p.2.2.2
  let FTilde : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
    avg (fun h : G => TTilde h w p)
  have hTT_norm : ∀ h w, ∑ p, ‖TTilde h w p‖ ^ 2 ≤ 1 := by
    intro h w
    dsimp only [TTilde]
    rw [norm_sq_tensor4 (sTilde h (w.1, w.2.2.1)) (fun i => star (sTilde h (w.1, w.2.2.2) i))
      (fun i => star (sTilde h (w.2.1, w.2.2.1) i)) (sTilde h (w.2.1, w.2.2.2))]
    have h0 := hsT_norm h (w.1, w.2.2.1)
    have h1 : ∑ i, ‖star (sTilde h (w.1, w.2.2.2) i)‖ ^ 2 ≤ 1 := by
      simpa only [norm_star] using hsT_norm h (w.1, w.2.2.2)
    have h2 : ∑ i, ‖star (sTilde h (w.2.1, w.2.2.1) i)‖ ^ 2 ≤ 1 := by
      simpa only [norm_star] using hsT_norm h (w.2.1, w.2.2.1)
    have h3 := hsT_norm h (w.2.1, w.2.2.2)
    have hnn : ∀ v : Fin r → ℂ, 0 ≤ ∑ i, ‖v i‖ ^ 2 := fun _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
    have ha : (∑ i, ‖sTilde h (w.1, w.2.2.1) i‖ ^ 2) *
        (∑ i, ‖star (sTilde h (w.1, w.2.2.2) i)‖ ^ 2) ≤ 1 := by
      nlinarith only [h0, h1, hnn (sTilde h (w.1, w.2.2.1)),
        hnn (fun i => star (sTilde h (w.1, w.2.2.2) i))]
    have hb : (∑ i, ‖star (sTilde h (w.2.1, w.2.2.1) i)‖ ^ 2) *
        (∑ i, ‖sTilde h (w.2.1, w.2.2.2) i‖ ^ 2) ≤ 1 := by
      nlinarith only [h2, h3, hnn (fun i => star (sTilde h (w.2.1, w.2.2.1) i)),
        hnn (sTilde h (w.2.1, w.2.2.2))]
    have hna : 0 ≤ (∑ i, ‖sTilde h (w.1, w.2.2.1) i‖ ^ 2) *
        (∑ i, ‖star (sTilde h (w.1, w.2.2.2) i)‖ ^ 2) := mul_nonneg (hnn _) (hnn _)
    have hnb : 0 ≤ (∑ i, ‖star (sTilde h (w.2.1, w.2.2.1) i)‖ ^ 2) *
        (∑ i, ‖sTilde h (w.2.1, w.2.2.2) i‖ ^ 2) := mul_nonneg (hnn _) (hnn _)
    nlinarith only [ha, hb, hna, hnb]
  -- Step 1: `‖FTensor - FTilde‖₂² ≤ 64 * ζ²`.
  have hF_diff : ravg (fun w : G × G × G × G => ∑ p, ‖FTensor w p - FTilde w p‖ ^ 2) ≤
      64 * ζ ^ 2 := by
    have h1 := tensor4_avg_l2_err sBase sTilde hs_norm hsT_norm hs_err
    linarith only [h1]
  -- Step 2: Sample `q` shifts via `hilbert_sample_vec`.
  have hq_pos : 0 < q := Nat.succ_pos _
  obtain ⟨s, hF0_samp⟩ := hilbert_sample_vec TTilde hTT_norm hq_pos hsamp
  let F0 : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
    (q : ℂ)⁻¹ * ∑ j : Fin q, TTilde (s j) w p
  -- Step 3: `F0` has norm `≤ 1` pointwise and `‖FTensor - F0‖₂² ≤ ε²`.
  have hF0_norm : ∀ w, ∑ p, ‖F0 w p‖ ^ 2 ≤ 1 := by
    intro w
    have hpt : ∀ p, ‖F0 w p‖ ^ 2 ≤ ravg (fun j : Fin q => ‖TTilde (s j) w p‖ ^ 2) := by
      intro p
      have heq : F0 w p = avg (fun j : Fin q => TTilde (s j) w p) := by
        unfold F0 avg; simp [Fintype.card_fin]
      rw [heq]
      exact norm_avg_sq_le _
    calc ∑ p, ‖F0 w p‖ ^ 2
        ≤ ∑ p, ravg (fun j : Fin q => ‖TTilde (s j) w p‖ ^ 2) := Finset.sum_le_sum fun p _ => hpt p
      _ = ravg (fun j : Fin q => ∑ p, ‖TTilde (s j) w p‖ ^ 2) := by
          unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ravg (fun _ : Fin q => (1 : ℝ)) := ravg_mono fun j => hTT_norm (s j) w
      _ = 1 := ravg_const 1
  have hF0_err : ravg (fun w : G × G × G × G => ∑ p, ‖FTensor w p - F0 w p‖ ^ 2) ≤ ε ^ 2 := by
    have hpt : ∀ w, ∑ p, ‖FTensor w p - F0 w p‖ ^ 2 ≤
        2 * (∑ p, ‖FTensor w p - FTilde w p‖ ^ 2) +
        2 * (∑ p, ‖F0 w p - FTilde w p‖ ^ 2) := by
      intro w
      calc ∑ p, ‖FTensor w p - F0 w p‖ ^ 2
          ≤ ∑ p, (2 * ‖FTensor w p - FTilde w p‖ ^ 2 + 2 * ‖F0 w p - FTilde w p‖ ^ 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have htri : ‖FTensor w p - F0 w p‖ ≤
                ‖FTensor w p - FTilde w p‖ + ‖F0 w p - FTilde w p‖ := by
              have h := norm_sub_le (FTensor w p - FTilde w p) (F0 w p - FTilde w p)
              simpa only [sub_sub_sub_cancel_right] using h
            have hsq : ‖FTensor w p - F0 w p‖ ^ 2 ≤
                (‖FTensor w p - FTilde w p‖ + ‖F0 w p - FTilde w p‖) ^ 2 := by
              nlinarith only [htri, norm_nonneg (FTensor w p - F0 w p),
                norm_nonneg (FTensor w p - FTilde w p), norm_nonneg (F0 w p - FTilde w p)]
            nlinarith only [hsq, sq_nonneg (‖FTensor w p - FTilde w p‖ - ‖F0 w p - FTilde w p‖)]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hq_ge : 4 / ε ^ 2 ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [q]; push_cast; linarith)
    have hq_inv : (q : ℝ)⁻¹ ≤ ε ^ 2 / 4 := by
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hq_pos) (by positivity)]
      have : (ε ^ 2 / 4)⁻¹ = 4 / ε ^ 2 := by field_simp [hε.ne']
      linarith
    have hζ_bd : 64 * ζ ^ 2 ≤ ε ^ 2 / 4 := by nlinarith
    calc ravg (fun w => ∑ p, ‖FTensor w p - F0 w p‖ ^ 2)
        ≤ 2 * ravg (fun w => ∑ p, ‖FTensor w p - FTilde w p‖ ^ 2) +
          2 * ravg (fun w => ∑ p, ‖F0 w p - FTilde w p‖ ^ 2) := by
            refine (ravg_mono hpt).trans ?_
            rw [ravg_add, ravg_const_mul, ravg_const_mul]
      _ ≤ 2 * (64 * ζ ^ 2) + 2 * (q : ℝ)⁻¹ := by linarith [hF_diff, hF0_samp]
      _ ≤ ε ^ 2 := by linarith
  -- Step 4: Build common partition `P : G → Fin K` with `K = L ^ (4 * q)`.
  have hsT_step : ∀ j : Fin q, IsStep (L * L) (sTilde (s j)) := by
    intro j
    have h1 : IsStep L (fun z : G × G => cRowTilde (z + (s j, s j))) :=
      isStep_translate hc_step (s j)
    have h2 : IsStep (L * L) (fun z : G × G => (σ_tilde (s j) z, cRowTilde (z + (s j, s j)))) :=
      isStep_pair (hσ_step (s j)) h1
    exact isStep_map h2 fun p =>
      (p.1 : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (p.2 k))
  choose pj qj tblj htblj using hsT_step
  have hcardK : Fintype.card (Fin q → Fin (L * L) × Fin (L * L)) = K := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, K]
    rw [show L * L * (L * L) = L ^ 4 by ring, ← pow_mul]
  let eK : (Fin q → Fin (L * L) × Fin (L * L)) ≃ Fin K := Fintype.equivOfCardEq (by simp [hcardK])
  let P : G → Fin K := fun a => eK (fun j => (pj j a, qj j a))
  let sTab : Fin q → Fin K → Fin K → Fin r → ℂ := fun j c1 c2 =>
    tblj j (eK.symm c1 j).1 (eK.symm c2 j).2
  let tbl : Fin K → Fin K → Fin K → Fin K → Fin r × Fin r × Fin r × Fin r → ℂ :=
    fun c0 c1 d0 d1 p =>
      (q : ℂ)⁻¹ * ∑ j : Fin q,
        sTab j c0 d0 p.1 * star (sTab j c0 d1 p.2.1) *
        star (sTab j c1 d0 p.2.2.1) * sTab j c1 d1 p.2.2.2
  have hF0_eq : ∀ w : G × G × G × G,
      tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2) = F0 w := by
    intro w
    funext p
    simp only [tbl, sTab, P, eK.symm_apply_apply, F0, TTilde]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← htblj j w.1 w.2.2.1, ← htblj j w.1 w.2.2.2,
      ← htblj j w.2.1 w.2.2.1, ← htblj j w.2.1 w.2.2.2]
  refine ⟨P, tbl, ?_, ?_⟩
  · intro w; dsimp only; rw [hF0_eq w]; exact hF0_norm w
  · dsimp only
    have hrew : (fun w : G × G × G × G =>
        ∑ p, ‖FTensor w p - tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2) p‖ ^ 2) =
        fun w => ∑ p, ‖FTensor w p - F0 w p‖ ^ 2 := by
      funext w; rw [hF0_eq w]
    rw [hrew]; exact hF0_err


/- ### 5.8 Test Field Class `X_K` and Step Approximation (Paper Eq. 24-25) -/

def matUnit {r : ℕ} (u v : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => if i = u ∧ j = v then 1 else 0

def IsTestField {G : Type*} {r : ℕ} (K : ℕ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ (h : G × G → ℂ) (v w : G → ℂ) (u v' : Fin r) (isIm : Bool),
    IsStep (K ^ 3) h ∧ (∀ z, ‖h z‖ ≤ 1) ∧ (∀ a, ‖v a‖ ≤ 1) ∧ (∀ b, ‖w b‖ ≤ 1) ∧
    ∀ a b,
      let H : Matrix (Fin r) (Fin r) ℂ := (h (a, b) * v a * w b) • matUnit u v'
      X (a, b) = if isIm then ((2 * Complex.I)⁻¹ : ℂ) • (H - Hᴴ) else (2⁻¹ : ℂ) • (H + Hᴴ)

lemma frobSq_matUnit {r : ℕ} (u v : Fin r) : frobSq (matUnit u v) = 1 := by
  unfold frobSq matUnit
  rw [Finset.sum_eq_single u (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single v (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma isTestField_isHermitian {G : Type*} {r K : ℕ}
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} (hX : IsTestField K X) (z : G × G) :
    (X z).IsHermitian := by
  rcases hX with ⟨h, v, w, u, v', isIm, _, _, _, _, hXeq⟩
  rcases z with ⟨a, b⟩
  rw [hXeq a b]
  set H : Matrix (Fin r) (Fin r) ℂ := (h (a, b) * v a * w b) • matUnit u v'
  cases isIm
  · change ((2⁻¹ : ℂ) • (H + Hᴴ))ᴴ = (2⁻¹ : ℂ) • (H + Hᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [h2, add_comm]
  · change (((2 * Complex.I)⁻¹ : ℂ) • (H - Hᴴ))ᴴ = ((2 * Complex.I)⁻¹ : ℂ) • (H - Hᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have h2i : star ((2 * Complex.I)⁻¹ : ℂ) = -((2 * Complex.I)⁻¹ : ℂ) := by
      simp
    rw [h2i, neg_smul, ← smul_neg, neg_sub]

lemma isTestField_frobSq_le_one {G : Type*} {r K : ℕ}
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} (hX : IsTestField K X) (z : G × G) :
    frobSq (X z) ≤ 1 := by
  rcases hX with ⟨h, v, w, u, v', isIm, _, hh, hv, hw, hXeq⟩
  rcases z with ⟨a, b⟩
  rw [hXeq a b]
  set c : ℂ := h (a, b) * v a * w b
  set H : Matrix (Fin r) (Fin r) ℂ := c • matUnit u v'
  have hc : ‖c‖ ≤ 1 := by
    dsimp only [c]; rw [norm_mul, norm_mul]
    have h1 : ‖h (a, b)‖ * ‖v a‖ ≤ 1 :=
      by nlinarith [hh (a, b), hv a, norm_nonneg (h (a, b)), norm_nonneg (v a)]
    nlinarith [hw b, mul_nonneg (norm_nonneg (h (a, b))) (norm_nonneg (v a)), norm_nonneg (w b)]
  have hHf : frobSq H ≤ 1 := by
    have h1 : frobSq H = ‖c‖ ^ 2 * frobSq (matUnit u v') := by
      unfold frobSq H; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [h1, frobSq_matUnit, mul_one]
    nlinarith [norm_nonneg c]
  have hHhf : frobSq Hᴴ = frobSq H := by
    unfold frobSq; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.conjTranspose_apply, norm_star]
  have hpair : ∀ (α : ℂ) (s : ℂ), ‖α‖ = 1 / 2 → ‖s‖ = 1 →
      frobSq (α • (H + s • Hᴴ)) ≤ 1 := by
    intro α s hα hs
    unfold frobSq
    have hpt : ∀ i j,
      ‖(α • (H + s • Hᴴ)) i j‖ ^ 2 ≤ (1 / 2) * ‖H i j‖ ^ 2 + (1 / 2) * ‖Hᴴ i j‖ ^ 2 := by
      intro i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, norm_mul, hα]
      have htri : ‖H i j + s * Hᴴ i j‖ ≤ ‖H i j‖ + ‖Hᴴ i j‖ := by
        calc ‖H i j + s * Hᴴ i j‖ ≤ ‖H i j‖ + ‖s * Hᴴ i j‖ := norm_add_le _ _
          _ = ‖H i j‖ + ‖Hᴴ i j‖ := by rw [norm_mul, hs, one_mul]
      have hsq : ‖H i j + s * Hᴴ i j‖ ^ 2 ≤ 2 * ‖H i j‖ ^ 2 + 2 * ‖Hᴴ i j‖ ^ 2 := by
        nlinarith only [htri, norm_nonneg (H i j + s * Hᴴ i j), norm_nonneg (H i j),
          norm_nonneg (Hᴴ i j), sq_nonneg (‖H i j‖ - ‖Hᴴ i j‖)]
      rw [mul_pow]
      nlinarith only [hsq]
    calc ∑ i, ∑ j, ‖(α • (H + s • Hᴴ)) i j‖ ^ 2
        ≤ ∑ i, ∑ j, ((1 / 2) * ‖H i j‖ ^ 2 + (1 / 2) * ‖Hᴴ i j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (1 / 2) * frobSq H + (1 / 2) * frobSq Hᴴ := by
          unfold frobSq
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 1 := by rw [hHhf]; linarith
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := hpair (2⁻¹ : ℂ) 1 (by simp) (by simp)
    simpa only [one_smul] using h1
  · simp only [↓reduceIte]
    have h1 := hpair ((2 * Complex.I)⁻¹ : ℂ) (-1)
      (by rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; norm_num) (by simp)
    have heq : H + (-1 : ℂ) • Hᴴ = H - Hᴴ := by ext i j; simp [sub_eq_add_neg]
    rw [heq] at h1
    exact h1

/-- Paper Eq. (25): Every `X ∈ X_K` admits a Hermitian contraction step approximant `X_e`
with pointwise Frobenius error `≤ e` and step complexity `K^3 * (2*M+1)^2`. -/
lemma testField_step_approx {G : Type*} {r K : ℕ}
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} (hX : IsTestField K X)
    {e : ℝ} (he : 0 < e)
    (roundDisk : ℕ → ℂ → ℂ) (roundDiskIdx : (M : ℕ) → ℂ → Fin ((2 * M + 1) * (2 * M + 1)))
    (h_rd_val : ∀ M, ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z,
      roundDisk M z = f (roundDiskIdx M z))
    (h_rd_le : ∀ M z, ‖roundDisk M z‖ ≤ 1)
    (h_rd_err : ∀ M, 0 < M → ∀ z, ‖z‖ ≤ 1 → ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ)) :
    let M := Nat.ceil (8 / e) + 1
    ∃ Xe : G × G → Matrix (Fin r) (Fin r) ℂ,
      IsStep (K ^ 3 * ((2 * M + 1) * (2 * M + 1))) Xe ∧
      (∀ z, (Xe z).IsHermitian) ∧
      (∀ z, frobSq (Xe z) ≤ 1) ∧
      (∀ z, frobSq (Xe z - X z) ≤ e ^ 2) := by
  intro M
  rcases hX with ⟨h, v, w, u, v', isIm, hh_step, hh_bd, hv_bd, hw_bd, hXeq⟩
  have hM_pos : 0 < M := Nat.succ_pos _
  let vRd : G → ℂ := fun a => roundDisk M (v a)
  let wRd : G → ℂ := fun b => roundDisk M (w b)
  let Xe : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    let H : Matrix (Fin r) (Fin r) ℂ := (h z * vRd z.1 * wRd z.2) • matUnit u v'
    if isIm then ((2 * Complex.I)⁻¹ : ℂ) • (H - Hᴴ) else (2⁻¹ : ℂ) • (H + Hᴴ)
  have hXe_test : IsTestField K Xe :=
    ⟨h, vRd, wRd, u, v', isIm, hh_step, hh_bd, fun a => h_rd_le M (v a),
      fun b => h_rd_le M (w b), fun a b => rfl⟩
  have hXe_step : IsStep (K ^ 3 * ((2 * M + 1) * (2 * M + 1))) Xe := by
    rcases h_rd_val M with ⟨f_rd, hf_rd⟩
    have hvw_step : IsStep ((2 * M + 1) * (2 * M + 1)) (fun z : G × G => (vRd z.1, wRd z.2)) :=
      ⟨fun a => roundDiskIdx M (v a), fun b => roundDiskIdx M (w b),
        fun i j => (f_rd i, f_rd j), fun a b => by simp only [vRd, wRd, hf_rd]⟩
    have hpair := isStep_pair hh_step hvw_step
    exact isStep_map hpair fun p =>
      let H : Matrix (Fin r) (Fin r) ℂ := (p.1 * p.2.1 * p.2.2) • matUnit u v'
      if isIm then ((2 * Complex.I)⁻¹ : ℂ) • (H - Hᴴ) else (2⁻¹ : ℂ) • (H + Hᴴ)
  have hXe_err : ∀ z, frobSq (Xe z - X z) ≤ e ^ 2 := by
    intro ⟨a, b⟩
    have hM_ge : 8 / e ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith)
    have herr_step : 4 / (M : ℝ) ≤ e / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have h1 : 8 ≤ (M : ℝ) * e := (div_le_iff₀ he).mp hM_ge
      linarith
    have hv_err : ‖vRd a - v a‖ ≤ e / 2 := by
      rw [norm_sub_rev]; exact (h_rd_err M hM_pos (v a) (hv_bd a)).trans herr_step
    have hw_err : ‖wRd b - w b‖ ≤ e / 2 := by
      rw [norm_sub_rev]; exact (h_rd_err M hM_pos (w b) (hw_bd b)).trans herr_step
    set Δc : ℂ := h (a, b) * vRd a * wRd b - h (a, b) * v a * w b
    have hΔc : ‖Δc‖ ≤ e := by
      have heq : Δc = h (a, b) * ((vRd a - v a) * wRd b + v a * (wRd b - w b)) := by
        dsimp only [Δc]; ring
      rw [heq, norm_mul]
      have h1 : ‖(vRd a - v a) * wRd b + v a * (wRd b - w b)‖ ≤ e := by
        calc ‖(vRd a - v a) * wRd b + v a * (wRd b - w b)‖
            ≤ ‖(vRd a - v a) * wRd b‖ + ‖v a * (wRd b - w b)‖ := norm_add_le _ _
          _ = ‖vRd a - v a‖ * ‖wRd b‖ + ‖v a‖ * ‖wRd b - w b‖ := by rw [norm_mul, norm_mul]
          _ ≤ (e / 2) * 1 + 1 * (e / 2) := by
              have h1a : ‖vRd a - v a‖ * ‖wRd b‖ ≤ (e / 2) * 1 :=
                mul_le_mul hv_err (h_rd_le M (w b)) (norm_nonneg _) (by positivity)
              have h1b : ‖v a‖ * ‖wRd b - w b‖ ≤ 1 * (e / 2) :=
                mul_le_mul (hv_bd a) hw_err (norm_nonneg _) zero_le_one
              linarith
          _ = e := by ring
      have h2 := mul_le_mul (hh_bd (a, b)) h1 (norm_nonneg _) zero_le_one
      linarith
    set ΔH : Matrix (Fin r) (Fin r) ℂ := Δc • matUnit u v'
    have hΔHf : frobSq ΔH ≤ e ^ 2 := by
      have h1 : frobSq ΔH = ‖Δc‖ ^ 2 * frobSq (matUnit u v') := by
        unfold frobSq ΔH; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [h1, frobSq_matUnit, mul_one]
      nlinarith [norm_nonneg Δc]
    have hΔHhf : frobSq ΔHᴴ = frobSq ΔH := by
      unfold frobSq; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.conjTranspose_apply, norm_star]
    have hdiff_eq : Xe (a, b) - X (a, b) =
        if isIm then ((2 * Complex.I)⁻¹ : ℂ) • (ΔH - ΔHᴴ) else (2⁻¹ : ℂ) • (ΔH + ΔHᴴ) := by
      rw [hXeq a b]
      dsimp only [Xe, ΔH, Δc]
      cases isIm <;> {
        simp only [Bool.false_eq_true, ↓reduceIte]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.conjTranspose_apply, smul_eq_mul, star_sub, star_mul']
        ring }
    rw [hdiff_eq]
    have hpair : ∀ (α : ℂ) (s : ℂ), ‖α‖ = 1 / 2 → ‖s‖ = 1 →
        frobSq (α • (ΔH + s • ΔHᴴ)) ≤ e ^ 2 := by
      intro α s hα hs
      unfold frobSq
      have hpt : ∀ i j, ‖(α • (ΔH + s • ΔHᴴ)) i j‖ ^ 2 ≤
          (1 / 2) * ‖ΔH i j‖ ^ 2 + (1 / 2) * ‖ΔHᴴ i j‖ ^ 2 := by
        intro i j
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, norm_mul, hα]
        have htri : ‖ΔH i j + s * ΔHᴴ i j‖ ≤ ‖ΔH i j‖ + ‖ΔHᴴ i j‖ := by
          calc ‖ΔH i j + s * ΔHᴴ i j‖ ≤ ‖ΔH i j‖ + ‖s * ΔHᴴ i j‖ := norm_add_le _ _
            _ = ‖ΔH i j‖ + ‖ΔHᴴ i j‖ := by rw [norm_mul, hs, one_mul]
        have hsq : ‖ΔH i j + s * ΔHᴴ i j‖ ^ 2 ≤ 2 * ‖ΔH i j‖ ^ 2 + 2 * ‖ΔHᴴ i j‖ ^ 2 := by
          nlinarith only [htri, norm_nonneg (ΔH i j + s * ΔHᴴ i j), norm_nonneg (ΔH i j),
            norm_nonneg (ΔHᴴ i j), sq_nonneg (‖ΔH i j‖ - ‖ΔHᴴ i j‖)]
        rw [mul_pow]; nlinarith only [hsq]
      calc ∑ i, ∑ j, ‖(α • (ΔH + s • ΔHᴴ)) i j‖ ^ 2
          ≤ ∑ i, ∑ j, ((1 / 2) * ‖ΔH i j‖ ^ 2 + (1 / 2) * ‖ΔHᴴ i j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = (1 / 2) * frobSq ΔH + (1 / 2) * frobSq ΔHᴴ := by
            unfold frobSq; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ e ^ 2 := by rw [hΔHhf]; linarith
    cases isIm
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [one_smul] using hpair (2⁻¹ : ℂ) 1 (by simp) (by simp)
    · simp only [↓reduceIte]
      have h1 := hpair ((2 * Complex.I)⁻¹ : ℂ) (-1)
        (by rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          mul_one]; norm_num) (by simp)
      have heq : ΔH + (-1 : ℂ) • ΔHᴴ = ΔH - ΔHᴴ := by ext i j; simp [sub_eq_add_neg]
      rw [heq] at h1; exact h1
  exact ⟨Xe, hXe_step, isTestField_isHermitian hXe_test, isTestField_frobSq_le_one hXe_test,
    hXe_err⟩



/- ### 5.9 Separating Detection (Paper Lemma 4.1) -/

/-- Diagonal-averaged field `V_X(d) = E_t Φ(d+t, t)ᴴ X(d+t, t) Φ(d+t, t)`. -/
noncomputable def VField {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j =>
    avg (fun t : G =>
      ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
        (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) i j)

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]; ring

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ fun _ => rfl]

lemma ravg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ravg (fun a => f (e a)) = ravg f := by
  unfold ravg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ fun _ => rfl]

lemma norm_avg_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := by
  unfold avg ravg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma ravg_sq_le_ravg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (ravg f) ^ 2 ≤ ravg (fun x => (f x) ^ 2) := by
  unfold ravg
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  rw [mul_pow]
  have h2 : ((Fintype.card α : ℝ)⁻¹) ^ 2 * (∑ x : α, f x) ^ 2 ≤
      ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((Fintype.card α : ℝ) * ∑ x : α, f x ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((Fintype.card α : ℝ) * ∑ x : α, f x ^ 2) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x ^ 2 := by
    field_simp [hN.ne']
  linarith

lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = (Aᴴ * A).trace.re := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_trace_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have h1 : ‖(Aᴴ * B).trace‖ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_star]
  have hcs : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ frobSq A * frobSq B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simpa only [frobSq, Fintype.sum_prod_type] using h
  have hnn := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hsq : ‖(Aᴴ * B).trace‖ ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
    have hsum_nn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (Aᴴ * B).trace]
  nlinarith [norm_nonneg (Aᴴ * B).trace]

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [add_sq, frobNorm_sq, frobNorm_sq]
    have hpt : ∀ i j, ‖(A + B) i j‖ ^ 2 ≤ ‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2 := by
      intro i j
      rw [Matrix.add_apply]
      have h1 : ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
      nlinarith [norm_nonneg (A i j + B i j), norm_nonneg (A i j), norm_nonneg (B i j)]
    have hsum : frobSq (A + B) ≤
        frobSq A + 2 * (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) + frobSq B := by
      calc frobSq (A + B)
          ≤ ∑ i : m, ∑ j : n, (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = _ := by unfold frobSq; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ ≤ frobNorm A * frobNorm B := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
      have h2 : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq]
        simpa only [frobSq, Fintype.sum_prod_type] using h
      have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]
    linarith
  have hnn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm frobSq
  have h : ∑ i : m, ∑ j : n, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma frobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    calc ∑ i : m, ∑ j : n, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : m, ∑ j : n, (∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ‖B l j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : ‖(A * B) i j‖ ≤ ∑ l : k, ‖A i l‖ * ‖B l j‖ := by
            simp only [Matrix.mul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset k)
            (fun l => ‖A i l‖) (fun l => ‖B l j‖)
          nlinarith [norm_nonneg ((A * B) i j)]
      _ = (∑ i : m, ∑ l : k, ‖A i l‖ ^ 2) * (∑ j : n, ∑ l : k, ‖B l j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      _ = (∑ i : m, ∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ∑ j : n, ‖B l j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  unfold frobNorm
  rw [← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

lemma frobSq_tracelessProj_le {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (A : Matrix (Fin r) (Fin r) ℂ) :
    frobSq (tracelessProj R A) ≤ frobSq A := by
  have h1 : frobSq (tracelessProj R A) = ((tracelessProj R A)ᴴ * A).trace.re := by
    rw [frobSq_eq_trace_re, ← tracelessProj_self_adjoint hR, tracelessProj_idem hR]
  have hle : ((tracelessProj R A)ᴴ * A).trace.re ≤ frobNorm (tracelessProj R A) * frobNorm A :=
    (Complex.re_le_norm _).trans (norm_trace_mul_le_frobNorm _ _)
  rw [← h1, ← frobNorm_sq (tracelessProj R A)] at hle
  have hnorm : frobNorm (tracelessProj R A) ≤ frobNorm A := by
    by_cases h0 : frobNorm (tracelessProj R A) = 0
    · rw [h0]; exact frobNorm_nonneg A
    · have hpos : 0 < frobNorm (tracelessProj R A) :=
        lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h0)
      nlinarith
  rw [← frobNorm_sq, ← frobNorm_sq]
  nlinarith [frobNorm_nonneg (tracelessProj R A), frobNorm_nonneg A]

lemma frobSq_tracelessProj_matUnit_diag {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (l : Fin r) :
    frobSq (tracelessProj R (matUnit l l)) = (R l l).re ^ 2 / 2 := by
  have hRh : Rᴴ = R := hR.1.eq
  have hRR : R * R = R := hR.2.1
  have hRll_real : R l l = ((R l l).re : ℂ) := by
    have hconj : star (R l l) = R l l := by
      have := congr_fun (congr_fun hRh l) l
      simpa only [Matrix.conjTranspose_apply] using this
    exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hconj)).symm
  have hRE : R * matUnit l l * R = Matrix.of fun i j => R i l * R l j := by
    ext i j
    simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
    rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have htr : (R * matUnit l l * R).trace = R l l := by
    rw [hRE, Matrix.trace]
    have hsum : ∑ i : Fin r, R i l * R l i = (R * R) l l := by
      simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simpa only [Matrix.diag_apply, Matrix.of_apply, hRR] using hsum
  have hRE_sq : (R * matUnit l l * R)ᴴ * (R * matUnit l l * R) =
      (R l l) • (R * matUnit l l * R) := by
    ext i j
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh]
    have hE_h : (matUnit l l)ᴴ = matUnit l l := by
      ext a b; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
      by_cases h : b = l ∧ a = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (a = l ∧ b = l) := fun ⟨ha, hb⟩ => h ⟨hb, ha⟩
        simp [h, h2]
    rw [hE_h, Matrix.mul_assoc, Matrix.mul_assoc, hRE]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    calc ∑ x : Fin r, R i x * ∑ y : Fin r, (if x = l ∧ y = l then (1 : ℂ) else 0) *
            ∑ z : Fin r, R y z * (R z l * R l j)
        = R i l * ∑ z : Fin r, R l z * (R z l * R l j) := by
          rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
          congr 1
          rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
          simp
      _ = R i l * ((∑ z : Fin r, R l z * R z l) * R l j) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = R l l * (R i l * R l j) := by
          have hrr : ∑ z : Fin r, R l z * R z l = R l l := by
            have := congr_fun (congr_fun hRR l) l
            simpa only [Matrix.mul_apply] using this
          rw [hrr]; ring
  rw [frobSq_eq_trace_re, ← tracelessProj_self_adjoint hR, tracelessProj_idem hR]
  unfold tracelessProj
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hRh, htr, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h1 : ((R * matUnit l l * R)ᴴ * matUnit l l).trace = R l l * R l l := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh]
    have hE_h : (matUnit l l)ᴴ = matUnit l l := by
      ext a b; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
      by_cases h : b = l ∧ a = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (a = l ∧ b = l) := fun ⟨ha, hb⟩ => h ⟨hb, ha⟩
        simp [h, h2]
    rw [hE_h, Matrix.mul_assoc]
    have h2 : (R * (matUnit l l * R * matUnit l l)).trace =
        ((R * matUnit l l * R) * matUnit l l).trace := by simp only [Matrix.mul_assoc]
    rw [h2, hRE]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matUnit, Matrix.of_apply]
    rw [Finset.sum_eq_single l (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have h2 : (R * matUnit l l).trace = R l l := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matUnit, Matrix.of_apply]
    rw [Finset.sum_eq_single l (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have h3 : star ((1 / 2 : ℂ) * R l l) = (1 / 2 : ℂ) * R l l := by
    rw [hRll_real]; simp
  rw [h1, h2, h3, hRll_real]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  norm_num; ring

lemma R_diag_re_nonneg {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (l : Fin r) : 0 ≤ (R l l).re := by
  have h1 : (R l l).re = ∑ i : Fin r, ‖R i l‖ ^ 2 := by
    have hrr := congr_fun (congr_fun hR.2.1 l) l
    rw [← hrr]
    simp only [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hli : R l i = star (R i l) := by
      have := congr_fun (congr_fun hR.1.eq l) i
      simpa only [Matrix.conjTranspose_apply] using this.symm
    rw [hli, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Complex test field bound from real/imaginary Hermitian test fields `X_K`. -/
lemma complex_test_field_bound {G : Type*} [AddCommGroup G] [Fintype G] {r K : ℕ}
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ) {ν : ℝ}
    (hX_all : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X →
      ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) ≤ ν)
    (h : G × G → ℂ) (hh_step : IsStep (K ^ 3) h) (hh_bd : ∀ z, ‖h z‖ ≤ 1)
    (v w : G → ℂ) (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ b, ‖w b‖ ≤ 1) (u v' : Fin r) :
    let H : G × G → Matrix (Fin r) (Fin r) ℂ :=
      fun z => (h z * v z.1 * w z.2) • matUnit u v'
    ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ H d)) else 0) ≤
      2 * ν := by
  intro H
  let Xre : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => (2⁻¹ : ℂ) • (H z + (H z)ᴴ)
  let Xim : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => ((2 * Complex.I)⁻¹ : ℂ) • (H z - (H z)ᴴ)
  have hXre : IsTestField K Xre :=
    ⟨h, v, w, u, v', false, hh_step, hh_bd, hv, hw, fun a b => rfl⟩
  have hXim : IsTestField K Xim :=
    ⟨h, v, w, u, v', true, hh_step, hh_bd, hv, hw, fun a b => rfl⟩
  have hH_eq : ∀ z, H z = Xre z + Complex.I • Xim z := by
    intro z; ext i j
    simp only [Xre, Xim, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  have hV_eq : ∀ d, VField Φ H d = VField Φ Xre d + Complex.I • VField Φ Xim d := by
    intro d; ext i j
    simp only [VField, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, avg]
    rw [mul_left_comm Complex.I, ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hH_eq (d + t, t)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hD_eq : ∀ d, tracelessProj (R d) (VField Φ H d) =
      tracelessProj (R d) (VField Φ Xre d) + Complex.I • tracelessProj (R d) (VField Φ Xim d) := by
    intro d
    rw [hV_eq d]
    unfold tracelessProj
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, smul_sub, mul_add, add_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpt : ∀ d, (if Q d then frobNorm (tracelessProj (R d) (VField Φ H d)) else 0) ≤
      (if Q d then frobNorm (tracelessProj (R d) (VField Φ Xre d)) else 0) +
      (if Q d then frobNorm (tracelessProj (R d) (VField Φ Xim d)) else 0) := by
    intro d
    split_ifs with hQ
    · rw [hD_eq d]
      have h1 := frobNorm_add_le (tracelessProj (R d) (VField Φ Xre d))
        (Complex.I • tracelessProj (R d) (VField Φ Xim d))
      rw [frobNorm_smul, Complex.norm_I, one_mul] at h1
      exact h1
    · linarith
  calc ravg (fun d => if Q d then frobNorm (tracelessProj (R d) (VField Φ H d)) else 0)
      ≤ ravg (fun d =>
          (if Q d then frobNorm (tracelessProj (R d) (VField Φ Xre d)) else 0) +
          (if Q d then frobNorm (tracelessProj (R d) (VField Φ Xim d)) else 0)) := ravg_mono hpt
    _ = ravg (fun d => if Q d then frobNorm (tracelessProj (R d) (VField Φ Xre d)) else 0) +
        ravg (fun d => if Q d then frobNorm (tracelessProj (R d) (VField Φ Xim d)) else 0) :=
        ravg_add _ _
    _ ≤ ν + ν := add_le_add (hX_all Xre hXre) (hX_all Xim hXim)
    _ = 2 * ν := by ring

lemma norm_unitary_entry_le_one {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (i j : Fin r) :
    ‖(U : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ 1 := by
  have hU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hjj := congr_fun (congr_fun hU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
  have hsum : ∑ k : Fin r, ‖(U : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 = 1 := by
    have hre := congr_arg Complex.re hjj
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖(U : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => ‖(U : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : Matrix (Fin r) (Fin r) ℂ) i j)]

/-- General 3-index tensor trace expansion: expands `Tr((U * BM * Uᴴ)ᴴ * M)` into a sum over `r^10`
rank-1 matrix-unit traces `Tr(B_{α,β}ᴴ * (Φ0ᴴ * H * Φ0))`. -/
lemma trace_tensor3_expand {r : ℕ}
    (Φ0 A0 C0 : Matrix (Fin r) (Fin r) ℂ)
    (B : Fin r × Fin r → Fin r × Fin r → Matrix (Fin r) (Fin r) ℂ)
    (M : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) :
    let U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      Matrix.of fun p q => Φ0 p.1 q.1 * A0 p.2.1 q.2.1 * C0 p.2.2 q.2.2
    let BM : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      Matrix.of fun p q => B p.2 q.2 p.1 q.1
    ((U * BM * Uᴴ)ᴴ * M).trace =
      ∑ idx : (Fin r × Fin r) × (Fin r × Fin r) × (Fin r × Fin r) ×
          (Fin r × Fin r) × (Fin r × Fin r),
        let u := idx.1.1; let v := idx.1.2
        let ρ := idx.2.1; let σ := idx.2.2.1
        let α := idx.2.2.2.1; let β := idx.2.2.2.2
        ((B α β)ᴴ * (Φ0ᴴ * ((M (v, σ) (u, ρ) *
          (star (A0 σ.1 α.1) * star (C0 σ.2 α.2) * A0 ρ.1 β.1 * C0 ρ.2 β.2)) •
          matUnit v u) * Φ0)).trace := by
  intro U BM
  have hterm_val : ∀ (u v : Fin r) (ρ σ α β : Fin r × Fin r),
      ((B α β)ᴴ * (Φ0ᴴ * ((M (v, σ) (u, ρ) *
        (star (A0 σ.1 α.1) * star (C0 σ.2 α.2) * A0 ρ.1 β.1 * C0 ρ.2 β.2)) •
        matUnit v u) * Φ0)).trace =
      ∑ b : Fin r, ∑ a : Fin r,
        star (B α β a b) *
        (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
        (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := by
    intro u v ρ σ α β
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      matUnit, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u (fun k _ hk => by simp [hk]) (by simp)]
    rw [Finset.sum_eq_single v (fun j _ hj => by simp [hj]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one]
    ring
  have hlhs : ((U * BM * Uᴴ)ᴴ * M).trace =
      ∑ u : Fin r, ∑ ρ : Fin r × Fin r, ∑ v : Fin r, ∑ σ : Fin r × Fin r,
        ∑ b : Fin r, ∑ β : Fin r × Fin r, ∑ a : Fin r, ∑ α : Fin r × Fin r,
          star (B α β a b) *
          (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [U, BM, Matrix.of_apply, star_mul']
    ring
  rw [hlhs]
  have hrhs : (∑ idx : (Fin r × Fin r) × (Fin r × Fin r) × (Fin r × Fin r) ×
        (Fin r × Fin r) × (Fin r × Fin r),
      let u := idx.1.1; let v := idx.1.2
      let ρ := idx.2.1; let σ := idx.2.2.1
      let α := idx.2.2.2.1; let β := idx.2.2.2.2
      ((B α β)ᴴ * (Φ0ᴴ * ((M (v, σ) (u, ρ) *
        (star (A0 σ.1 α.1) * star (C0 σ.2 α.2) * A0 ρ.1 β.1 * C0 ρ.2 β.2)) •
        matUnit v u) * Φ0)).trace) =
      ∑ u : Fin r, ∑ v : Fin r, ∑ ρ : Fin r × Fin r, ∑ σ : Fin r × Fin r,
        ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r, ∑ b : Fin r, ∑ a : Fin r,
          star (B α β a b) *
          (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hterm_val u v ρ σ α β
  rw [hrhs]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  calc ∑ b : Fin r, ∑ β : Fin r × Fin r, ∑ a : Fin r, ∑ α : Fin r × Fin r,
        star (B α β a b) * (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
        (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ)
      = ∑ b : Fin r, ∑ β : Fin r × Fin r, ∑ α : Fin r × Fin r, ∑ a : Fin r,
          star (B α β a b) * (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ β : Fin r × Fin r, ∑ b : Fin r, ∑ α : Fin r × Fin r, ∑ a : Fin r,
          star (B α β a b) * (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := Finset.sum_comm
    _ = ∑ β : Fin r × Fin r, ∑ α : Fin r × Fin r, ∑ b : Fin r, ∑ a : Fin r,
          star (B α β a b) * (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r, ∑ b : Fin r, ∑ a : Fin r,
          star (B α β a b) * (star (Φ0 v a) * star (A0 σ.1 α.1) * star (C0 σ.2 α.2)) *
          (Φ0 u b * A0 ρ.1 β.1 * C0 ρ.2 β.2) * M (v, σ) (u, ρ) := Finset.sum_comm

lemma frobNorm_tracelessProj_block_le {r : ℕ} {α : Type*} [Fintype α]
    {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRankTwoProj R)
    (M : Matrix (Fin r × α) (Fin r × α) ℂ) (hM : frobSq M ≤ 1) (p q : α) :
    frobNorm (tracelessProj R (Matrix.of fun a b : Fin r => M (a, p) (b, q))) ≤ 1 := by
  have h1 : frobSq (tracelessProj R (Matrix.of fun a b : Fin r => M (a, p) (b, q))) ≤
      frobSq (Matrix.of fun a b : Fin r => M (a, p) (b, q)) :=
    frobSq_tracelessProj_le hR _
  have h2 : frobSq (Matrix.of fun a b : Fin r => M (a, p) (b, q)) ≤ frobSq M := by
    unfold frobSq
    simp only [Matrix.of_apply]
    have hprod : (∑ x : Fin r × α, ∑ y : Fin r × α, ‖M x y‖ ^ 2) =
        ∑ a : Fin r, ∑ p' : α, ∑ b : Fin r, ∑ q' : α, ‖M (a, p') (b, q')‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p' _ =>
        Fintype.sum_prod_type _
    rw [hprod]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1' : ∑ b : Fin r, ‖M (a, p) (b, q)‖ ^ 2 ≤
        ∑ b : Fin r, ∑ q' : α, ‖M (a, p) (b, q')‖ ^ 2 :=
      Finset.sum_le_sum fun b _ =>
        Finset.single_le_sum (f := fun q' : α => ‖M (a, p) (b, q')‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
    have h2' : ∑ b : Fin r, ∑ q' : α, ‖M (a, p) (b, q')‖ ^ 2 ≤
        ∑ p' : α, ∑ b : Fin r, ∑ q' : α, ‖M (a, p') (b, q')‖ ^ 2 :=
      Finset.single_le_sum (f := fun p' : α => ∑ b : Fin r, ∑ q' : α, ‖M (a, p') (b, q')‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ p)
    exact h1'.trans h2'
  have hsq : frobSq (tracelessProj R (Matrix.of fun a b : Fin r => M (a, p) (b, q))) ≤ 1 :=
    h1.trans (h2.trans hM)
  have := Real.sqrt_le_sqrt hsq
  simpa only [frobNorm, Real.sqrt_one] using this

/-- Pairing bound for `i = 01` (using `w = (x, y + s, y, y + t)`): the `r^10` expansion
bounds the average trace by `2 r^{10} ν`. -/
lemma pairing_bound_01 {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r K : ℕ}
    (hK : 0 < K)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, Q d → IsRankTwoProj (R d))
    {ν : ℝ} (_hν : 0 ≤ ν)
    (hX_all : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X →
      ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) ≤ ν)
    (P : G → Fin K)
    (M01 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)
    (hM01_meas : ∃ tbl : Fin K → Fin K → Fin K → Fin K →
        Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ,
      ∀ w, M01 w = tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2))
    (hM01_bd : ∀ w p q, ‖M01 w p q‖ ≤ 1)
    (γ01 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)
    (hγ01_inv : ∀ w h, γ01 (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) = γ01 w)
    (hγ01_bd : ∀ w, frobSq (γ01 w) ≤ 1) :
    let U01 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      fun w => Matrix.of fun p q =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2
    ‖avg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        ((U01 w * blockTraceless (R (w.1 - w.2.2.1)) (γ01 w) * (U01 w)ᴴ)ᴴ * M01 w).trace
      else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
  intro U01
  rcases hM01_meas with ⟨tblM, htblM⟩
  -- Reparameterize `w = (x, y + s, y, y + t)` via `e : (G × G) × (G × G) ≃ G × G × G × G`.
  let e : (G × G) × (G × G) ≃ G × G × G × G :=
    { toFun := fun p => (p.2.1, p.2.2 + p.1.1, p.2.2, p.2.2 + p.1.2)
      invFun := fun w => ((w.2.1 - w.2.2.1, w.2.2.2 - w.2.2.1), (w.1, w.2.2.1))
      left_inv := fun ⟨⟨s, t⟩, ⟨x, y⟩⟩ => by ext <;> simp
      right_inv := fun ⟨a0, a1, b0, b1⟩ => by ext <;> simp }
  rw [← avg_equiv e, avg_prod]
  refine (norm_avg_le _).trans ?_
  have hst : ∀ st : G × G,
      ‖avg (fun xy : G × G =>
        if Q (xy.1 - xy.2) then
          ((U01 (xy.1, xy.2 + st.1, xy.2, xy.2 + st.2) *
            blockTraceless (R (xy.1 - xy.2)) (γ01 (xy.1, xy.2 + st.1, xy.2, xy.2 + st.2)) *
            (U01 (xy.1, xy.2 + st.1, xy.2, xy.2 + st.2))ᴴ)ᴴ *
            M01 (xy.1, xy.2 + st.1, xy.2, xy.2 + st.2)).trace
        else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
    intro ⟨s, t⟩
    -- For fixed `(s, t)`, `γ01 (x, y + s, y, y + t) = γ01 (x - y, s, 0, t)`.
    have hγ_dep : ∀ x y : G,
        γ01 (x, y + s, y, y + t) = γ01 (x - y, s, 0, t) := by
      intro x y
      have h := hγ01_inv (x - y, s, 0, t) y
      have heq : (x - y + y, s + y, 0 + y, t + y) = (x, y + s, y, y + t) := by
        ext <;> simp [add_comm]
      rw [heq] at h; exact h
    -- Define `A(y) = matConj (Φ (y + s, y))`, `C(y) = Φ (y + s, y + t)`.
    let A : G → Matrix (Fin r) (Fin r) ℂ := fun y =>
      Matrix.of fun i j => star ((Φ (y + s, y) : Matrix (Fin r) (Fin r) ℂ) i j)
    let C : G → Matrix (Fin r) (Fin r) ℂ := fun y =>
      (Φ (y + s, y + t) : Matrix (Fin r) (Fin r) ℂ)
    have hA_bd : ∀ y i j, ‖A y i j‖ ≤ 1 := fun y i j => by
      simp only [A, Matrix.of_apply, norm_star]; exact norm_unitary_entry_le_one _ i j
    have hC_bd : ∀ y i j, ‖C y i j‖ ≤ 1 := fun y i j => norm_unitary_entry_le_one _ i j
    -- Expand the trace into a sum over `ι10` (5 pairs in `Fin r × Fin r`).
    let Bblk : Fin r × Fin r → Fin r × Fin r → G → Matrix (Fin r) (Fin r) ℂ :=
      fun α β d => tracelessProj (R d) (Matrix.of fun a b => γ01 (d, s, 0, t) (a, α) (b, β))
    have hB_bd : ∀ α β d, Q d → frobNorm (Bblk α β d) ≤ 1 := fun α β d hQd =>
      frobNorm_tracelessProj_block_le (hR d hQd) (γ01 (d, s, 0, t)) (hγ01_bd _) α β
    -- Pointwise trace expansion for each `(x, y)` with `d = x - y`:
    let ι10 := (Fin r × Fin r) × (Fin r × Fin r) × (Fin r × Fin r) ×
      (Fin r × Fin r) × (Fin r × Fin r)
    let term : ι10 → G × G → ℂ := fun idx xy =>
      let u := idx.1.1; let v := idx.1.2
      let ρ := idx.2.1; let σ := idx.2.2.1
      let α := idx.2.2.2.1; let β := idx.2.2.2.2
      let w_y : ℂ := star (A xy.2 σ.1 α.1) * star (C xy.2 σ.2 α.2) *
        A xy.2 ρ.1 β.1 * C xy.2 ρ.2 β.2
      let h_xy : ℂ := M01 (xy.1, xy.2 + s, xy.2, xy.2 + t) (v, σ) (u, ρ)
      let H_xy : Matrix (Fin r) (Fin r) ℂ := (h_xy * 1 * w_y) • matUnit v u
      if Q (xy.1 - xy.2) then
        ((Bblk α β (xy.1 - xy.2))ᴴ *
          ((Φ xy : Matrix (Fin r) (Fin r) ℂ)ᴴ * H_xy * (Φ xy : Matrix (Fin r) (Fin r) ℂ))).trace
      else 0
    have htrace_eq : ∀ xy : G × G,
        (if Q (xy.1 - xy.2) then
          ((U01 (xy.1, xy.2 + s, xy.2, xy.2 + t) *
            blockTraceless (R (xy.1 - xy.2)) (γ01 (xy.1, xy.2 + s, xy.2, xy.2 + t)) *
            (U01 (xy.1, xy.2 + s, xy.2, xy.2 + t))ᴴ)ᴴ *
            M01 (xy.1, xy.2 + s, xy.2, xy.2 + t)).trace
        else 0) = ∑ idx : ι10, term idx xy := by
      intro ⟨x, y⟩
      by_cases hQ : Q (x - y)
      · rw [ite_eq_left hQ]
        simp only [term, ite_eq_left hQ, mul_one]
        have h := trace_tensor3_expand (Φ (x, y) : Matrix (Fin r) (Fin r) ℂ) (A y) (C y)
          (fun α β => Bblk α β (x - y)) (M01 (x, y + s, y, y + t))
        have hBM : (Matrix.of fun p q : Fin r × Fin r × Fin r => Bblk p.2 q.2 (x - y) p.1 q.1) =
            blockTraceless (R (x - y)) (γ01 (x, y + s, y, y + t)) := by
          ext p q; simp only [Bblk, blockTraceless, Matrix.of_apply, hγ_dep x y]
        have hUeq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
            (Φ (x, y) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 * A y p.2.1 q.2.1 * C y p.2.2 q.2.2) =
            U01 (x, y + s, y, y + t) := by
          ext p q; simp only [U01, A, C, Matrix.of_apply]
        rw [hBM, hUeq] at h
        exact h
      · rw [ite_eq_right hQ]
        symm; refine Finset.sum_eq_zero fun idx _ => by simp only [term, ite_eq_right hQ]
    simp_rw [htrace_eq]
    have havg_sum : avg (fun xy : G × G => ∑ idx : ι10, term idx xy) =
        ∑ idx : ι10, avg (fun xy : G × G => term idx xy) := by
      unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
    rw [havg_sum]
    -- Bound each of the `r^10` terms by `2 * ν`.
    have hidx_bd : ∀ idx : ι10, ‖avg (fun xy : G × G => term idx xy)‖ ≤ 2 * ν := by
      intro ⟨⟨u, v⟩, ⟨ρ, ⟨σ, ⟨α, β⟩⟩⟩⟩
      let h_fn : G × G → ℂ := fun xy => M01 (xy.1, xy.2 + s, xy.2, xy.2 + t) (v, σ) (u, ρ)
      let w_fn : G → ℂ := fun y =>
        star (A y σ.1 α.1) * star (C y σ.2 α.2) * A y ρ.1 β.1 * C y ρ.2 β.2
      let H_fn : G × G → Matrix (Fin r) (Fin r) ℂ :=
        fun xy => (h_fn xy * 1 * w_fn xy.2) • matUnit v u
      have hh_step : IsStep (K ^ 3) h_fn := by
        let e3 : Fin K × Fin K × Fin K ≃ Fin (K ^ 3) :=
          Fintype.equivOfCardEq (by simp [Fintype.card_prod, Fintype.card_fin]; ring)
        have hK3 : K ≤ K ^ 3 := by
          have : 1 ≤ K ^ 2 := one_le_pow₀ hK
          nlinarith
        refine ⟨fun x => Fin.castLE hK3 (P x),
          fun y => e3 (P (y + s), P y, P (y + t)),
          fun i j => tblM (if hi : i.val < K then ⟨i.val, hi⟩ else ⟨0, hK⟩)
            (e3.symm j).1 (e3.symm j).2.1 (e3.symm j).2.2 (v, σ) (u, ρ), ?_⟩
        intro x y
        simp only [h_fn, htblM, Fin.val_castLE, (P x).isLt, ↓reduceDIte, e3.symm_apply_apply]
      have hh_bd : ∀ xy, ‖h_fn xy‖ ≤ 1 := fun xy => hM01_bd _ _ _
      have hw_bd : ∀ y, ‖w_fn y‖ ≤ 1 := by
        intro y
        dsimp only [w_fn]
        simp only [norm_mul, norm_star]
        have h1 := hA_bd y σ.1 α.1
        have h2 := hC_bd y σ.2 α.2
        have h3 := hA_bd y ρ.1 β.1
        have h4 := hC_bd y ρ.2 β.2
        have n1 : 0 ≤ ‖A y σ.1 α.1‖ := norm_nonneg _
        have n2 : 0 ≤ ‖C y σ.2 α.2‖ := norm_nonneg _
        have n3 : 0 ≤ ‖A y ρ.1 β.1‖ := norm_nonneg _
        have n4 : 0 ≤ ‖C y ρ.2 β.2‖ := norm_nonneg _
        have p12 : ‖A y σ.1 α.1‖ * ‖C y σ.2 α.2‖ ≤ 1 := by nlinarith only [h1, h2, n1, n2]
        have p34 : ‖A y ρ.1 β.1‖ * ‖C y ρ.2 β.2‖ ≤ 1 := by nlinarith only [h3, h4, n3, n4]
        nlinarith only [p12, p34, mul_nonneg n1 n2, mul_nonneg n3 n4]
      -- Reparameterize `(x, y) = (d + y', y')` to average over `d` first!
      let e_dy : G × G ≃ G × G :=
        { toFun := fun dy => (dy.1 + dy.2, dy.2)
          invFun := fun xy => (xy.1 - xy.2, xy.2)
          left_inv := fun ⟨d, y⟩ => by ext <;> simp
          right_inv := fun ⟨x, y⟩ => by ext <;> simp }
      rw [← avg_equiv e_dy, avg_prod]
      have hinner_eq : ∀ d : G,
          avg (fun y : G => term ((u, v), (ρ, (σ, (α, β)))) (d + y, y)) =
          if Q d then ((Bblk α β d)ᴴ * tracelessProj (R d) (VField Φ H_fn d)).trace else 0 := by
        intro d
        by_cases hQd : Q d
        · simp only [term, add_sub_cancel_right, ite_eq_left hQd]
          rw [← tracelessProj_self_adjoint (hR d hQd), tracelessProj_idem (hR d hQd)]
          simp only [VField, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, avg,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Bblk, H_fn, h_fn, w_fn]
          ring
        · rw [ite_eq_right hQd]; unfold avg; simp [term, hQd]
      simp only [e_dy, Equiv.coe_fn_mk]
      simp_rw [hinner_eq]
      refine (norm_avg_le _).trans ?_
      have hpt_d : ∀ d : G,
          ‖if Q d then ((Bblk α β d)ᴴ * tracelessProj (R d) (VField Φ H_fn d)).trace else 0‖ ≤
          if Q d then frobNorm (tracelessProj (R d) (VField Φ H_fn d)) else 0 := by
        intro d
        split_ifs with hQd
        · have h1 := norm_trace_mul_le_frobNorm (Bblk α β d) (tracelessProj (R d) (VField Φ H_fn d))
          have h2 := hB_bd α β d hQd
          nlinarith [frobNorm_nonneg (tracelessProj (R d) (VField Φ H_fn d))]
        · simp
      refine (ravg_mono hpt_d).trans ?_
      exact complex_test_field_bound Φ R hX_all h_fn hh_step hh_bd
        (fun _ => (1 : ℂ)) w_fn (fun _ => by simp) hw_bd v u
    calc ‖∑ idx : ι10, avg (fun xy : G × G => term idx xy)‖
        ≤ ∑ idx : ι10, ‖avg (fun xy : G × G => term idx xy)‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : ι10, (2 * ν) := Finset.sum_le_sum fun idx _ => hidx_bd idx
      _ = 2 * (r : ℝ) ^ 10 * ν := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ι10, Fintype.card_prod,
            Fintype.card_fin, Nat.cast_mul]
          ring
  exact (ravg_mono hst).trans (le_of_eq (ravg_const _))

/-- Symmetric pairing bound for `i = 10` (using `w = (x, x + s, y, x + t)`). -/
lemma pairing_bound_10 {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r K : ℕ}
    (hK : 0 < K)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, Q d → IsRankTwoProj (R d))
    {ν : ℝ} (_hν : 0 ≤ ν)
    (hX_all : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X →
      ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) ≤ ν)
    (P : G → Fin K)
    (M10 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)
    (hM10_meas : ∃ tbl : Fin K → Fin K → Fin K → Fin K →
        Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ,
      ∀ w, M10 w = tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2))
    (hM10_bd : ∀ w p q, ‖M10 w p q‖ ≤ 1)
    (γ10 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)
    (hγ10_inv : ∀ w h, γ10 (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) = γ10 w)
    (hγ10_bd : ∀ w, frobSq (γ10 w) ≤ 1) :
    let U10 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      fun w => Matrix.of fun p q =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2
    ‖avg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        ((U10 w * blockTraceless (R (w.1 - w.2.2.1)) (γ10 w) * (U10 w)ᴴ)ᴴ * M10 w).trace
      else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
  intro U10
  rcases hM10_meas with ⟨tblM, htblM⟩
  let e : (G × G) × (G × G) ≃ G × G × G × G :=
    { toFun := fun p => (p.2.1, p.2.1 + p.1.1, p.2.2, p.2.1 + p.1.2)
      invFun := fun w => ((w.2.1 - w.1, w.2.2.2 - w.1), (w.1, w.2.2.1))
      left_inv := fun ⟨⟨s, t⟩, ⟨x, y⟩⟩ => by ext <;> simp
      right_inv := fun ⟨a0, a1, b0, b1⟩ => by ext <;> simp }
  rw [← avg_equiv e, avg_prod]
  refine (norm_avg_le _).trans ?_
  have hst : ∀ st : G × G,
      ‖avg (fun xy : G × G =>
        if Q (xy.1 - xy.2) then
          ((U10 (xy.1, xy.1 + st.1, xy.2, xy.1 + st.2) *
            blockTraceless (R (xy.1 - xy.2)) (γ10 (xy.1, xy.1 + st.1, xy.2, xy.1 + st.2)) *
            (U10 (xy.1, xy.1 + st.1, xy.2, xy.1 + st.2))ᴴ)ᴴ *
            M10 (xy.1, xy.1 + st.1, xy.2, xy.1 + st.2)).trace
        else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
    intro ⟨s, t⟩
    have hγ_dep : ∀ x y : G,
        γ10 (x, x + s, y, x + t) = γ10 (x - y, x - y + s, 0, x - y + t) := by
      intro x y
      have h := hγ10_inv (x - y, x - y + s, 0, x - y + t) y
      have heq : (x - y + y, x - y + s + y, 0 + y, x - y + t + y) = (x, x + s, y, x + t) := by
        have h1 : x - y + s + y = x + s := by rw [add_right_comm, sub_add_cancel]
        have h2 : x - y + t + y = x + t := by rw [add_right_comm, sub_add_cancel]
        rw [sub_add_cancel, zero_add, h1, h2]
      rw [heq] at h; exact h
    let A : G → Matrix (Fin r) (Fin r) ℂ := fun x =>
      Matrix.of fun i j => star ((Φ (x, x + t) : Matrix (Fin r) (Fin r) ℂ) i j)
    let C : G → Matrix (Fin r) (Fin r) ℂ := fun x =>
      (Φ (x + s, x + t) : Matrix (Fin r) (Fin r) ℂ)
    have hA_bd : ∀ x i j, ‖A x i j‖ ≤ 1 := fun x i j => by
      simp only [A, Matrix.of_apply, norm_star]; exact norm_unitary_entry_le_one _ i j
    have hC_bd : ∀ x i j, ‖C x i j‖ ≤ 1 := fun x i j => norm_unitary_entry_le_one _ i j
    let Bblk : Fin r × Fin r → Fin r × Fin r → G → Matrix (Fin r) (Fin r) ℂ :=
      fun α β d => tracelessProj (R d) (Matrix.of fun a b => γ10 (d, d + s, 0, d + t) (a, α) (b, β))
    have hB_bd : ∀ α β d, Q d → frobNorm (Bblk α β d) ≤ 1 := fun α β d hQd =>
      frobNorm_tracelessProj_block_le (hR d hQd) (γ10 (d, d + s, 0, d + t)) (hγ10_bd _) α β
    let ι10 := (Fin r × Fin r) × (Fin r × Fin r) × (Fin r × Fin r) ×
      (Fin r × Fin r) × (Fin r × Fin r)
    let term : ι10 → G × G → ℂ := fun idx xy =>
      let u := idx.1.1; let v := idx.1.2
      let ρ := idx.2.1; let σ := idx.2.2.1
      let α := idx.2.2.2.1; let β := idx.2.2.2.2
      let v_x : ℂ := star (A xy.1 σ.1 α.1) * star (C xy.1 σ.2 α.2) *
        A xy.1 ρ.1 β.1 * C xy.1 ρ.2 β.2
      let h_xy : ℂ := M10 (xy.1, xy.1 + s, xy.2, xy.1 + t) (v, σ) (u, ρ)
      let H_xy : Matrix (Fin r) (Fin r) ℂ := (h_xy * v_x * 1) • matUnit v u
      if Q (xy.1 - xy.2) then
        ((Bblk α β (xy.1 - xy.2))ᴴ *
          ((Φ xy : Matrix (Fin r) (Fin r) ℂ)ᴴ * H_xy * (Φ xy : Matrix (Fin r) (Fin r) ℂ))).trace
      else 0
    have htrace_eq : ∀ xy : G × G,
        (if Q (xy.1 - xy.2) then
          ((U10 (xy.1, xy.1 + s, xy.2, xy.1 + t) *
            blockTraceless (R (xy.1 - xy.2)) (γ10 (xy.1, xy.1 + s, xy.2, xy.1 + t)) *
            (U10 (xy.1, xy.1 + s, xy.2, xy.1 + t))ᴴ)ᴴ *
            M10 (xy.1, xy.1 + s, xy.2, xy.1 + t)).trace
        else 0) = ∑ idx : ι10, term idx xy := by
      intro ⟨x, y⟩
      by_cases hQ : Q (x - y)
      · rw [ite_eq_left hQ]
        simp only [term, ite_eq_left hQ, mul_one]
        have h := trace_tensor3_expand (Φ (x, y) : Matrix (Fin r) (Fin r) ℂ) (A x) (C x)
          (fun α β => Bblk α β (x - y)) (M10 (x, x + s, y, x + t))
        have hBM : (Matrix.of fun p q : Fin r × Fin r × Fin r => Bblk p.2 q.2 (x - y) p.1 q.1) =
            blockTraceless (R (x - y)) (γ10 (x, x + s, y, x + t)) := by
          ext p q; simp only [Bblk, blockTraceless, Matrix.of_apply, hγ_dep x y]
        have hUeq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
            (Φ (x, y) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 * A x p.2.1 q.2.1 * C x p.2.2 q.2.2) =
            U10 (x, x + s, y, x + t) := by
          ext p q; simp only [U10, A, C, Matrix.of_apply]
        rw [hBM, hUeq] at h
        exact h
      · rw [ite_eq_right hQ]
        symm; refine Finset.sum_eq_zero fun idx _ => by simp only [term, ite_eq_right hQ]
    simp_rw [htrace_eq]
    have havg_sum : avg (fun xy : G × G => ∑ idx : ι10, term idx xy) =
        ∑ idx : ι10, avg (fun xy : G × G => term idx xy) := by
      unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
    rw [havg_sum]
    have hidx_bd : ∀ idx : ι10, ‖avg (fun xy : G × G => term idx xy)‖ ≤ 2 * ν := by
      intro ⟨⟨u, v⟩, ⟨ρ, ⟨σ, ⟨α, β⟩⟩⟩⟩
      let h_fn : G × G → ℂ := fun xy => M10 (xy.1, xy.1 + s, xy.2, xy.1 + t) (v, σ) (u, ρ)
      let v_fn : G → ℂ := fun x =>
        star (A x σ.1 α.1) * star (C x σ.2 α.2) * A x ρ.1 β.1 * C x ρ.2 β.2
      let H_fn : G × G → Matrix (Fin r) (Fin r) ℂ :=
        fun xy => (h_fn xy * v_fn xy.1 * 1) • matUnit v u
      have hh_step : IsStep (K ^ 3) h_fn := by
        let e3 : Fin K × Fin K × Fin K ≃ Fin (K ^ 3) :=
          Fintype.equivOfCardEq (by simp [Fintype.card_prod, Fintype.card_fin]; ring)
        have hK3 : K ≤ K ^ 3 := by
          have : 1 ≤ K ^ 2 := one_le_pow₀ hK
          nlinarith
        refine ⟨fun x => e3 (P x, P (x + s), P (x + t)),
          fun y => Fin.castLE hK3 (P y),
          fun i j => tblM (e3.symm i).1 (e3.symm i).2.1
            (if hj : j.val < K then ⟨j.val, hj⟩ else ⟨0, hK⟩) (e3.symm i).2.2 (v, σ) (u, ρ), ?_⟩
        intro x y
        simp only [h_fn, htblM, Fin.val_castLE, (P y).isLt, ↓reduceDIte, e3.symm_apply_apply]
      have hh_bd : ∀ xy, ‖h_fn xy‖ ≤ 1 := fun xy => hM10_bd _ _ _
      have hv_bd : ∀ x, ‖v_fn x‖ ≤ 1 := by
        intro x
        dsimp only [v_fn]
        simp only [norm_mul, norm_star]
        have h1 := hA_bd x σ.1 α.1
        have h2 := hC_bd x σ.2 α.2
        have h3 := hA_bd x ρ.1 β.1
        have h4 := hC_bd x ρ.2 β.2
        have n1 : 0 ≤ ‖A x σ.1 α.1‖ := norm_nonneg _
        have n2 : 0 ≤ ‖C x σ.2 α.2‖ := norm_nonneg _
        have n3 : 0 ≤ ‖A x ρ.1 β.1‖ := norm_nonneg _
        have n4 : 0 ≤ ‖C x ρ.2 β.2‖ := norm_nonneg _
        have p12 : ‖A x σ.1 α.1‖ * ‖C x σ.2 α.2‖ ≤ 1 := by nlinarith only [h1, h2, n1, n2]
        have p34 : ‖A x ρ.1 β.1‖ * ‖C x ρ.2 β.2‖ ≤ 1 := by nlinarith only [h3, h4, n3, n4]
        nlinarith only [p12, p34, mul_nonneg n1 n2, mul_nonneg n3 n4]
      let e_dy : G × G ≃ G × G :=
        { toFun := fun dy => (dy.1 + dy.2, dy.2)
          invFun := fun xy => (xy.1 - xy.2, xy.2)
          left_inv := fun ⟨d, y⟩ => by ext <;> simp
          right_inv := fun ⟨x, y⟩ => by ext <;> simp }
      rw [← avg_equiv e_dy, avg_prod]
      have hinner_eq : ∀ d : G,
          avg (fun y : G => term ((u, v), (ρ, (σ, (α, β)))) (d + y, y)) =
          if Q d then ((Bblk α β d)ᴴ * tracelessProj (R d) (VField Φ H_fn d)).trace else 0 := by
        intro d
        by_cases hQd : Q d
        · simp only [term, add_sub_cancel_right, ite_eq_left hQd]
          rw [← tracelessProj_self_adjoint (hR d hQd), tracelessProj_idem (hR d hQd)]
          simp only [VField, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, avg,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Bblk, H_fn, h_fn, v_fn]
          ring
        · rw [ite_eq_right hQd]; unfold avg; simp [term, hQd]
      simp only [e_dy, Equiv.coe_fn_mk]
      simp_rw [hinner_eq]
      refine (norm_avg_le _).trans ?_
      have hpt_d : ∀ d : G,
          ‖if Q d then ((Bblk α β d)ᴴ * tracelessProj (R d) (VField Φ H_fn d)).trace else 0‖ ≤
          if Q d then frobNorm (tracelessProj (R d) (VField Φ H_fn d)) else 0 := by
        intro d
        split_ifs with hQd
        · have h1 := norm_trace_mul_le_frobNorm (Bblk α β d) (tracelessProj (R d) (VField Φ H_fn d))
          have h2 := hB_bd α β d hQd
          nlinarith [frobNorm_nonneg (tracelessProj (R d) (VField Φ H_fn d))]
        · simp
      refine (ravg_mono hpt_d).trans ?_
      exact complex_test_field_bound Φ R hX_all h_fn hh_step hh_bd
        v_fn (fun _ => (1 : ℂ)) hv_bd (fun _ => by simp) v u
    calc ‖∑ idx : ι10, avg (fun xy : G × G => term idx xy)‖
        ≤ ∑ idx : ι10, ‖avg (fun xy : G × G => term idx xy)‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : ι10, (2 * ν) := Finset.sum_le_sum fun idx _ => hidx_bd idx
      _ = 2 * (r : ℝ) ^ 10 * ν := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ι10, Fintype.card_prod,
            Fintype.card_fin, Nat.cast_mul]
          ring
  exact (ravg_mono hst).trans (le_of_eq (ravg_const _))

lemma frobNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  unfold frobNorm frobSq
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [Matrix.conjTranspose_apply, norm_star]

lemma frobSq_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  have h := frobNorm_mul_le A B
  rw [← frobNorm_sq (A * B), ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow]
  nlinarith [frobNorm_nonneg (A * B), frobNorm_nonneg A, frobNorm_nonneg B]

lemma frobNorm_mul_conjTranspose_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (Z Z' : Matrix m n ℂ) (hZ : frobSq Z ≤ 1) (hZ' : frobSq Z' ≤ 1) :
    frobNorm (Z * Zᴴ - Z' * Z'ᴴ) ≤ 2 * frobNorm (Z - Z') := by
  have heq : Z * Zᴴ - Z' * Z'ᴴ = (Z - Z') * Zᴴ + Z' * (Z - Z')ᴴ := by
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]; abel
  rw [heq]
  have hnZ : frobNorm Z ≤ 1 := by
    simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hZ
  have hnZ' : frobNorm Z' ≤ 1 := by
    simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hZ'
  have h1 : frobNorm ((Z - Z') * Zᴴ) ≤ frobNorm (Z - Z') := by
    calc frobNorm ((Z - Z') * Zᴴ) ≤ frobNorm (Z - Z') * frobNorm Zᴴ := frobNorm_mul_le _ _
      _ = frobNorm (Z - Z') * frobNorm Z := by rw [frobNorm_conjTranspose]
      _ ≤ frobNorm (Z - Z') * 1 := mul_le_mul_of_nonneg_left hnZ (frobNorm_nonneg _)
      _ = frobNorm (Z - Z') := mul_one _
  have h2 : frobNorm (Z' * (Z - Z')ᴴ) ≤ frobNorm (Z - Z') := by
    calc frobNorm (Z' * (Z - Z')ᴴ) ≤ frobNorm Z' * frobNorm (Z - Z')ᴴ := frobNorm_mul_le _ _
      _ = frobNorm Z' * frobNorm (Z - Z') := by rw [frobNorm_conjTranspose]
      _ ≤ 1 * frobNorm (Z - Z') := mul_le_mul_of_nonneg_right hnZ' (frobNorm_nonneg _)
      _ = frobNorm (Z - Z') := one_mul _
  linarith [frobNorm_add_le ((Z - Z') * Zᴴ) (Z' * (Z - Z')ᴴ)]

lemma frobSq_blockTraceless_le {r : ℕ} {α : Type*} [Fintype α]
    {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRankTwoProj R)
    (M : Matrix (Fin r × α) (Fin r × α) ℂ) :
    frobSq (blockTraceless R M) ≤ frobSq M := by
  have hsplit : ∀ A : Matrix (Fin r × α) (Fin r × α) ℂ,
      frobSq A = ∑ p : α, ∑ q : α, frobSq (Matrix.of fun a b : Fin r => A (a, p) (b, q)) := by
    intro A; unfold frobSq
    simp only [Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have h1 : (∑ a : Fin r, ∑ p : α, ∑ y : Fin r × α, ‖A (a, p) y‖ ^ 2) =
        ∑ a : Fin r, ∑ p : α, ∑ b : Fin r, ∑ q : α, ‖A (a, p) (b, q)‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Fintype.sum_prod_type _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc ∑ a : Fin r, ∑ b : Fin r, ∑ q : α, ‖A (a, p) (b, q)‖ ^ 2
        = ∑ a : Fin r, ∑ q : α, ∑ b : Fin r, ‖A (a, p) (b, q)‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ q : α, ∑ a : Fin r, ∑ b : Fin r, ‖A (a, p) (b, q)‖ ^ 2 := Finset.sum_comm
  rw [hsplit (blockTraceless R M), hsplit M]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
  have hblk : (Matrix.of fun a b : Fin r => blockTraceless R M (a, p) (b, q)) =
      tracelessProj R (Matrix.of fun a b : Fin r => M (a, p) (b, q)) := by
    ext a b; simp only [blockTraceless, Matrix.of_apply]
  rw [hblk]
  exact frobSq_tracelessProj_le hR _

lemma blockTraceless_unitary_trace_re {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRankTwoProj R)
    (U : Matrix (Fin r × α) (Fin r × α) ℂ) (hU : Uᴴ * U = 1)
    (M : Matrix (Fin r × α) (Fin r × α) ℂ) :
    ((U * blockTraceless R M * Uᴴ)ᴴ * (U * M * Uᴴ)).trace.re =
      frobSq (blockTraceless R M) := by
  have htr : ((U * blockTraceless R M * Uᴴ)ᴴ * (U * M * Uᴴ)).trace =
      ((blockTraceless R M)ᴴ * M).trace := by
    let B := blockTraceless R M
    change ((U * B * Uᴴ)ᴴ * (U * M * Uᴴ)).trace = (Bᴴ * M).trace
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : U * (Bᴴ * Uᴴ) * (U * M * Uᴴ) = U * (Bᴴ * (Uᴴ * U) * M) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [htr, frobSq_eq_trace_re]
  congr 1
  have hsplit : ∀ A B : Matrix (Fin r × α) (Fin r × α) ℂ,
      (Aᴴ * B).trace = ∑ p : α, ∑ q : α,
        ((Matrix.of fun a b : Fin r => A (a, p) (b, q))ᴴ *
         (Matrix.of fun a b : Fin r => B (a, p) (b, q))).trace := by
    intro A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have h1 : (∑ b : Fin r, ∑ q : α, ∑ x : Fin r × α, star (A x (b, q)) * B x (b, q)) =
        ∑ b : Fin r, ∑ q : α, ∑ a : Fin r, ∑ p : α, star (A (a, p) (b, q)) * B (a, p) (b, q) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => Fintype.sum_prod_type _
    rw [h1, Finset.sum_comm]
    calc ∑ q : α, ∑ b : Fin r, ∑ a : Fin r, ∑ p : α, star (A (a, p) (b, q)) * B (a, p) (b, q)
        = ∑ q : α, ∑ b : Fin r, ∑ p : α, ∑ a : Fin r, star (A (a, p) (b, q)) * B (a, p) (b, q) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ q : α, ∑ p : α, ∑ b : Fin r, ∑ a : Fin r, star (A (a, p) (b, q)) * B (a, p) (b, q) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : α, ∑ q : α, ∑ b : Fin r, ∑ a : Fin r, star (A (a, p) (b, q)) * B (a, p) (b, q) :=
          Finset.sum_comm
  rw [hsplit (blockTraceless R M) M, hsplit (blockTraceless R M) (blockTraceless R M)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hblk : (Matrix.of fun a b : Fin r => blockTraceless R M (a, p) (b, q)) =
      tracelessProj R (Matrix.of fun a b : Fin r => M (a, p) (b, q)) := by
    ext a b; simp only [blockTraceless, Matrix.of_apply]
  rw [hblk]
  conv_rhs => rw [← tracelessProj_self_adjoint hR, tracelessProj_idem hR]

lemma R_diag_re_eq_col_norm_sq {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (j : Fin r) :
    (R j j).re = ∑ k : Fin r, ‖R k j‖ ^ 2 := by
  have hrr := congr_fun (congr_fun hR.2.1 j) j
  rw [← hrr]
  simp only [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hjk : R j k = star (R k j) := by
    have := congr_fun (congr_fun hR.1.eq j) k
    simpa only [Matrix.conjTranspose_apply] using this.symm
  rw [hjk, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma R_diag_re_le_one {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRankTwoProj R) (j : Fin r) : (R j j).re ≤ 1 := by
  let Q : Matrix (Fin r) (Fin r) ℂ := 1 - R
  have hI : (Qᴴ * Q) j j = 1 - R j j := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hR.1.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hR.2.1]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    ring
  have hnn : 0 ≤ ((Qᴴ * Q) j j).re := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  rw [hI, Complex.sub_re, Complex.one_re] at hnn
  linarith

lemma tensor3_conjTranspose_mul_self {r : ℕ}
    (A B C : Matrix (Fin r) (Fin r) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) :
    let U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      Matrix.of fun p q => A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2
    Uᴴ * U = 1 := by
  intro U
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply,
    star_mul']
  rw [Fintype.sum_prod_type]
  have h1 : (∑ k1 : Fin r, ∑ k23 : Fin r × Fin r,
      star (A k1 i1) * star (B k23.1 i2) * star (C k23.2 i3) *
      (A k1 j1 * B k23.1 j2 * C k23.2 j3)) =
      (∑ k1 : Fin r, star (A k1 i1) * A k1 j1) *
      (∑ k2 : Fin r, star (B k2 i2) * B k2 j2) *
      (∑ k3 : Fin r, star (C k3 i3) * C k3 j3) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Fintype.sum_prod_type]
    have h2 : ((star (A k1 i1) * A k1 j1) * ∑ k2 : Fin r, star (B k2 i2) * B k2 j2) *
        (∑ k3 : Fin r, star (C k3 i3) * C k3 j3) =
        ∑ k2 : Fin r, ∑ k3 : Fin r,
          (star (A k1 i1) * A k1 j1) * (star (B k2 i2) * B k2 j2) * (star (C k3 i3) * C k3 j3) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ => by ring
  rw [h1]
  have hA' : ∑ k1 : Fin r, star (A k1 i1) * A k1 j1 = if i1 = j1 then 1 else 0 := by
    have := congr_fun (congr_fun hA i1) j1
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hB' : ∑ k2 : Fin r, star (B k2 i2) * B k2 j2 = if i2 = j2 then 1 else 0 := by
    have := congr_fun (congr_fun hB i2) j2
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hC' : ∑ k3 : Fin r, star (C k3 i3) * C k3 j3 = if i3 = j3 then 1 else 0 := by
    have := congr_fun (congr_fun hC i3) j3
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  rw [hA', hB', hC']
  by_cases h12 : i1 = j1 <;> by_cases h22 : i2 = j2 <;> by_cases h32 : i3 = j3 <;>
    simp [h12, h22, h32]

lemma matConj_unitary {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) :
    let Uc : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun i j => star ((U : Matrix (Fin r) (Fin r) ℂ) i j)
    Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1 := by
  intro Uc
  constructor
  · ext i j
    have h := congr_fun (congr_fun (Unitary.coe_star_mul_self U) i) j
    have h' := congr_arg star h
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, star_sum, star_mul', star_star, Uc, Matrix.of_apply] at h' ⊢
    rw [h']
    split_ifs <;> simp
  · ext i j
    have h := congr_fun (congr_fun (Unitary.coe_mul_star_self U) i) j
    have h' := congr_arg star h
    simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, star_sum, star_mul', star_star, Uc,
      Matrix.of_apply] at h' ⊢
    rw [h']
    split_ifs <;> simp

lemma Z01_mul_conjTranspose_tensor {r : ℕ}
    (U00 U01 U10 U11 : Matrix (Fin r) (Fin r) ℂ)
    (hU01 : U01ᴴ * U01 = 1)
    (ψ : Fin r × Fin r × Fin r × Fin r → ℂ) :
    let F : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
      ∑ q : Fin r × Fin r × Fin r × Fin r,
        U00 p.1 q.1 * U01 p.2.1 q.2.1 * U10 p.2.2.1 q.2.2.1 * U11 p.2.2.2 q.2.2.2 * ψ q
    let Z01 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
      fun v => Matrix.of fun p j => v (p.1, j, p.2.1, p.2.2)
    let U3 : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      Matrix.of fun p q => U00 p.1 q.1 * U10 p.2.1 q.2.1 * U11 p.2.2 q.2.2
    Z01 F * (Z01 F)ᴴ = U3 * (Z01 ψ * (Z01 ψ)ᴴ) * U3ᴴ := by
  intro F Z01 U3
  have hZF : Z01 F = U3 * Z01 ψ * U01ᵀ := by
    ext ⟨p0, p2, p3⟩ p1
    simp only [Z01, F, U3, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    have h1 : (∑ q0 : Fin r, ∑ q123 : Fin r × Fin r × Fin r,
        U00 p0 q0 * U01 p1 q123.1 * U10 p2 q123.2.1 * U11 p3 q123.2.2 * ψ (q0, q123)) =
        ∑ q1 : Fin r,
          (∑ q0 : Fin r, ∑ q23 : Fin r × Fin r,
            (U00 p0 q0 * U10 p2 q23.1 * U11 p3 q23.2) * ψ (q0, q1, q23.1, q23.2)) * U01 p1 q1 := by
      have h2 : (∑ q0 : Fin r, ∑ q123 : Fin r × Fin r × Fin r,
          U00 p0 q0 * U01 p1 q123.1 * U10 p2 q123.2.1 * U11 p3 q123.2.2 * ψ (q0, q123)) =
          ∑ q0 : Fin r, ∑ q1 : Fin r, ∑ q23 : Fin r × Fin r,
            U00 p0 q0 * U01 p1 q1 * U10 p2 q23.1 * U11 p3 q23.2 * ψ (q0, q1, q23.1, q23.2) :=
        Finset.sum_congr rfl fun q0 _ => Fintype.sum_prod_type _
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q0 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q23 _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun q1 _ => by rw [Fintype.sum_prod_type]
  have hU01T : U01ᵀ * (U01ᵀ)ᴴ = 1 := by
    ext i j
    have h := congr_fun (congr_fun hU01 j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] at h ⊢
    have hsum : ∑ k : Fin r, U01 k i * star (U01 k j) = ∑ k : Fin r, star (U01 k j) * U01 k i :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum, h]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hZF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc U3 * Z01 ψ * U01ᵀ * ((U01ᵀ)ᴴ * ((Z01 ψ)ᴴ * U3ᴴ))
      = U3 * (Z01 ψ * (U01ᵀ * (U01ᵀ)ᴴ) * (Z01 ψ)ᴴ) * U3ᴴ := by simp only [Matrix.mul_assoc]
    _ = U3 * (Z01 ψ * (Z01 ψ)ᴴ) * U3ᴴ := by rw [hU01T, Matrix.mul_one]

lemma Z10_mul_conjTranspose_tensor {r : ℕ}
    (U00 U01 U10 U11 : Matrix (Fin r) (Fin r) ℂ)
    (hU10 : U10ᴴ * U10 = 1)
    (ψ : Fin r × Fin r × Fin r × Fin r → ℂ) :
    let F : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
      ∑ q : Fin r × Fin r × Fin r × Fin r,
        U00 p.1 q.1 * U01 p.2.1 q.2.1 * U10 p.2.2.1 q.2.2.1 * U11 p.2.2.2 q.2.2.2 * ψ q
    let Z10 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
      fun v => Matrix.of fun p j => v (p.1, p.2.1, j, p.2.2)
    let U3 : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
      Matrix.of fun p q => U00 p.1 q.1 * U01 p.2.1 q.2.1 * U11 p.2.2 q.2.2
    Z10 F * (Z10 F)ᴴ = U3 * (Z10 ψ * (Z10 ψ)ᴴ) * U3ᴴ := by
  intro F Z10 U3
  have hZF : Z10 F = U3 * Z10 ψ * U10ᵀ := by
    ext ⟨p0, p1, p3⟩ p2
    simp only [Z10, F, U3, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    have h1 : (∑ q0 : Fin r, ∑ q123 : Fin r × Fin r × Fin r,
        U00 p0 q0 * U01 p1 q123.1 * U10 p2 q123.2.1 * U11 p3 q123.2.2 * ψ (q0, q123)) =
        ∑ q2 : Fin r,
          (∑ q0 : Fin r, ∑ q1 : Fin r, ∑ q3 : Fin r,
            (U00 p0 q0 * U01 p1 q1 * U11 p3 q3) * ψ (q0, q1, q2, q3)) * U10 p2 q2 := by
      have h2 : (∑ q0 : Fin r, ∑ q123 : Fin r × Fin r × Fin r,
          U00 p0 q0 * U01 p1 q123.1 * U10 p2 q123.2.1 * U11 p3 q123.2.2 * ψ (q0, q123)) =
          ∑ q0 : Fin r, ∑ q1 : Fin r, ∑ q2 : Fin r, ∑ q3 : Fin r,
            U00 p0 q0 * U01 p1 q1 * U10 p2 q2 * U11 p3 q3 * ψ (q0, q1, q2, q3) := by
        refine Finset.sum_congr rfl fun q0 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q1 _ => Fintype.sum_prod_type _
      rw [h2]
      calc ∑ q0 : Fin r, ∑ q1 : Fin r, ∑ q2 : Fin r, ∑ q3 : Fin r,
            U00 p0 q0 * U01 p1 q1 * U10 p2 q2 * U11 p3 q3 * ψ (q0, q1, q2, q3)
          = ∑ q0 : Fin r, ∑ q2 : Fin r, ∑ q1 : Fin r, ∑ q3 : Fin r,
              U00 p0 q0 * U01 p1 q1 * U10 p2 q2 * U11 p3 q3 * ψ (q0, q1, q2, q3) :=
            Finset.sum_congr rfl fun q0 _ => Finset.sum_comm
        _ = ∑ q2 : Fin r, ∑ q0 : Fin r, ∑ q1 : Fin r, ∑ q3 : Fin r,
              U00 p0 q0 * U01 p1 q1 * U10 p2 q2 * U11 p3 q3 * ψ (q0, q1, q2, q3) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun q2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q0 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q3 _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Fintype.sum_prod_type]
  have hU10T : U10ᵀ * (U10ᵀ)ᴴ = 1 := by
    ext i j
    have h := congr_fun (congr_fun hU10 j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] at h ⊢
    have hsum : ∑ k : Fin r, U10 k i * star (U10 k j) = ∑ k : Fin r, star (U10 k j) * U10 k i :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum, h]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hZF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc U3 * Z10 ψ * U10ᵀ * ((U10ᵀ)ᴴ * ((Z10 ψ)ᴴ * U3ᴴ))
      = U3 * (Z10 ψ * (U10ᵀ * (U10ᵀ)ᴴ) * (Z10 ψ)ᴴ) * U3ᴴ := by simp only [Matrix.mul_assoc]
    _ = U3 * (Z10 ψ * (Z10 ψ)ᴴ) * U3ᴴ := by rw [hU10T, Matrix.mul_one]

lemma active_mass_lower_bound {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {r K : ℕ} (hr : 2 ≤ r) (hK : 0 < K)
    (m_rank : G → ℕ)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hΦ_inact : ∀ z (l : Fin r), m_rank (z.1 - z.2) ≤ l.val →
      (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        matUnit l l)
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, Q d → IsRankTwoProj (R d))
    {q0 ν : ℝ} (_hq0 : 0 < q0) (hq_mass : q0 ≤ ravg (fun d => if Q d then (1 : ℝ) else 0))
    (hν_small : Real.sqrt 2 * (r : ℝ) * ν ≤ q0)
    (hX_all : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X →
      ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) ≤ ν) :
    let P_act : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
      Matrix.diagonal fun k : Fin r => if k.val < m_rank d then (1 : ℂ) else 0
    ∃ j0 : Fin r,
      q0 / (2 * (r : ℝ)) ≤
        ravg (fun d : G => if Q d then ∑ k : Fin r, ‖(P_act d * R d) k j0‖ ^ 2 else 0) := by
  intro P_act
  have hK3_pos : 0 < K ^ 3 := pow_pos hK 3
  have hinact_l : ∀ l : Fin r,
      ravg (fun d : G =>
        if Q d then (if m_rank d ≤ l.val then (R d l l).re / Real.sqrt 2 else 0) else 0) ≤ ν := by
    intro l
    let Xl : G × G → Matrix (Fin r) (Fin r) ℂ := fun _ => matUnit l l
    have hXl : IsTestField K Xl := by
      refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, l, l, false,
        ⟨fun _ => ⟨0, hK3_pos⟩, fun _ => ⟨0, hK3_pos⟩, fun _ _ => 1, fun _ _ => rfl⟩,
        fun _ => by simp, fun _ => by simp, fun _ => by simp, fun a b => ?_⟩
      simp only [Xl, mul_one, one_smul, Bool.false_eq_true, ↓reduceIte]
      have hEh : (matUnit l l)ᴴ = matUnit l l := by
        ext i j; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
        by_cases h : j = l ∧ i = l
        · rcases h with ⟨rfl, rfl⟩; simp
        · have h2 : ¬ (i = l ∧ j = l) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
          simp [h, h2]
      rw [hEh]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have hbd := hX_all Xl hXl
    refine (ravg_mono fun d => ?_).trans hbd
    by_cases hQd : Q d
    · simp only [ite_eq_left hQd]
      by_cases hl : m_rank d ≤ l.val
      · simp only [ite_eq_left hl]
        have hVl : VField Φ Xl d = matUnit l l := by
          ext i j
          simp only [VField, Xl, Matrix.of_apply]
          have hpt : ∀ t : G,
              ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l *
                (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) i j = matUnit l l i j := fun t => by
            rw [hΦ_inact (d + t, t) l (by simpa only [add_sub_cancel_right] using hl)]
          simp_rw [hpt]
          unfold avg
          have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp [hN]
        rw [hVl, frobNorm, frobSq_tracelessProj_matUnit_diag (hR d hQd) l,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (R_diag_re_nonneg (hR d hQd) l)]
      · simp only [ite_eq_right hl]; exact frobNorm_nonneg _
    · simp only [ite_eq_right hQd, le_refl]
  have hsum_inact : ravg (fun d : G =>
      if Q d then ∑ l : Fin r, (if m_rank d ≤ l.val then (R d l l).re else 0) else 0) ≤
      Real.sqrt 2 * (r : ℝ) * ν := by
    have h1 : ∑ l : Fin r, ravg (fun d : G =>
        if Q d then (if m_rank d ≤ l.val then (R d l l).re / Real.sqrt 2 else 0) else 0) ≤
        (r : ℝ) * ν := by
      calc ∑ l : Fin r, ravg (fun d : G =>
            if Q d then (if m_rank d ≤ l.val then (R d l l).re / Real.sqrt 2 else 0) else 0)
          ≤ ∑ _l : Fin r, ν := Finset.sum_le_sum fun l _ => hinact_l l
        _ = (r : ℝ) * ν := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ l : Fin r, ravg (fun d : G =>
        if Q d then (if m_rank d ≤ l.val then (R d l l).re / Real.sqrt 2 else 0) else 0) =
        (Real.sqrt 2)⁻¹ * ravg (fun d : G =>
          if Q d then ∑ l : Fin r, (if m_rank d ≤ l.val then (R d l l).re else 0) else 0) := by
      rw [← ravg_const_mul]
      unfold ravg
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only
      split_ifs with hQd
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
      · simp
    rw [h2] at h1
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h1 hs2.le
    rw [← mul_assoc, mul_inv_cancel₀ hs2.ne', one_mul] at h3
    linarith
  have hact_sum : q0 ≤ ravg (fun d : G =>
      if Q d then ∑ k : Fin r, (if k.val < m_rank d then (R d k k).re else 0) else 0) := by
    have hsplit : ∀ d : G,
        (if Q d then ∑ k : Fin r, (if k.val < m_rank d then (R d k k).re else 0) else 0) +
        (if Q d then ∑ l : Fin r, (if m_rank d ≤ l.val then (R d l l).re else 0) else 0) =
        if Q d then (2 : ℝ) else 0 := by
      intro d
      split_ifs with hQd
      · rw [← Finset.sum_add_distrib]
        have htr : ∑ k : Fin r, (R d k k).re = 2 := by
          have h := congr_arg Complex.re (hR d hQd).2.2
          simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.re_ofNat] using h
        rw [← htr]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val < m_rank d
        · have h2 : ¬ m_rank d ≤ k.val := not_le.mpr hk
          simp [hk, h2]
        · have h2 : m_rank d ≤ k.val := not_lt.mp hk
          simp [hk, h2]
      · simp
    have hadd : ravg (fun d : G =>
        if Q d then ∑ k : Fin r, (if k.val < m_rank d then (R d k k).re else 0) else 0) +
        ravg (fun d : G =>
        if Q d then ∑ l : Fin r, (if m_rank d ≤ l.val then (R d l l).re else 0) else 0) =
        2 * ravg (fun d : G => if Q d then (1 : ℝ) else 0) := by
      rw [← ravg_add, ← ravg_const_mul]
      congr 1; funext d; rw [hsplit d]; split_ifs <;> ring
    linarith
  have hcol_sum : ∑ j : Fin r, ravg (fun d : G =>
      if Q d then ∑ k : Fin r, ‖(P_act d * R d) k j‖ ^ 2 else 0) =
      ravg (fun d : G =>
        if Q d then ∑ k : Fin r, (if k.val < m_rank d then (R d k k).re else 0) else 0) := by
    unfold ravg
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hQd : Q d
    · simp only [ite_eq_left hQd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hPR : ∀ j : Fin r, (P_act d * R d) k j =
          if k.val < m_rank d then R d k j else 0 := fun j => by
        simp only [P_act, Matrix.diagonal_mul]
        split_ifs <;> simp
      simp_rw [hPR]
      by_cases hk : k.val < m_rank d
      · simp only [ite_eq_left hk]
        rw [R_diag_re_eq_col_norm_sq (hR d hQd) k]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hkj : R d k j = star (R d j k) := by
          have := congr_fun (congr_fun (hR d hQd).1.eq k) j
          simpa only [Matrix.conjTranspose_apply] using this.symm
        rw [hkj, norm_star]
      · simp [hk]
    · simp [hQd]
  rw [← hcol_sum] at hact_sum
  by_contra hall
  push Not at hall
  have hlt : ∑ j : Fin r, ravg (fun d : G =>
      if Q d then ∑ k : Fin r, ‖(P_act d * R d) k j‖ ^ 2 else 0) <
      ∑ _j : Fin r, (q0 / (2 * (r : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      fun j _ => hall j
  have hcard : ∑ _j : Fin r, (q0 / (2 * (r : ℝ))) = q0 / 2 := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr0]
  linarith

lemma norm_sq_unitaryGroup_mulVec {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (v : Fin r → ℂ) :
    ∑ k : Fin r, ‖((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := by
  have hre : ∀ w : Fin r → ℂ, ∑ k : Fin r, ‖w k‖ ^ 2 = (dotProduct (star w) w).re := by
    intro w; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, hre]
  congr 1
  have h1 : star ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) =
      (star v) ᵥ* (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    ext k; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self U, Matrix.vecMul_one]

lemma norm_sq_unitary_conjTranspose_mulVec' {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (v : Fin r → ℂ) :
    ∑ k : Fin r, ‖((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := by
  have h := norm_sq_unitaryGroup_mulVec (star U) v
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using h

lemma norm_avg_sq_le' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ^ 2 ≤ ravg (fun x => ‖f x‖ ^ 2) := by
  have h1 : ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := norm_avg_le f
  have h2 : (ravg (fun x => ‖f x‖)) ^ 2 ≤ ravg (fun x => ‖f x‖ ^ 2) := ravg_sq_le_ravg_sq _
  nlinarith [norm_nonneg (avg f), ravg_nonneg (fun x => norm_nonneg (f x))]

lemma sum_tensor4 {R : Type*} [CommSemiring R] {r : ℕ} (a b c d : Fin r → R) :
    ∑ p : Fin r × Fin r × Fin r × Fin r, a p.1 * b p.2.1 * c p.2.2.1 * d p.2.2.2 =
      (∑ i, a i) * (∑ i, b i) * (∑ i, c i) * (∑ i, d i) := by
  rw [Fintype.sum_prod_type]
  have h3 : ∀ p0 p1 p2 : Fin r,
      ∑ p3 : Fin r, a p0 * b p1 * c p2 * d p3 = a p0 * b p1 * c p2 * ∑ i, d i := fun p0 p1 p2 =>
    (Finset.mul_sum _ _ _).symm
  have h2 : ∀ p0 p1 : Fin r,
      ∑ p23 : Fin r × Fin r, a p0 * b p1 * c p23.1 * d p23.2 =
      a p0 * b p1 * (∑ i, c i) * ∑ i, d i := fun p0 p1 => by
    rw [Fintype.sum_prod_type]
    simp_rw [h3]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h1 : ∀ p0 : Fin r,
      ∑ p123 : Fin r × Fin r × Fin r, a p0 * b p123.1 * c p123.2.1 * d p123.2.2 =
      a p0 * (∑ i, b i) * (∑ i, c i) * ∑ i, d i := fun p0 => by
    rw [Fintype.sum_prod_type]
    simp_rw [h2]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

lemma prod4_le_one {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a * b * c * d ≤ 1 := by
  have h1 : a * b ≤ 1 := by nlinarith only [ha0, hb0, ha, hb]
  have h2 : c * d ≤ 1 := by nlinarith only [hc0, hd0, hc, hd]
  have h10 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h20 : 0 ≤ c * d := mul_nonneg hc0 hd0
  nlinarith only [h1, h2, h10, h20]

lemma detection_xi_lower {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r : ℕ} (hr : 2 ≤ r)
    {lam : ℝ} (hlam : 0 < lam)
    (m_rank : G → ℕ)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (cRow : G × G → Fin r → ℂ)
    (hΦ_cov : ∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
      (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hΦ_Pact : ∀ z,
      (Φ z : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *
        (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hc_act : ∀ z (k : Fin r), m_rank (z.1 - z.2) ≤ k.val → cRow z k = 0)
    (hactive : ∀ (F : G × G → Fin r → ℂ),
      (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
      (∀ z, Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ
        F z = F z) →
      (∀ h z, F (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
      lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
        ravg (fun w : G × G × G × G =>
          ‖avg (fun h : G =>
            let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
            g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
            star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2))
    {q0 κ : ℝ} (hq0 : 0 < q0) (hκ_le : κ ≤ (lam ^ 3 * q0 / (2 * (r : ℝ))) ^ 4)
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, Q d → IsRankTwoProj (R d))
    (j0 : Fin r)
    (hj0 : q0 / (2 * (r : ℝ)) ≤
      ravg (fun d : G => if Q d then ∑ k : Fin r,
        ‖(Matrix.diagonal (fun l : Fin r =>
          if l.val < m_rank d then (1 : ℂ) else 0) * R d) k j0‖ ^ 2
        else 0)) :
    let ψBase : G → G × G → Fin r → ℂ := fun h z =>
      (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
    let ψ : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
      avg (fun h : G =>
        ψBase h (w.1, w.2.2.1) p.1 * star (ψBase h (w.1, w.2.2.2) p.2.1) *
        star (ψBase h (w.2.1, w.2.2.1) p.2.2.1) * ψBase h (w.2.1, w.2.2.2) p.2.2.2)
    κ ≤ ravg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        ∑ p, ‖(liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ ψ w) p‖ ^ 2
      else 0) := by
  intro ψBase ψ
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_act : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
    Matrix.diagonal fun k : Fin r => if k.val < m_rank d then (1 : ℂ) else 0
  let v0 : G → Fin r → ℂ := fun d k => if Q d then R d k j0 else 0
  let F_act : G × G → Fin r → ℂ := fun z =>
    (Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (P_act (z.1 - z.2) *ᵥ v0 (z.1 - z.2))
  have hPact_idem : ∀ d, P_act d * P_act d = P_act d := fun d => by
    ext i j; simp only [P_act, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]
  have hF_norm : ∀ z, ∑ k : Fin r, ‖F_act z k‖ ^ 2 ≤ 1 := by
    intro z
    dsimp only [F_act]
    rw [norm_sq_unitaryGroup_mulVec]
    by_cases hQ : Q (z.1 - z.2)
    · calc ∑ k : Fin r, ‖(P_act (z.1 - z.2) *ᵥ v0 (z.1 - z.2)) k‖ ^ 2
          ≤ ∑ k : Fin r, ‖R (z.1 - z.2) k j0‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [P_act, Matrix.mulVec_diagonal, v0, ite_eq_left hQ]
            split_ifs <;> simp
        _ = (R (z.1 - z.2) j0 j0).re := (R_diag_re_eq_col_norm_sq (hR _ hQ) j0).symm
        _ ≤ 1 := R_diag_re_le_one (hR _ hQ) j0
    · have h0 : ∀ k, (P_act (z.1 - z.2) *ᵥ v0 (z.1 - z.2)) k = 0 := fun k => by
        simp [P_act, Matrix.mulVec_diagonal, v0, hQ]
      simp [h0]
  have hF_act : ∀ z, P_act (z.1 - z.2) *ᵥ F_act z = F_act z := by
    intro z
    have hcomm : P_act (z.1 - z.2) * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        (Φ z : Matrix (Fin r) (Fin r) ℂ) * P_act (z.1 - z.2) := (hΦ_Pact z).symm
    calc P_act (z.1 - z.2) *ᵥ F_act z
        = (P_act (z.1 - z.2) * (Φ z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ
            (P_act (z.1 - z.2) *ᵥ v0 (z.1 - z.2)) := by
          dsimp only [F_act]; rw [Matrix.mulVec_mulVec]
      _ = ((Φ z : Matrix (Fin r) (Fin r) ℂ) * P_act (z.1 - z.2)) *ᵥ
            (P_act (z.1 - z.2) *ᵥ v0 (z.1 - z.2)) := by rw [hcomm]
      _ = (Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ
            ((P_act (z.1 - z.2) * P_act (z.1 - z.2)) *ᵥ v0 (z.1 - z.2)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = F_act z := by rw [hPact_idem]
  have hF_equiv : ∀ h z, F_act (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F_act z := by
    intro h z
    dsimp only [F_act]
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add]; abel
    rw [hd, hΦ_cov h z, ← Matrix.mulVec_mulVec]
  have hF_l2 : q0 / (2 * (r : ℝ)) ≤ ravg (fun z : G × G => ∑ k : Fin r, ‖F_act z k‖ ^ 2) := by
    let e_dy : G × G ≃ G × G :=
      { toFun := fun dy => (dy.1 + dy.2, dy.2)
        invFun := fun xy => (xy.1 - xy.2, xy.2)
        left_inv := fun ⟨d, y⟩ => by ext <;> simp
        right_inv := fun ⟨x, y⟩ => by ext <;> simp }
    rw [← ravg_equiv e_dy, ravg_prod]
    have hinner : ∀ d : G,
        ravg (fun y : G => ∑ k : Fin r, ‖F_act (d + y, y) k‖ ^ 2) =
        if Q d then ∑ k : Fin r, ‖(P_act d * R d) k j0‖ ^ 2 else 0 := by
      intro d
      have hpt : ∀ y : G, ∑ k : Fin r, ‖F_act (d + y, y) k‖ ^ 2 =
          if Q d then ∑ k : Fin r, ‖(P_act d * R d) k j0‖ ^ 2 else 0 := by
        intro y
        dsimp only [F_act]
        rw [norm_sq_unitaryGroup_mulVec, add_sub_cancel_right]
        split_ifs with hQd
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [P_act, Matrix.mulVec_diagonal, Matrix.diagonal_mul, v0, ite_eq_left hQd]
        · refine Finset.sum_eq_zero fun k _ => ?_
          simp [P_act, Matrix.mulVec_diagonal, v0, hQd]
      simp_rw [hpt]; exact ravg_const _
    simp only [e_dy, Equiv.coe_fn_mk]
    simp_rw [hinner]
    exact hj0
  let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F_act z k
  have hg_cube : κ ≤ ravg (fun w : G × G × G × G =>
      ‖avg (fun h : G =>
        g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
        star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2) := by
    have hact := hactive F_act hF_norm hF_act hF_equiv
    have hpow : (q0 / (2 * (r : ℝ))) ^ 4 ≤
        (ravg (fun z : G × G => ∑ k : Fin r, ‖F_act z k‖ ^ 2)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hF_l2 4
    have h1 : (lam ^ 3 * q0 / (2 * (r : ℝ))) ^ 4 = lam ^ 12 * (q0 / (2 * (r : ℝ))) ^ 4 := by ring
    have h2 : lam ^ 12 * (q0 / (2 * (r : ℝ))) ^ 4 ≤
        lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F_act z k‖ ^ 2)) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  have hg_eq : ∀ h z, g (z + (h, h)) = ∑ q : Fin r, star (ψBase h z q) * v0 (z.1 - z.2) q := by
    intro h z
    dsimp only [g, F_act]
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add]; abel
    rw [hd, Matrix.mulVec_mulVec]
    have hcomm : (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) * P_act (z.1 - z.2) =
        P_act (z.1 - z.2) * (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) := by
      simpa only [hd] using hΦ_Pact (z + (h, h))
    rw [hcomm, ← Matrix.mulVec_mulVec]
    have hdrop : ∑ k : Fin r, cRow (z + (h, h)) k *
        (P_act (z.1 - z.2) *ᵥ ((Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *ᵥ v0 (z.1 - z.2))) k =
        ∑ k : Fin r, cRow (z + (h, h)) k *
        ((Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *ᵥ v0 (z.1 - z.2)) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [P_act, Matrix.mulVec_diagonal]
      by_cases hk : k.val < m_rank (z.1 - z.2)
      · simp [hk]
      · have h0 := hc_act (z + (h, h)) k (by rw [hd]; exact not_lt.mp hk)
        simp [hk, h0]
    rw [hdrop]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ψBase, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine hg_cube.trans (ravg_mono fun w => ?_)
  let ξw := liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ ψ w
  let u_vec : Fin r × Fin r × Fin r × Fin r → ℂ := fun p =>
    v0 (w.1 - w.2.2.1) p.1 * star (v0 (w.1 - w.2.2.2) p.2.1) *
    star (v0 (w.2.1 - w.2.2.1) p.2.2.1) * v0 (w.2.1 - w.2.2.2) p.2.2.2
  have hrect_eq : avg (fun h : G =>
      g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
      star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h)) =
      ∑ p : Fin r × Fin r × Fin r × Fin r, star (ψ w p) * u_vec p := by
    have hpt : ∀ h : G,
        g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
        star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h) =
        ∑ p : Fin r × Fin r × Fin r × Fin r,
          star (ψBase h (w.1, w.2.2.1) p.1 * star (ψBase h (w.1, w.2.2.2) p.2.1) *
            star (ψBase h (w.2.1, w.2.2.1) p.2.2.1) * ψBase h (w.2.1, w.2.2.2) p.2.2.2) *
          u_vec p := by
      intro h
      have h00 := hg_eq h (w.1, w.2.2.1)
      have h01 := hg_eq h (w.1, w.2.2.2)
      have h10 := hg_eq h (w.2.1, w.2.2.1)
      have h11 := hg_eq h (w.2.1, w.2.2.2)
      simp only [Prod.mk_add_mk] at h00 h01 h10 h11
      rw [h00, h01, h10, h11]
      simp only [star_sum, star_mul', star_star]
      rw [← sum_tensor4]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [u_vec]; ring
    simp_rw [hpt]
    dsimp only [ψ]
    unfold avg
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [star_mul', star_sum, Complex.star_def, map_inv₀, map_natCast, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hrect_eq]
  by_cases hQ00 : Q (w.1 - w.2.2.1)
  · rw [ite_eq_left hQ00]
    have hRu : ∀ p : Fin r × Fin r × Fin r × Fin r,
        (liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ u_vec) p = u_vec p := by
      intro ⟨p0, p1, p2, p3⟩
      simp only [Matrix.mulVec, dotProduct, liftFirst, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have h1 : (∑ q0 : Fin r, ∑ q123 : Fin r × Fin r × Fin r,
          (if (p1, p2, p3) = q123 then R (w.1 - w.2.2.1) p0 q0 else 0) * u_vec (q0, q123)) =
          ∑ q0 : Fin r, R (w.1 - w.2.2.1) p0 q0 * u_vec (q0, p1, p2, p3) := by
        refine Finset.sum_congr rfl fun q0 _ => ?_
        rw [Finset.sum_eq_single (p1, p2, p3) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
      rw [h1]
      dsimp only [u_vec, v0]
      simp only [ite_eq_left hQ00]
      have hRR : ∑ q0 : Fin r, R (w.1 - w.2.2.1) p0 q0 * R (w.1 - w.2.2.1) q0 j0 =
          R (w.1 - w.2.2.1) p0 j0 := by
        have := congr_fun (congr_fun (hR _ hQ00).2.1 p0) j0
        simpa only [Matrix.mul_apply] using this
      calc ∑ q0 : Fin r, R (w.1 - w.2.2.1) p0 q0 *
            (R (w.1 - w.2.2.1) q0 j0 * star (v0 (w.1 - w.2.2.2) p1) *
             star (v0 (w.2.1 - w.2.2.1) p2) * v0 (w.2.1 - w.2.2.2) p3)
          = (∑ q0 : Fin r, R (w.1 - w.2.2.1) p0 q0 * R (w.1 - w.2.2.1) q0 j0) *
            (star (v0 (w.1 - w.2.2.2) p1) * star (v0 (w.2.1 - w.2.2.1) p2) *
             v0 (w.2.1 - w.2.2.2) p3) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q0 _ => by ring
        _ = R (w.1 - w.2.2.1) p0 j0 * star (v0 (w.1 - w.2.2.2) p1) *
            star (v0 (w.2.1 - w.2.2.1) p2) * v0 (w.2.1 - w.2.2.2) p3 := by rw [hRR]; ring
    have hinner_ξ : ∑ p, star (ψ w p) * u_vec p = ∑ p, star (ξw p) * u_vec p := by
      calc ∑ p, star (ψ w p) * u_vec p
          = ∑ p, star (ψ w p) *
              (liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ u_vec) p :=
            Finset.sum_congr rfl fun p _ => by rw [hRu p]
        _ = ∑ q, star (ξw q) * u_vec q := by
            simp only [ξw, Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul',
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
            have hLh : liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) p q =
                star (liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) q p) := by
              simp only [liftFirst, Matrix.of_apply]
              by_cases h2 : p.2 = q.2
              · simp only [ite_eq_left h2, ite_eq_left h2.symm]
                have := congr_fun (congr_fun (hR _ hQ00).1.eq p.1) q.1
                simpa only [Matrix.conjTranspose_apply] using this.symm
              · have h2' : q.2 ≠ p.2 := fun h => h2 h.symm
                simp [h2, h2']
            rw [hLh]; ring
    rw [hinner_ξ]
    have hu_norm : ∑ p, ‖u_vec p‖ ^ 2 ≤ 1 := by
      have hv0_norm : ∀ d, ∑ k : Fin r, ‖v0 d k‖ ^ 2 ≤ 1 := fun d => by
        by_cases hQd : Q d
        · simp only [v0, ite_eq_left hQd, ← R_diag_re_eq_col_norm_sq (hR d hQd) j0]
          exact R_diag_re_le_one (hR d hQd) j0
        · simp [v0, hQd]
      have hfac : ∑ p : Fin r × Fin r × Fin r × Fin r, ‖u_vec p‖ ^ 2 =
          (∑ i, ‖v0 (w.1 - w.2.2.1) i‖ ^ 2) * (∑ i, ‖v0 (w.1 - w.2.2.2) i‖ ^ 2) *
          (∑ i, ‖v0 (w.2.1 - w.2.2.1) i‖ ^ 2) * (∑ i, ‖v0 (w.2.1 - w.2.2.2) i‖ ^ 2) := by
        simpa only [u_vec, norm_mul, norm_star, mul_pow] using
          sum_tensor4 (fun i => ‖v0 (w.1 - w.2.2.1) i‖ ^ 2)
            (fun i => ‖v0 (w.1 - w.2.2.2) i‖ ^ 2)
            (fun i => ‖v0 (w.2.1 - w.2.2.1) i‖ ^ 2)
            (fun i => ‖v0 (w.2.1 - w.2.2.2) i‖ ^ 2)
      rw [hfac]
      exact prod4_le_one
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hv0_norm _) (hv0_norm _) (hv0_norm _) (hv0_norm _)
    have hcs : ‖∑ p, star (ξw p) * u_vec p‖ ^ 2 ≤ (∑ p, ‖ξw p‖ ^ 2) * (∑ p, ‖u_vec p‖ ^ 2) := by
      have h1 : ‖∑ p, star (ξw p) * u_vec p‖ ≤ ∑ p, ‖ξw p‖ * ‖u_vec p‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul, norm_star])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖ξw p‖) (fun p => ‖u_vec p‖)
      nlinarith [norm_nonneg (∑ p, star (ξw p) * u_vec p)]
    have hξ_nn : 0 ≤ ∑ p, ‖ξw p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · rw [ite_eq_right hQ00]
    have hu0 : ∀ p, u_vec p = 0 := fun p => by simp [u_vec, v0, hQ00]
    simp [hu0]

lemma detection_gamma_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r : ℕ}
    {Q : G → Prop} [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, Q d → IsRankTwoProj (R d))
    (Z : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
    (hZ_frob : ∀ v, frobSq (Z v) = ∑ p, ‖v p‖ ^ 2)
    (hZ_sub : ∀ u v, Z u - Z v = Z (fun p => u p - v p))
    (U3 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)
    (hU3 : ∀ w, (U3 w)ᴴ * U3 w = 1)
    (ψ FT F0 : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ)
    (hψ_norm : ∀ w, ∑ p, ‖ψ w p‖ ^ 2 ≤ 1)
    (hFT_norm : ∀ w, ∑ p, ‖FT w p‖ ^ 2 ≤ 1)
    (hF0_norm : ∀ w, ∑ p, ‖F0 w p‖ ^ 2 ≤ 1)
    (hΓ_eq : ∀ w, Z (FT w) * (Z (FT w))ᴴ = U3 w * (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)
    {ε B : ℝ} (hε : 0 < ε)
    (hF0_err : ravg (fun w : G × G × G × G => ∑ p, ‖FT w p - F0 w p‖ ^ 2) ≤ ε ^ 2)
    (hpair : ‖avg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
          (Z (F0 w) * (Z (F0 w))ᴴ)).trace
      else 0)‖ ≤ B) :
    ravg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        frobSq (blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ))
      else 0) ≤ 2 * ε + B := by
  have herr_avg : ravg (fun w : G × G × G × G =>
      2 * Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2)) ≤ 2 * ε := by
    rw [ravg_const_mul]
    have hsq := ravg_sq_le_ravg_sq (fun w : G × G × G × G =>
      Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2))
    have hsimp : ravg (fun w : G × G × G × G =>
        (Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2)) ^ 2) =
        ravg (fun w : G × G × G × G => ∑ p, ‖FT w p - F0 w p‖ ^ 2) := by
      congr 1; funext w
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsimp] at hsq
    have hnn : 0 ≤ ravg (fun w : G × G × G × G =>
        Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2)) := ravg_nonneg fun _ => Real.sqrt_nonneg _
    have hle : ravg (fun w : G × G × G × G =>
        Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2)) ≤ ε := by nlinarith
    linarith
  have hpt : ∀ w : G × G × G × G,
      (if Q (w.1 - w.2.2.1) then
        frobSq (blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ))
      else 0) ≤
      2 * Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2) +
      (if Q (w.1 - w.2.2.1) then
        ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
          (Z (F0 w) * (Z (F0 w))ᴴ)).trace
      else 0).re := by
    intro w
    by_cases hQw : Q (w.1 - w.2.2.1)
    · rw [ite_eq_left hQw, ite_eq_left hQw]
      have hU_unit := hU3 w
      let γw := Z (ψ w) * (Z (ψ w))ᴴ
      let Mw := Z (F0 w) * (Z (F0 w))ᴴ
      let Bw := U3 w * blockTraceless (R (w.1 - w.2.2.1)) γw * (U3 w)ᴴ
      have hγ_bd : frobSq γw ≤ 1 := by
        have h1 := frobSq_mul_le (Z (ψ w)) (Z (ψ w))ᴴ
        have h2 : frobSq (Z (ψ w))ᴴ = frobSq (Z (ψ w)) := by
          rw [← frobNorm_sq, frobNorm_conjTranspose, frobNorm_sq]
        rw [h2, hZ_frob] at h1
        have h3 := hψ_norm w
        have h4 : 0 ≤ ∑ p, ‖ψ w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hB_eq : frobSq (blockTraceless (R (w.1 - w.2.2.1)) γw) =
          (Bwᴴ * (Z (FT w) * (Z (FT w))ᴴ - Mw)).trace.re + (Bwᴴ * Mw).trace.re := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, sub_add_cancel, hΓ_eq w]
        exact (blockTraceless_unitary_trace_re (hR _ hQw) (U3 w) hU_unit γw).symm
      rw [hB_eq]
      have hB_norm : frobNorm Bw ≤ 1 := by
        have hsq : frobSq Bw = frobSq (blockTraceless (R (w.1 - w.2.2.1)) γw) := by
          rw [frobSq_eq_trace_re, frobSq_eq_trace_re]
          congr 1
          let X := blockTraceless (R (w.1 - w.2.2.1)) γw
          change ((U3 w * X * (U3 w)ᴴ)ᴴ * (U3 w * X * (U3 w)ᴴ)).trace = (Xᴴ * X).trace
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          have h1 : U3 w * (Xᴴ * (U3 w)ᴴ) * (U3 w * X * (U3 w)ᴴ) =
              U3 w * (Xᴴ * ((U3 w)ᴴ * U3 w) * X) * (U3 w)ᴴ := by simp only [Matrix.mul_assoc]
          rw [h1, hU_unit, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_unit,
            Matrix.one_mul]
        have hle : frobSq Bw ≤ 1 :=
          hsq.le.trans ((frobSq_blockTraceless_le (hR _ hQw) γw).trans hγ_bd)
        simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hle
      have hlip := frobNorm_mul_conjTranspose_sub_le (Z (FT w)) (Z (F0 w))
        (by rw [hZ_frob]; exact hFT_norm w) (by rw [hZ_frob]; exact hF0_norm w)
      have hZdiff : frobNorm (Z (FT w) - Z (F0 w)) = Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2) := by
        rw [hZ_sub, frobNorm, hZ_frob]
      rw [hZdiff] at hlip
      have htr_le : (Bwᴴ * (Z (FT w) * (Z (FT w))ᴴ - Mw)).trace.re ≤
          2 * Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2) := by
        have h1 := (Complex.re_le_norm _).trans
          (norm_trace_mul_le_frobNorm Bw (Z (FT w) * (Z (FT w))ᴴ - Mw))
        nlinarith [frobNorm_nonneg (Z (FT w) * (Z (FT w))ᴴ - Mw)]
      linarith
    · rw [ite_eq_right hQw, ite_eq_right hQw]; simp [Real.sqrt_nonneg]
  have hre_avg : ravg (fun w : G × G × G × G =>
      (if Q (w.1 - w.2.2.1) then
        ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
          (Z (F0 w) * (Z (F0 w))ᴴ)).trace
      else 0).re) ≤ B := by
    have heq : ravg (fun w : G × G × G × G =>
        (if Q (w.1 - w.2.2.1) then
          ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
            (Z (F0 w) * (Z (F0 w))ᴴ)).trace
        else 0).re) =
        (avg (fun w : G × G × G × G =>
          if Q (w.1 - w.2.2.1) then
            ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
              (Z (F0 w) * (Z (F0 w))ᴴ)).trace
          else 0)).re := by
      unfold ravg avg
      rw [Complex.mul_re, Complex.re_sum]
      have him : (((Fintype.card (G × G × G × G) : ℂ)⁻¹)).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      have hre : (((Fintype.card (G × G × G × G) : ℂ)⁻¹)).re =
          (Fintype.card (G × G × G × G) : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [him, hre, zero_mul, sub_zero]
    rw [heq]
    exact (Complex.re_le_norm _).trans hpair
  calc ravg (fun w : G × G × G × G =>
        if Q (w.1 - w.2.2.1) then
          frobSq (blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ))
        else 0)
      ≤ ravg (fun w : G × G × G × G =>
          2 * Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2) +
          (if Q (w.1 - w.2.2.1) then
            ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
              (Z (F0 w) * (Z (F0 w))ᴴ)).trace
          else 0).re) := ravg_mono hpt
    _ = ravg (fun w : G × G × G × G => 2 * Real.sqrt (∑ p, ‖FT w p - F0 w p‖ ^ 2)) +
        ravg (fun w : G × G × G × G =>
          (if Q (w.1 - w.2.2.1) then
            ((U3 w * blockTraceless (R (w.1 - w.2.2.1)) (Z (ψ w) * (Z (ψ w))ᴴ) * (U3 w)ᴴ)ᴴ *
              (Z (F0 w) * (Z (F0 w))ᴴ)).trace
          else 0).re) := ravg_add _ _
    _ ≤ 2 * ε + B := add_le_add herr_avg hre_avg

lemma avg_tensor4_norm_sq_le {G : Type*} [Fintype G] [Nonempty G] {r : ℕ}
    (f : G → G × G → Fin r → ℂ) (hf : ∀ h z, ∑ k : Fin r, ‖f h z k‖ ^ 2 ≤ 1)
    (w : G × G × G × G) :
    ∑ p : Fin r × Fin r × Fin r × Fin r,
      ‖avg (fun h : G =>
        f h (w.1, w.2.2.1) p.1 * star (f h (w.1, w.2.2.2) p.2.1) *
        star (f h (w.2.1, w.2.2.1) p.2.2.1) * f h (w.2.1, w.2.2.2) p.2.2.2)‖ ^ 2 ≤ 1 := by
  have hpt : ∀ p : Fin r × Fin r × Fin r × Fin r,
      ‖avg (fun h : G =>
        f h (w.1, w.2.2.1) p.1 * star (f h (w.1, w.2.2.2) p.2.1) *
        star (f h (w.2.1, w.2.2.1) p.2.2.1) * f h (w.2.1, w.2.2.2) p.2.2.2)‖ ^ 2 ≤
      ravg (fun h : G =>
        ‖f h (w.1, w.2.2.1) p.1‖ ^ 2 * ‖f h (w.1, w.2.2.2) p.2.1‖ ^ 2 *
        ‖f h (w.2.1, w.2.2.1) p.2.2.1‖ ^ 2 * ‖f h (w.2.1, w.2.2.2) p.2.2.2‖ ^ 2) := fun p => by
    simpa only [norm_mul, norm_star, mul_pow] using norm_avg_sq_le' (fun h : G =>
      f h (w.1, w.2.2.1) p.1 * star (f h (w.1, w.2.2.2) p.2.1) *
      star (f h (w.2.1, w.2.2.1) p.2.2.1) * f h (w.2.1, w.2.2.2) p.2.2.2)
  calc ∑ p : Fin r × Fin r × Fin r × Fin r,
        ‖avg (fun h : G =>
          f h (w.1, w.2.2.1) p.1 * star (f h (w.1, w.2.2.2) p.2.1) *
          star (f h (w.2.1, w.2.2.1) p.2.2.1) * f h (w.2.1, w.2.2.2) p.2.2.2)‖ ^ 2
      ≤ ∑ p : Fin r × Fin r × Fin r × Fin r, ravg (fun h : G =>
          ‖f h (w.1, w.2.2.1) p.1‖ ^ 2 * ‖f h (w.1, w.2.2.2) p.2.1‖ ^ 2 *
          ‖f h (w.2.1, w.2.2.1) p.2.2.1‖ ^ 2 * ‖f h (w.2.1, w.2.2.2) p.2.2.2‖ ^ 2) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = ravg (fun h : G => ∑ p : Fin r × Fin r × Fin r × Fin r,
          ‖f h (w.1, w.2.2.1) p.1‖ ^ 2 * ‖f h (w.1, w.2.2.2) p.2.1‖ ^ 2 *
          ‖f h (w.2.1, w.2.2.1) p.2.2.1‖ ^ 2 * ‖f h (w.2.1, w.2.2.2) p.2.2.2‖ ^ 2) := by
        unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ravg (fun _ : G => (1 : ℝ)) := by
        refine ravg_mono fun h => ?_
        rw [sum_tensor4 (fun i => ‖f h (w.1, w.2.2.1) i‖ ^ 2)
          (fun i => ‖f h (w.1, w.2.2.2) i‖ ^ 2)
          (fun i => ‖f h (w.2.1, w.2.2.1) i‖ ^ 2)
          (fun i => ‖f h (w.2.1, w.2.2.2) i‖ ^ 2)]
        exact prod4_le_one
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (hf h _) (hf h _) (hf h _) (hf h _)
    _ = 1 := ravg_const 1

lemma separating_detection_core {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r : ℕ} (hr : 2 ≤ r)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (m_rank : G → ℕ)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (cRow : G × G → Fin r → ℂ)
    (hΦ_cov : ∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
      (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hΦ_inact : ∀ z (l : Fin r), m_rank (z.1 - z.2) ≤ l.val →
      (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        matUnit l l)
    (hΦ_Pact : ∀ z,
      (Φ z : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *
        (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hc_act : ∀ z (k : Fin r), m_rank (z.1 - z.2) ≤ k.val → cRow z k = 0)
    (hc_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1)
    (hactive : ∀ (F : G × G → Fin r → ℂ),
      (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
      (∀ z, Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ
        F z = F z) →
      (∀ h z, F (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
      lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
        ravg (fun w : G × G × G × G =>
          ‖avg (fun h : G =>
            let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
            g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
            star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2))
    {q0 κ : ℝ} (hq0 : 0 < q0) (hq01 : q0 < 1)
    (hκ : 0 < κ) (hκ_le : κ ≤ (lam ^ 3 * q0 / (2 * (r : ℝ))) ^ 4)
    {K : ℕ} (hK : 0 < K)
    (happrox :
      let sBase : G → G × G → Fin r → ℂ := fun h z =>
        (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
      let FTensor : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
        avg (fun h : G =>
          sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
          star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2)
      let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
      ∃ (P : PartFn G K) (tbl : TensorTab K r),
        let F0 : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ :=
          fun w => tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2)
        (∀ w, ∑ p, ‖F0 w p‖ ^ 2 ≤ 1) ∧
        ravg (fun w : G × G × G × G => ∑ p, ‖FTensor w p - F0 w p‖ ^ 2) ≤ ε ^ 2)
    (hplane_contra : ∀ (R : Matrix (Fin r) (Fin r) ℂ), IsRankTwoProj R →
      ∀ (ψ : Fin r × Fin r × Fin r × Fin r → ℂ),
        let ξ : Fin r × Fin r × Fin r × Fin r → ℂ :=
          liftFirst (α := Fin r × Fin r × Fin r) R *ᵥ ψ
        let Z01 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
          fun v => Matrix.of fun p j => v (p.1, j, p.2.1, p.2.2)
        let Z10 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
          fun v => Matrix.of fun p j => v (p.1, p.2.1, j, p.2.2)
        ∑ p, ‖ξ p‖ ^ 2 ≤
          4 * Real.sqrt ((r : ℝ) ^ 3) *
            (frobNorm (blockTraceless R (Z01 ψ * (Z01 ψ)ᴴ)) +
             frobNorm (blockTraceless R (Z10 ψ * (Z10 ψ)ᴴ))))
    (Q : G → Prop) [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hq_mass : q0 ≤ ravg (fun d => if Q d then (1 : ℝ) else 0))
    (hR : ∀ d, Q d → IsRankTwoProj (R d)) :
    let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
    ∃ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X ∧
      ν < ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) := by
  intro ν
  by_contra hno
  push Not at hno
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hν_nonneg : 0 ≤ ν := by dsimp only [ν]; positivity
  let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hκ_le_q0 : κ ≤ q0 := by
    have h1 : lam ^ 3 ≤ 1 := pow_le_one₀ hlam.le hlam1
    have h2 : lam ^ 3 * q0 / (2 * (r : ℝ)) ≤ q0 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 0 ≤ lam ^ 3 * q0 / (2 * (r : ℝ)) := by positivity
    have h4 : (lam ^ 3 * q0 / (2 * (r : ℝ))) ^ 4 ≤ q0 ^ 4 := pow_le_pow_left₀ h3 h2 4
    have h5 : q0 ^ 4 ≤ q0 := by
      have hq2 : q0 ^ 2 ≤ q0 := by nlinarith
      have hq3 : q0 ^ 3 ≤ q0 := by nlinarith
      nlinarith
    linarith
  have hν_small : Real.sqrt 2 * (r : ℝ) * ν ≤ q0 := by
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hκ2 : κ ^ 2 ≤ q0 := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    have hr1_pow : (r : ℝ) ≤ ((r : ℝ) + 1) ^ 15 := by
      have h1 : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have h2 : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 15 := le_self_pow₀ hr1 (by norm_num)
      linarith
    have hν_bd : (r : ℝ) * ν ≤ q0 / 2 ^ 20 := by
      dsimp only [ν]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (r : ℝ) * κ ^ 2 ≤ ((r : ℝ) + 1) ^ 15 * q0 :=
        mul_le_mul hr1_pow hκ2 (sq_nonneg _) (by positivity)
      nlinarith
    have hmul : Real.sqrt 2 * ((r : ℝ) * ν) ≤ 2 * (q0 / 2 ^ 20) :=
      mul_le_mul hs2 hν_bd (by positivity) (by norm_num)
    linarith
  obtain ⟨j0, hj0⟩ := active_mass_lower_bound hr hK m_rank Φ hΦ_inact R hR hq0 hq_mass hν_small hno
  let ψBase : G → G × G → Fin r → ℂ := fun h z =>
    (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
  let ψ : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
    avg (fun h : G =>
      ψBase h (w.1, w.2.2.1) p.1 * star (ψBase h (w.1, w.2.2.2) p.2.1) *
      star (ψBase h (w.2.1, w.2.2.1) p.2.2.1) * ψBase h (w.2.1, w.2.2.2) p.2.2.2)
  have hξ_lower := detection_xi_lower hr hlam m_rank Φ σ cRow hΦ_cov hΦ_Pact hc_act hactive
    hq0 hκ_le R hR j0 hj0
  have hψBase_norm : ∀ h z, ∑ k : Fin r, ‖ψBase h z k‖ ^ 2 ≤ 1 := fun h z => by
    dsimp only [ψBase]
    rw [norm_sq_unitary_conjTranspose_mulVec']
    simpa only [norm_star] using hc_norm (z + (h, h))
  have hψ_norm : ∀ w, ∑ p, ‖ψ w p‖ ^ 2 ≤ 1 := fun w =>
    avg_tensor4_norm_sq_le ψBase hψBase_norm w
  have hψ_inv : ∀ w h', ψ (w.1 + h', w.2.1 + h', w.2.2.1 + h', w.2.2.2 + h') = ψ w := by
    intro w h'; funext p
    dsimp only [ψ]
    rw [← avg_equiv (Equiv.addLeft (-h'))]
    congr 1; funext h
    have hpt : ∀ a b : G, ψBase (-h' + h) (a + h', b + h') = ψBase h (a, b) := fun a b => by
      dsimp only [ψBase]
      have heq : (a + h', b + h') + (-h' + h, -h' + h) = (a, b) + (h, h) := by
        simp only [Prod.mk_add_mk]; congr 1 <;> abel
      rw [heq]
    simp only [Equiv.coe_addLeft, hpt]
  obtain ⟨P, tbl, hF0_norm, hF0_err⟩ := happrox
  let sBase : G → G × G → Fin r → ℂ := fun h z =>
    (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (fun k => star (cRow (z + (h, h)) k))
  let FTensor : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ := fun w p =>
    avg (fun h : G =>
      sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
      star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2)
  let F0 : G × G × G × G → Fin r × Fin r × Fin r × Fin r → ℂ :=
    fun w => tbl (P w.1) (P w.2.1) (P w.2.2.1) (P w.2.2.2)
  have hsBase_eq : ∀ h z, sBase h z = (Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ ψBase h z := by
    intro h z
    dsimp only [sBase, ψBase]
    have hunit : (Φ z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self (Φ z)
    rw [Matrix.mulVec_mulVec, hΦ_cov h z, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      hunit, Matrix.one_mul]
  have hFT_tensor : ∀ w p,
      FTensor w p = ∑ q : Fin r × Fin r × Fin r × Fin r,
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
        star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.2.2.1 q.2.2.1) *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2.2 q.2.2.2 * ψ w q := by
    intro w p
    dsimp only [FTensor, ψ]
    have hpt : ∀ h : G,
        sBase h (w.1, w.2.2.1) p.1 * star (sBase h (w.1, w.2.2.2) p.2.1) *
        star (sBase h (w.2.1, w.2.2.1) p.2.2.1) * sBase h (w.2.1, w.2.2.2) p.2.2.2 =
        ∑ q : Fin r × Fin r × Fin r × Fin r,
          (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
          star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
          star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.2.2.1 q.2.2.1) *
          (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2.2 q.2.2.2 *
          (ψBase h (w.1, w.2.2.1) q.1 * star (ψBase h (w.1, w.2.2.2) q.2.1) *
           star (ψBase h (w.2.1, w.2.2.1) q.2.2.1) * ψBase h (w.2.1, w.2.2.2) q.2.2.2) := by
      intro h
      rw [hsBase_eq h (w.1, w.2.2.1), hsBase_eq h (w.1, w.2.2.2),
        hsBase_eq h (w.2.1, w.2.2.1), hsBase_eq h (w.2.1, w.2.2.2)]
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
      rw [← sum_tensor4]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hpt]
    unfold avg
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  let Z01 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
    fun v => Matrix.of fun p j => v (p.1, j, p.2.1, p.2.2)
  let Z10 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
    fun v => Matrix.of fun p j => v (p.1, p.2.1, j, p.2.2)
  have hfrobSq_Z01 : ∀ v, frobSq (Z01 v) = ∑ p, ‖v p‖ ^ 2 := fun v => by
    unfold frobSq Z01
    simp only [Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, ‖v (a, d, b, c)‖ ^ 2
        = ∑ b : Fin r, ∑ d : Fin r, ∑ c : Fin r, ‖v (a, d, b, c)‖ ^ 2 :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ d : Fin r, ∑ b : Fin r, ∑ c : Fin r, ‖v (a, d, b, c)‖ ^ 2 := Finset.sum_comm
  have hfrobSq_Z10 : ∀ v, frobSq (Z10 v) = ∑ p, ‖v p‖ ^ 2 := fun v => by
    unfold frobSq Z10
    simp only [Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  let U01 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
    fun w => Matrix.of fun p q =>
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
      star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2
  let U10 : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ :=
    fun w => Matrix.of fun p q =>
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
      star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.1 q.2.1) *
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2
  have hU01_unit : ∀ w, (U01 w)ᴴ * U01 w = 1 := fun w => by
    have h := tensor3_conjTranspose_mul_self
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ)
      (Matrix.of fun i j => star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ)
      (Unitary.coe_star_mul_self _) (matConj_unitary _).1 (Unitary.coe_star_mul_self _)
    have heq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2) = U01 w := by
      ext p q; simp only [U01, Matrix.of_apply]
    rwa [heq] at h
  have hU10_unit : ∀ w, (U10 w)ᴴ * U10 w = 1 := fun w => by
    have h := tensor3_conjTranspose_mul_self
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ)
      (Matrix.of fun i j => star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ)
      (Unitary.coe_star_mul_self _) (matConj_unitary _).1 (Unitary.coe_star_mul_self _)
    have heq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2) = U10 w := by
      ext p q; simp only [U10, Matrix.of_apply]
    rwa [heq] at h
  have hΓ01_eq : ∀ w, Z01 (FTensor w) * (Z01 (FTensor w))ᴴ =
      U01 w * (Z01 (ψ w) * (Z01 (ψ w))ᴴ) * (U01 w)ᴴ := fun w => by
    have h := Z01_mul_conjTranspose_tensor
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ)
      (Matrix.of fun i j => star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Matrix.of fun i j => star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ)
      (matConj_unitary (Φ (w.1, w.2.2.2))).1 (ψ w)
    have hFT_w : (fun p => ∑ q : Fin r × Fin r × Fin r × Fin r,
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.2.1 q.2.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2.2 q.2.2.2 * ψ w q) =
        FTensor w := funext fun p => (hFT_tensor w p).symm
    have heq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2) = U01 w := by
      ext p q; simp only [U01, Matrix.of_apply]
    rwa [hFT_w, heq] at h
  have hΓ10_eq : ∀ w, Z10 (FTensor w) * (Z10 (FTensor w))ᴴ =
      U10 w * (Z10 (ψ w) * (Z10 (ψ w))ᴴ) * (U10 w)ᴴ := fun w => by
    have h := Z10_mul_conjTranspose_tensor
      (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ)
      (Matrix.of fun i j => star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Matrix.of fun i j => star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j))
      (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ)
      (matConj_unitary (Φ (w.2.1, w.2.2.1))).1 (ψ w)
    have hFT_w : (fun p => ∑ q : Fin r × Fin r × Fin r × Fin r,
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.2.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.2.1 q.2.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2.2 q.2.2.2 * ψ w q) =
        FTensor w := funext fun p => (hFT_tensor w p).symm
    have heq : (Matrix.of fun p q : Fin r × Fin r × Fin r =>
        (Φ (w.1, w.2.2.1) : Matrix (Fin r) (Fin r) ℂ) p.1 q.1 *
        (Matrix.of fun i j =>
          star ((Φ (w.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) i j)) p.2.1 q.2.1 *
        (Φ (w.2.1, w.2.2.2) : Matrix (Fin r) (Fin r) ℂ) p.2.2 q.2.2) = U10 w := by
      ext p q; simp only [U10, Matrix.of_apply]
    rwa [hFT_w, heq] at h
  have hFT_norm : ∀ w, ∑ p, ‖FTensor w p‖ ^ 2 ≤ 1 := fun w => by
    have htr_frob : ∀ A : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ,
        frobSq A = (A * Aᴴ).trace.re := fun A => by
      rw [frobSq_eq_trace_re, Matrix.trace_mul_comm]
    rw [← hfrobSq_Z01, htr_frob, hΓ01_eq w, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU01_unit w,
      Matrix.one_mul, ← htr_frob, hfrobSq_Z01]
    exact hψ_norm w
  have hmat_entry_bd : ∀ (v : Fin r × Fin r × Fin r × Fin r → ℂ)
      (Z : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ),
      frobSq (Z v) = ∑ p, ‖v p‖ ^ 2 → (∑ p, ‖v p‖ ^ 2 ≤ 1) →
      frobSq (Z v * (Z v)ᴴ) ≤ 1 ∧ ∀ p q, ‖(Z v * (Z v)ᴴ) p q‖ ≤ 1 := by
    intro v Z hZf hv
    have hf : frobSq (Z v * (Z v)ᴴ) ≤ 1 := by
      have h1 := frobSq_mul_le (Z v) (Z v)ᴴ
      have h2 : frobSq (Z v)ᴴ = frobSq (Z v) := by
        rw [← frobNorm_sq, frobNorm_conjTranspose, frobNorm_sq]
      rw [h2, hZf] at h1
      have h4 : 0 ≤ ∑ p, ‖v p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    refine ⟨hf, fun p q => ?_⟩
    have hsq : ‖(Z v * (Z v)ᴴ) p q‖ ^ 2 ≤ frobSq (Z v * (Z v)ᴴ) :=
      (Finset.single_le_sum (f := fun q' => ‖(Z v * (Z v)ᴴ) p q'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun p' => ∑ q', ‖(Z v * (Z v)ᴴ) p' q'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))
    nlinarith [norm_nonneg ((Z v * (Z v)ᴴ) p q)]
  have hγ01_err : ravg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        frobSq (blockTraceless (R (w.1 - w.2.2.1)) (Z01 (ψ w) * (Z01 (ψ w))ᴴ))
      else 0) ≤ 2 * ε + 2 * (r : ℝ) ^ 10 * ν :=
    detection_gamma_bound R hR Z01 hfrobSq_Z01 (fun u v => by ext p j; simp [Z01])
      U01 hU01_unit ψ FTensor F0 hψ_norm hFT_norm hF0_norm hΓ01_eq hε_pos hF0_err
      (pairing_bound_01 hK Φ R hR hν_nonneg hno P (fun w => Z01 (F0 w) * (Z01 (F0 w))ᴴ)
        ⟨fun c0 c1 d0 d1 => Z01 (tbl c0 c1 d0 d1) * (Z01 (tbl c0 c1 d0 d1))ᴴ, fun _ => rfl⟩
        (fun w => (hmat_entry_bd (F0 w) Z01 (hfrobSq_Z01 _) (hF0_norm w)).2)
        (fun w => Z01 (ψ w) * (Z01 (ψ w))ᴴ)
        (fun w h => by rw [hψ_inv w h])
        (fun w => (hmat_entry_bd (ψ w) Z01 (hfrobSq_Z01 _) (hψ_norm w)).1))
  have hγ10_err : ravg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        frobSq (blockTraceless (R (w.1 - w.2.2.1)) (Z10 (ψ w) * (Z10 (ψ w))ᴴ))
      else 0) ≤ 2 * ε + 2 * (r : ℝ) ^ 10 * ν :=
    detection_gamma_bound R hR Z10 hfrobSq_Z10 (fun u v => by ext p j; simp [Z10])
      U10 hU10_unit ψ FTensor F0 hψ_norm hFT_norm hF0_norm hΓ10_eq hε_pos hF0_err
      (pairing_bound_10 hK Φ R hR hν_nonneg hno P (fun w => Z10 (F0 w) * (Z10 (F0 w))ᴴ)
        ⟨fun c0 c1 d0 d1 => Z10 (tbl c0 c1 d0 d1) * (Z10 (tbl c0 c1 d0 d1))ᴴ, fun _ => rfl⟩
        (fun w => (hmat_entry_bd (F0 w) Z10 (hfrobSq_Z10 _) (hF0_norm w)).2)
        (fun w => Z10 (ψ w) * (Z10 (ψ w))ᴴ)
        (fun w h => by rw [hψ_inv w h])
        (fun w => (hmat_entry_bd (ψ w) Z10 (hfrobSq_Z10 _) (hψ_norm w)).1))
  have hcs_sqrt : ∀ (M : G × G × G × G → Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ),
      ravg (fun w => if Q (w.1 - w.2.2.1) then frobSq (M w) else 0) ≤ 2 * ε + 2 * (r : ℝ) ^ 10 * ν →
      ravg (fun w => if Q (w.1 - w.2.2.1) then frobNorm (M w) else 0) ≤
        Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν) := by
    intro M hM
    have hsq := ravg_sq_le_ravg_sq (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then frobNorm (M w) else 0)
    have hsimp : ravg (fun w : G × G × G × G =>
        (if Q (w.1 - w.2.2.1) then frobNorm (M w) else 0) ^ 2) =
        ravg (fun w : G × G × G × G => if Q (w.1 - w.2.2.1) then frobSq (M w) else 0) := by
      congr 1; funext w; split_ifs <;> simp [frobNorm_sq]
    rw [hsimp] at hsq
    have hle : (ravg (fun w : G × G × G × G =>
        if Q (w.1 - w.2.2.1) then frobNorm (M w) else 0)) ^ 2 ≤
        (Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hsq.trans hM
    have hnn : 0 ≤ ravg (fun w : G × G × G × G =>
        if Q (w.1 - w.2.2.1) then frobNorm (M w) else 0) :=
      ravg_nonneg fun w => by split_ifs; exact frobNorm_nonneg _; exact le_refl 0
    nlinarith [Real.sqrt_nonneg (2 * ε + 2 * (r : ℝ) ^ 10 * ν)]
  have hnorm01 := hcs_sqrt _ hγ01_err
  have hnorm10 := hcs_sqrt _ hγ10_err
  have hξ_upper : ravg (fun w : G × G × G × G =>
      if Q (w.1 - w.2.2.1) then
        ∑ p, ‖(liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ ψ w) p‖ ^ 2
      else 0) ≤ 8 * Real.sqrt ((r : ℝ) ^ 3) * Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν) := by
    have hpt : ∀ w : G × G × G × G,
        (if Q (w.1 - w.2.2.1) then
          ∑ p, ‖(liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ ψ w) p‖ ^ 2
        else 0) ≤
        4 * Real.sqrt ((r : ℝ) ^ 3) *
          ((if Q (w.1 - w.2.2.1) then
              frobNorm (blockTraceless (R (w.1 - w.2.2.1)) (Z01 (ψ w) * (Z01 (ψ w))ᴴ))
            else 0) +
           (if Q (w.1 - w.2.2.1) then
              frobNorm (blockTraceless (R (w.1 - w.2.2.1)) (Z10 (ψ w) * (Z10 (ψ w))ᴴ))
            else 0)) := by
      intro w
      by_cases hQw : Q (w.1 - w.2.2.1)
      · rw [ite_eq_left hQw, ite_eq_left hQw, ite_eq_left hQw]
        exact hplane_contra (R (w.1 - w.2.2.1)) (hR _ hQw) (ψ w)
      · rw [ite_eq_right hQw, ite_eq_right hQw, ite_eq_right hQw]; simp
    calc ravg (fun w => if Q (w.1 - w.2.2.1) then
            ∑ p, ‖(liftFirst (α := Fin r × Fin r × Fin r) (R (w.1 - w.2.2.1)) *ᵥ ψ w) p‖ ^ 2
          else 0)
        ≤ 4 * Real.sqrt ((r : ℝ) ^ 3) *
            (ravg (fun w => if Q (w.1 - w.2.2.1) then
              frobNorm (blockTraceless (R (w.1 - w.2.2.1)) (Z01 (ψ w) * (Z01 (ψ w))ᴴ)) else 0) +
             ravg (fun w => if Q (w.1 - w.2.2.1) then
              frobNorm (blockTraceless (R (w.1 - w.2.2.1))
                (Z10 (ψ w) * (Z10 (ψ w))ᴴ)) else 0)) := by
          refine (ravg_mono hpt).trans ?_
          rw [ravg_const_mul, ravg_add]
      _ ≤ 4 * Real.sqrt ((r : ℝ) ^ 3) *
            (Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν) +
             Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν)) :=
          mul_le_mul_of_nonneg_left (add_le_add hnorm01 hnorm10) (by positivity)
      _ = 8 * Real.sqrt ((r : ℝ) ^ 3) * Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν) := by ring
  have hcontra : 8 * Real.sqrt ((r : ℝ) ^ 3) *
      Real.sqrt (2 * ε + 2 * (r : ℝ) ^ 10 * ν) ≤ κ / 64 := by
    have hprod_le : (r : ℝ) ^ 3 * (2 * ε + 2 * (r : ℝ) ^ 10 * ν) ≤ κ ^ 2 / 2 ^ 18 := by
      have hr_le : (r : ℝ) ^ 3 ≤ ((r : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hr_pos.le (by linarith) 3
      have hr10_le : (r : ℝ) ^ 10 ≤ ((r : ℝ) + 1) ^ 12 := by
        have h1 : (r : ℝ) ^ 10 ≤ ((r : ℝ) + 1) ^ 10 := pow_le_pow_left₀ hr_pos.le (by linarith) 10
        have h2 : ((r : ℝ) + 1) ^ 10 ≤ ((r : ℝ) + 1) ^ 12 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hν_le_ε : (r : ℝ) ^ 10 * ν ≤ ε := by
        dsimp only [ν, ε]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (r : ℝ) ^ 10 * κ ^ 2 * (2 ^ 20 * ((r : ℝ) + 1) ^ 3) ≤
            ((r : ℝ) + 1) ^ 12 * κ ^ 2 * (2 ^ 20 * ((r : ℝ) + 1) ^ 3) := by gcongr
        have h2 : ((r : ℝ) + 1) ^ 12 * κ ^ 2 * (2 ^ 20 * ((r : ℝ) + 1) ^ 3) =
            κ ^ 2 * (2 ^ 20 * ((r : ℝ) + 1) ^ 15) := by ring
        linarith
      have h2_le : 2 * ε + 2 * (r : ℝ) ^ 10 * ν ≤ 4 * ε := by linarith
      calc (r : ℝ) ^ 3 * (2 * ε + 2 * (r : ℝ) ^ 10 * ν)
          ≤ ((r : ℝ) + 1) ^ 3 * (4 * ε) :=
            mul_le_mul hr_le h2_le (by positivity) (by positivity)
        _ = κ ^ 2 / 2 ^ 18 := by
            dsimp only [ε]
            have hne : ((r : ℝ) + 1) ^ 3 ≠ 0 := by positivity
            field_simp [hne]; norm_num
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hsq_le : Real.sqrt ((r : ℝ) ^ 3 * (2 * ε + 2 * (r : ℝ) ^ 10 * ν)) ≤ κ / 512 := by
      have h1 := Real.sqrt_le_sqrt hprod_le
      have h2 : Real.sqrt (κ ^ 2 / 2 ^ 18) = κ / 512 := by
        have heq : κ ^ 2 / 2 ^ 18 = (κ / 512) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      linarith
    linarith
  linarith

lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have hneg : frobNorm (-B) = frobNorm B := by
    unfold frobNorm frobSq; congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
  rw [sub_eq_add_neg, ← hneg]
  exact frobNorm_add_le A (-B)

lemma frobSq_mul_unitary_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    frobSq (A * (U : Matrix n n ℂ)) = frobSq A := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, Matrix.conjTranspose_mul]
  congr 1
  have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  calc ((U : Matrix n n ℂ)ᴴ * Aᴴ * (A * (U : Matrix n n ℂ))).trace
      = ((U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * Aᴴ * A)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * (Aᴴ * A)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hU, Matrix.one_mul]

lemma frobSq_mul_unitary_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobSq ((U : Matrix m m ℂ) * A) = frobSq A := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, Matrix.conjTranspose_mul]
  congr 1
  have hU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  calc (Aᴴ * (U : Matrix m m ℂ)ᴴ * ((U : Matrix m m ℂ) * A)).trace
      = (Aᴴ * (((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) * A)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hU, Matrix.one_mul]

lemma frobNorm_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    frobNorm ((U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)ᴴ) = frobNorm X := by
  unfold frobNorm
  congr 1
  have hUstar : (U : Matrix m m ℂ)ᴴ = ((star U : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) := by
    simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose]
  rw [hUstar, frobSq_mul_unitary_right, frobSq_mul_unitary_left]

/-- Paper Lemma 4.1 (Polynomial detection): for any `Q ⊆ G` of measure `≥ q0` and any family `R`
of rank-two projections on `Q`, some Hermitian test field `X ∈ X_K` satisfies
`E_d 1_Q(d) ‖D_{R(d)} V_X(d)‖_F > ν`. -/
lemma separating_detection {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r L : ℕ} (hr : 2 ≤ r) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (m_rank : G → ℕ)
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (cRow cRowTilde : G × G → Fin r → ℂ)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hΦ_cov : ∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
      (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hΦ_inact : ∀ z (l : Fin r), m_rank (z.1 - z.2) ≤ l.val →
      (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        matUnit l l)
    (hΦ_Pact : ∀ z,
      (Φ z : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *
        (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (hc_act : ∀ z (k : Fin r), m_rank (z.1 - z.2) ≤ k.val → cRow z k = 0)
    (hc_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1)
    (hcT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1)
    (hc_step : IsStep L cRowTilde)
    (hc_err : ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2)
    (hσ_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_err : ∀ h, ravg (fun z : G × G =>
      frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
      ζ ^ 2)
    (hactive : ∀ (F : G × G → Fin r → ℂ),
      (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
      (∀ z, Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ
        F z = F z) →
      (∀ h z, F (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
      lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
        ravg (fun w : G × G × G × G =>
          ‖avg (fun h : G =>
            let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
            g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
            star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2))
    (hsamp4 : ∀ (X : G → ((G × G × G × G) × (Fin r × Fin r × Fin r × Fin r)) → ℂ),
      ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
      ∀ {q : ℕ}, 0 < q →
        ∃ s : Fin q → G,
          ravg (fun i =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹)
    (halign : ∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
      (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
      ∃ D : Matrix.unitaryGroup (Fin r) ℂ,
        frobSq ((U : Matrix _ _ ℂ) * Z - Z * (D : Matrix (Fin r) (Fin r) ℂ)) ≤
          Real.sqrt ((r : ℝ) ^ 3) *
            frobNorm ((U : Matrix _ _ ℂ) * (Z * Zᴴ) * (U : Matrix _ _ ℂ)ᴴ - Z * Zᴴ))
    {q0 κ : ℝ} (hq0 : 0 < q0) (hq01 : q0 < 1)
    (hκ : 0 < κ) (hκ_le : κ ≤ (lam ^ 3 * q0 / (2 * (r : ℝ))) ^ 4)
    (hζ_ε : 16 * ζ ≤ κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3))
    (Q : G → Prop) [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hq_mass : q0 ≤ ravg (fun d => if Q d then (1 : ℝ) else 0))
    (hR : ∀ d, Q d → IsRankTwoProj (R d)) :
    let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
    let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
    let q := Nat.ceil (4 / ε ^ 2) + 1
    let K := L ^ (4 * q)
    ∃ X : G × G → Matrix (Fin r) (Fin r) ℂ, IsTestField K X ∧
      ν < ravg (fun d : G => if Q d then frobNorm (tracelessProj (R d) (VField Φ X d)) else 0) := by
  intro ε ν q K
  have hr_pos : 0 < r := by omega
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hK_pos : 0 < K := pow_pos hL (4 * q)
  have happrox := separating_tensor_approx hr_pos cRow cRowTilde σ σ_tilde hζ hε_pos hζ_ε
    hc_norm hcT_norm hc_step hc_err hσ_step hσ_err hsamp4
  have hplane : ∀ (R0 : Matrix (Fin r) (Fin r) ℂ), IsRankTwoProj R0 →
      ∀ (ψ : Fin r × Fin r × Fin r × Fin r → ℂ),
        let ξ : Fin r × Fin r × Fin r × Fin r → ℂ :=
          liftFirst (α := Fin r × Fin r × Fin r) R0 *ᵥ ψ
        let Z01 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
          fun v => Matrix.of fun p j => v (p.1, j, p.2.1, p.2.2)
        let Z10 : (Fin r × Fin r × Fin r × Fin r → ℂ) → Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ :=
          fun v => Matrix.of fun p j => v (p.1, p.2.1, j, p.2.2)
        ∑ p, ‖ξ p‖ ^ 2 ≤
          4 * Real.sqrt ((r : ℝ) ^ 3) *
            (frobNorm (blockTraceless R0 (Z01 ψ * (Z01 ψ)ᴴ)) +
             frobNorm (blockTraceless R0 (Z10 ψ * (Z10 ψ)ᴴ))) := fun R0 hR0 ψ =>
    plane_contradiction_step hR0 (exists_anticommuting_plane_unitaries hR0) halign
      frobNorm_sub_le frobNorm_conj_unitary ψ
  exact separating_detection_core hr hlam hlam1 m_rank Φ σ cRow hΦ_cov hΦ_inact hΦ_Pact
    hc_act hc_norm hactive hq0 hq01 hκ hκ_le hK_pos happrox hplane Q R hq_mass hR

/- ### 5.10 Separating Covariant Field (Paper Corollary 4.4 + Eq. 42) -/

/-- Schwartz-Zippel grid bound for the Hankel discriminant of a separating Hermitian family. -/
lemma sz_grid_bound {r m : ℕ} (hr : 2 ≤ r)
    (F : Fin m → Matrix (Fin r) (Fin r) ℂ) (N : ℕ)
    (hF_herm : ∀ i, (F i).IsHermitian)
    (hsep : ∀ R, IsRankTwoProj R → ∃ i, tracelessProj R (F i) ≠ 0)
    (hN : 0 < N) :
    (Finset.univ.filter fun t : Fin m → Fin N =>
      mingapM (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i) ≤ 0).card ≤
      (r * (r - 1)) * N ^ (m - 1) := by
  obtain ⟨t0, hH0, hinj0⟩ := exists_simple_spectrum_in_span hr F hF_herm hsep
  have hP_ne : hankelPoly F ≠ 0 := by
    intro h0
    have hev := eval_hankelPoly F (fun i => (t0 i : ℂ))
    rw [h0, map_zero] at hev
    have hdet := hankel_det_eq_prod_sq (∑ i : Fin m, (t0 i : ℂ) • F i) hH0
    rw [← hev] at hdet
    have hprod_ne : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
        ((hH0.eigenvalues j : ℂ) - (hH0.eigenvalues i : ℂ))) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
      have hlt : i < j := Finset.mem_Ioi.mp hj
      rw [← Complex.ofReal_sub]
      refine Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun heq => ?_)
      exact (ne_of_gt hlt) (hinj0 heq)
    exact hprod_ne hdet.symm
  have hsub : (Finset.univ.filter fun t : Fin m → Fin N =>
      mingapM (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i) ≤ 0) ⊆
      (Finset.univ.filter fun t : Fin m → Fin N =>
        MvPolynomial.eval (fun i => (((t i).val : ℝ) / (N : ℝ) : ℂ)) (hankelPoly F) = 0) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    let H := ∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i
    have hH : H.IsHermitian := by
      change (∑ i : Fin m, (((t i).val : ℝ) / (N : ℝ) : ℂ) • F i)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, (hF_herm i).eq]
      congr 1
      have hreal : (((t i).val : ℝ) / (N : ℝ) : ℂ) = (((((t i).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.star_def, Complex.conj_ofReal]
    have hnotinj : ¬ Function.Injective hH.eigenvalues := fun hinj =>
      not_lt_of_ge ht (mingapM_pos_of_injective hr hH hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, heq, hne⟩ := hnotinj
    rw [eval_hankelPoly, hankel_det_eq_prod_sq H hH, sq_eq_zero_iff]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.prod_eq_zero (Finset.mem_univ a)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [heq]))
    · exact Finset.prod_eq_zero (Finset.mem_univ b)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [heq]))
  exact (Finset.card_le_card hsub).trans
    (mvPolynomial_card_roots_grid m (hankelPoly F) (r * (r - 1)) N hP_ne
      (totalDegree_hankelPoly_le F) hN)

lemma VField_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (hX : ∀ z, (X z).IsHermitian) (d : G) :
    (VField Φ X d).IsHermitian := by
  change (VField Φ X d)ᴴ = VField Φ X d
  ext i j
  simp only [VField, Matrix.conjTranspose_apply, Matrix.of_apply, avg, star_mul', star_sum]
  have hinv : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [hinv]
  refine congr_arg ((Fintype.card G : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => ?_)
  have hterm : ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
      (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)).IsHermitian := by
    change ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
      (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ))ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hX _).eq,
      Matrix.mul_assoc]
  have := congr_fun (congr_fun hterm.eq i) j
  simpa only [Matrix.conjTranspose_apply] using this

lemma sum_frob_ravg {α : Type*} [Fintype α] {r : ℕ} (f : α → Fin r → Fin r → ℝ) :
    ∑ i : Fin r, ∑ j : Fin r, ravg (fun t : α => f t i j) =
      ravg (fun t : α => ∑ i : Fin r, ∑ j : Fin r, f t i j) := by
  unfold ravg
  simp only [← Finset.mul_sum]
  congr 1
  calc ∑ i : Fin r, ∑ j : Fin r, ∑ t : α, f t i j
      = ∑ i : Fin r, ∑ t : α, ∑ j : Fin r, f t i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t : α, ∑ i : Fin r, ∑ j : Fin r, f t i j := Finset.sum_comm

lemma VField_frobSq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r : ℕ}
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (hX : ∀ z, frobSq (X z) ≤ 1) (d : G) :
    frobSq (VField Φ X d) ≤ 1 := by
  calc frobSq (VField Φ X d)
      ≤ ∑ i : Fin r, ∑ j : Fin r, ravg (fun t : G =>
          ‖((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
            (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) i j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_avg_sq_le _
    _ = ravg (fun t : G => frobSq ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
          (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ))) :=
        sum_frob_ravg (fun t i j => ‖((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (d + t, t) *
          (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) i j‖ ^ 2)
    _ = ravg (fun t : G => frobSq (X (d + t, t))) := by
        congr 1; funext t
        have hUstar : (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ =
            ((star (Φ (d + t, t)) : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
          simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose]
        rw [frobSq_mul_unitary_right, hUstar, frobSq_mul_unitary_left]
    _ ≤ ravg (fun _ : G => (1 : ℝ)) := ravg_mono fun t => hX (d + t, t)
    _ = 1 := ravg_const 1

lemma covariantAvg_eq_conj_VField {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hΦ_cov : ∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
      (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (z : G × G) :
    (Matrix.of fun a b => avg (fun h : G =>
      ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X (z + (h, h)) *
        (σ h z : Matrix (Fin r) (Fin r) ℂ)) a b)) =
    (Φ z : Matrix (Fin r) (Fin r) ℂ) * VField Φ X (z.1 - z.2) *
      (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
  have hσ_eq : ∀ h : G, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
      (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    intro h
    have hU : (Φ z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self (Φ z)
    rw [hΦ_cov h z, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hof_eq : ∀ (M : G → Matrix (Fin r) (Fin r) ℂ),
      (Matrix.of fun a b => avg (fun t : G => M t a b)) =
        ((Fintype.card G : ℂ)⁻¹) • ∑ t : G, M t := fun M => by
    ext a b; simp [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, avg]
  rw [hof_eq, VField, hof_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  rw [← Fintype.sum_equiv (Equiv.addLeft (-z.2)) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.coe_addLeft]
  have hzh : z + (-z.2 + t, -z.2 + t) = (z.1 - z.2 + t, t) := by
    ext <;> simp [sub_eq_add_neg, add_assoc]
  rw [hσ_eq (-z.2 + t), hzh, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Paper Eq. (42): single-accuracy Hermitian contraction step approximation to `A_star = Π X_comb`
with step complexity `L_A = (L * (K^3 * (2*M_e + 1)^2)^m)^q_e` independent of `|G|`. -/
lemma eq42_step_approx {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {r L K m : ℕ} (hr : 0 < r) (hm : 1 ≤ m)
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    {ζ e : ℝ} (hζ : 0 < ζ) (he : 0 < e) (hζ_e : 16 * ζ ≤ e)
    (hσ_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_err : ∀ h, ravg (fun z : G × G =>
      frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
      ζ ^ 2)
    (X_sel : Fin m → G × G → Matrix (Fin r) (Fin r) ℂ)
    (hX_test : ∀ i, IsTestField K (X_sel i))
    (c : Fin m → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i ≤ 1)
    (roundDisk : ℕ → ℂ → ℂ) (roundDiskIdx : (M : ℕ) → ℂ → Fin ((2 * M + 1) * (2 * M + 1)))
    (h_rd_val : ∀ M, ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z,
      roundDisk M z = f (roundDiskIdx M z))
    (h_rd_le : ∀ M z, ‖roundDisk M z‖ ≤ 1)
    (h_rd_err : ∀ M, 0 < M → ∀ z, ‖z‖ ≤ 1 → ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ))
    (hsamp_mat : ∀ (X : G → ((G × G) × (Fin r × Fin r)) → ℂ),
      ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
      ∀ {q : ℕ}, 0 < q →
        ∃ s : Fin q → G,
          ravg (fun i =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) :
    let X_comb : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
      ∑ i : Fin m, (c i : ℂ) • X_sel i z
    let A_star : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
      Matrix.of fun a b => avg (fun h : G =>
        ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X_comb (z + (h, h)) *
          (σ h z : Matrix (Fin r) (Fin r) ℂ)) a b)
    let M_e := Nat.ceil (8 / (e / 8)) + 1
    let L_Xe := (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ m
    let q_e := Nat.ceil (16 / e ^ 2) + 1
    let L_A := (L * L_Xe) ^ q_e
    ∃ A_approx : G × G → Matrix (Fin r) (Fin r) ℂ,
      IsStep L_A A_approx ∧
      (∀ z, (A_approx z).IsHermitian) ∧
      (∀ z, frobSq (A_approx z) ≤ 1) ∧
      ravg (fun z : G × G => frobSq (A_approx z - A_star z)) ≤ e ^ 2 := by
  intro X_comb A_star M_e L_Xe q_e L_A
  have _ := hm
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hXe_exists : ∀ i : Fin m,
      ∃ Xe : G × G → Matrix (Fin r) (Fin r) ℂ,
        IsStep (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) Xe ∧
        (∀ z, (Xe z).IsHermitian) ∧
        (∀ z, frobSq (Xe z) ≤ 1) ∧
        (∀ z, frobSq (Xe z - X_sel i z) ≤ (e / 8) ^ 2) := fun i =>
    testField_step_approx (hX_test i) (by positivity : 0 < e / 8)
      roundDisk roundDiskIdx h_rd_val h_rd_le h_rd_err
  choose Xe hXe_step hXe_herm hXe_frob hXe_err using hXe_exists
  let X_e : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => ∑ i : Fin m, (c i : ℂ) • Xe i z
  have hXe_comb_step : IsStep L_Xe X_e := by
    have hpi := isStep_pi hXe_step
    have hcard : (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ Fintype.card (Fin m) = L_Xe := by
      simp [L_Xe]
    rw [hcard] at hpi
    exact isStep_map hpi (fun f => ∑ i : Fin m, (c i : ℂ) • f i)
  have hfrob_lin_le : ∀ (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (B : ℝ),
      0 ≤ B → (∀ i, frobNorm (A i) ≤ B) →
      frobNorm (∑ i : Fin m, (c i : ℂ) • A i) ≤ B := by
    intro A B hB hA
    have hsum_tri : ∀ s : Finset (Fin m),
        frobNorm (∑ i ∈ s, (c i : ℂ) • A i) ≤ ∑ i ∈ s, c i * frobNorm (A i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [frobNorm, frobSq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := frobNorm_add_le ((c a : ℂ) • A a) (∑ i ∈ s, (c i : ℂ) • A i)
        rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_nn a)] at h1
        linarith
    calc frobNorm (∑ i : Fin m, (c i : ℂ) • A i)
        ≤ ∑ i : Fin m, c i * frobNorm (A i) := hsum_tri Finset.univ
      _ ≤ ∑ i : Fin m, c i * B := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hA i) (hc_nn i)
      _ = (∑ i : Fin m, c i) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hc_sum hB
      _ = B := one_mul B
  have hXc_frob : ∀ z, frobSq (X_comb z) ≤ 1 := fun z => by
    have h1 : frobNorm (X_comb z) ≤ 1 := hfrob_lin_le (fun i => X_sel i z) 1 zero_le_one fun i => by
      have hle := isTestField_frobSq_le_one (hX_test i) z
      simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hle
    rw [← frobNorm_sq]; nlinarith [frobNorm_nonneg (X_comb z)]
  have hXe_frob_comb : ∀ z, frobSq (X_e z) ≤ 1 := fun z => by
    have h1 : frobNorm (X_e z) ≤ 1 := hfrob_lin_le (fun i => Xe i z) 1 zero_le_one fun i => by
      simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt (hXe_frob i z)
    rw [← frobNorm_sq]; nlinarith [frobNorm_nonneg (X_e z)]
  have hXe_diff_norm : ∀ z, frobNorm (X_e z - X_comb z) ≤ e / 8 := fun z => by
    have hsub : X_e z - X_comb z = ∑ i : Fin m, (c i : ℂ) • (Xe i z - X_sel i z) := by
      dsimp only [X_e, X_comb]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_sub]
    rw [hsub]
    exact hfrob_lin_le (fun i => Xe i z - X_sel i z) (e / 8) (by positivity) fun i => by
      have h1 := Real.sqrt_le_sqrt (hXe_err i z)
      rwa [Real.sqrt_sq (by positivity)] at h1
  have hXe_herm_comb : ∀ z, (X_e z).IsHermitian := fun z => by
    change (∑ i : Fin m, (c i : ℂ) • Xe i z)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hXe_herm i z).eq]
  let T_true : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z =>
    (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X_comb (z + (h, h)) * (σ h z : Matrix (Fin r) (Fin r) ℂ)
  let T_tilde : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z =>
    (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X_e (z + (h, h)) *
      (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)
  have hTT_frob : ∀ h z, frobSq (T_tilde h z) ≤ 1 := fun h z => by
    dsimp only [T_tilde]
    have hUstar : (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ =
        ((star (σ_tilde h z) : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
      simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose]
    rw [frobSq_mul_unitary_right, hUstar, frobSq_mul_unitary_left]
    exact hXe_frob_comb (z + (h, h))
  have hTT_herm : ∀ h z, (T_tilde h z).IsHermitian := fun h z => by
    change ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X_e (z + (h, h)) *
      (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ))ᴴ = _
    dsimp only [T_tilde]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hXe_herm_comb _).eq, Matrix.mul_assoc]
  have hT_err : ∀ h : G,
      ravg (fun z : G × G => frobSq (T_tilde h z - T_true h z)) ≤ e ^ 2 / 16 := by
    intro h
    have hpt : ∀ z : G × G,
        frobSq (T_tilde h z - T_true h z) ≤
        8 * frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) +
        2 * (e / 8) ^ 2 := by
      intro z
      let U := (σ h z : Matrix (Fin r) (Fin r) ℂ)
      let Ut := (σ_tilde h z : Matrix (Fin r) (Fin r) ℂ)
      let X0 := X_comb (z + (h, h))
      let Xe0 := X_e (z + (h, h))
      have htele : T_tilde h z - T_true h z =
          (Ut - U)ᴴ * Xe0 * Ut + Uᴴ * (Xe0 - X0) * Ut + Uᴴ * X0 * (Ut - U) := by
        dsimp only [T_tilde, T_true, U, Ut, X0, Xe0]
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_sub]
        abel
      have h1 : frobNorm ((Ut - U)ᴴ * Xe0 * Ut) ≤ frobNorm (Ut - U) := by
        have hU : frobNorm ((Ut - U)ᴴ * Xe0 * Ut) = frobNorm ((Ut - U)ᴴ * Xe0) := by
          unfold frobNorm; rw [frobSq_mul_unitary_right]
        rw [hU]
        have hmul := frobNorm_mul_le (Ut - U)ᴴ Xe0
        rw [frobNorm_conjTranspose] at hmul
        have hX1 : frobNorm Xe0 ≤ 1 := by
          simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt (hXe_frob_comb (z + (h, h)))
        nlinarith [frobNorm_nonneg (Ut - U)]
      have h2 : frobNorm (Uᴴ * (Xe0 - X0) * Ut) ≤ e / 8 := by
        have hUstar : Uᴴ = ((star (σ h z) : Matrix.unitaryGroup (Fin r) ℂ) : Matrix _ _ ℂ) := by
          simp only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose]
        have heq : frobNorm (Uᴴ * (Xe0 - X0) * Ut) = frobNorm (Xe0 - X0) := by
          unfold frobNorm; rw [frobSq_mul_unitary_right, hUstar, frobSq_mul_unitary_left]
        rw [heq]; exact hXe_diff_norm (z + (h, h))
      have h3 : frobNorm (Uᴴ * X0 * (Ut - U)) ≤ frobNorm (Ut - U) := by
        have hUstar : Uᴴ = ((star (σ h z) : Matrix.unitaryGroup (Fin r) ℂ) : Matrix _ _ ℂ) := by
          simp only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose]
        have heq : frobNorm (Uᴴ * X0 * (Ut - U)) = frobNorm (X0 * (Ut - U)) := by
          unfold frobNorm; rw [Matrix.mul_assoc, hUstar, frobSq_mul_unitary_left]
        rw [heq]
        have hmul := frobNorm_mul_le X0 (Ut - U)
        have hX1 : frobNorm X0 ≤ 1 := by
          simpa only [frobNorm, Real.sqrt_one] using Real.sqrt_le_sqrt (hXc_frob (z + (h, h)))
        nlinarith [frobNorm_nonneg (Ut - U)]
      have hnorm_le : frobNorm (T_tilde h z - T_true h z) ≤ 2 * frobNorm (Ut - U) + e / 8 := by
        rw [htele]
        have ha := frobNorm_add_le ((Ut - U)ᴴ * Xe0 * Ut + Uᴴ * (Xe0 - X0) * Ut)
          (Uᴴ * X0 * (Ut - U))
        have hb := frobNorm_add_le ((Ut - U)ᴴ * Xe0 * Ut) (Uᴴ * (Xe0 - X0) * Ut)
        linarith
      rw [← frobNorm_sq (T_tilde h z - T_true h z), ← frobNorm_sq (Ut - U)]
      nlinarith [frobNorm_nonneg (T_tilde h z - T_true h z), frobNorm_nonneg (Ut - U),
        sq_nonneg (2 * frobNorm (Ut - U) - e / 8)]
    calc ravg (fun z : G × G => frobSq (T_tilde h z - T_true h z))
        ≤ 8 * ravg (fun z : G × G =>
            frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
              (σ h z : Matrix (Fin r) (Fin r) ℂ))) +
          2 * (e / 8) ^ 2 := by
          refine (ravg_mono hpt).trans ?_
          rw [ravg_add, ravg_const_mul, ravg_const]
      _ ≤ 8 * ζ ^ 2 + 2 * (e / 8) ^ 2 := by linarith [hσ_err h]
      _ ≤ e ^ 2 / 16 := by nlinarith
  let A_tilde : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    Matrix.of fun a b => avg (fun h : G => T_tilde h z a b)
  have hAt_err : ravg (fun z : G × G => frobSq (A_tilde z - A_star z)) ≤ e ^ 2 / 16 := by
    have hpt : ∀ z : G × G, frobSq (A_tilde z - A_star z) ≤
        ravg (fun h : G => frobSq (T_tilde h z - T_true h z)) := by
      intro z
      have h1 : frobSq (A_tilde z - A_star z) ≤
          ∑ a : Fin r, ∑ b : Fin r, ravg (fun h : G => ‖T_tilde h z a b - T_true h z a b‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hsub : (A_tilde z - A_star z) a b =
            avg (fun h : G => T_tilde h z a b - T_true h z a b) := by
          simp only [Matrix.sub_apply, A_tilde, A_star, Matrix.of_apply, avg, ← mul_sub,
            ← Finset.sum_sub_distrib]
          rfl
        rw [hsub]; exact norm_avg_sq_le _
      refine h1.trans (le_of_eq ?_)
      exact sum_frob_ravg (fun h a b => ‖(T_tilde h z - T_true h z) a b‖ ^ 2)
    calc ravg (fun z : G × G => frobSq (A_tilde z - A_star z))
        ≤ ravg (fun z : G × G => ravg (fun h : G => frobSq (T_tilde h z - T_true h z))) :=
          ravg_mono hpt
      _ = ravg (fun h : G => ravg (fun z : G × G => frobSq (T_tilde h z - T_true h z))) :=
          ravg_comm _
      _ ≤ ravg (fun _ : G => e ^ 2 / 16) := ravg_mono hT_err
      _ = e ^ 2 / 16 := ravg_const _
  have hqe_pos : 0 < q_e := Nat.succ_pos _
  let Tvec : G → (G × G) → (Fin r × Fin r) → ℂ := fun h z p => T_tilde h z p.1 p.2
  have hTvec_norm : ∀ h z, ∑ p : Fin r × Fin r, ‖Tvec h z p‖ ^ 2 ≤ 1 := fun h z => by
    simpa only [Tvec, frobSq, Fintype.sum_prod_type] using hTT_frob h z
  obtain ⟨s, hsamp_err⟩ := hilbert_sample_vec Tvec hTvec_norm hqe_pos hsamp_mat
  let A_approx : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    ((q_e : ℂ)⁻¹) • ∑ j : Fin q_e, T_tilde (s j) z
  have hA_step : IsStep L_A A_approx := by
    have hTj_step : ∀ j : Fin q_e, IsStep (L * L_Xe) (T_tilde (s j)) := fun j => by
      have h1 : IsStep L_Xe (fun z : G × G => X_e (z + (s j, s j))) :=
        isStep_translate hXe_comb_step (s j)
      have h2 := isStep_pair (hσ_step (s j)) h1
      exact isStep_map h2 fun p =>
        (p.1 : Matrix (Fin r) (Fin r) ℂ)ᴴ * p.2 * (p.1 : Matrix (Fin r) (Fin r) ℂ)
    have hpi := isStep_pi hTj_step
    have hcard : (L * L_Xe) ^ Fintype.card (Fin q_e) = L_A := by simp [L_A]
    rw [hcard] at hpi
    exact isStep_map hpi (fun f => ((q_e : ℂ)⁻¹) • ∑ j : Fin q_e, f j)
  have hA_herm : ∀ z, (A_approx z).IsHermitian := fun z => by
    change (((q_e : ℂ)⁻¹) • ∑ j : Fin q_e, T_tilde (s j) z)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hinv : star ((q_e : ℂ)⁻¹) = (q_e : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hinv]
    congr 1; exact Finset.sum_congr rfl fun j _ => (hTT_herm (s j) z).eq
  have hA_frob : ∀ z, frobSq (A_approx z) ≤ 1 := fun z => by
    have hpt : ∀ a b : Fin r,
        ‖A_approx z a b‖ ^ 2 ≤ ravg (fun j : Fin q_e => ‖T_tilde (s j) z a b‖ ^ 2) := by
      intro a b
      have heq : A_approx z a b = avg (fun j : Fin q_e => T_tilde (s j) z a b) := by
        simp only [A_approx, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, avg,
          Fintype.card_fin]
      rw [heq]; exact norm_avg_sq_le _
    calc frobSq (A_approx z)
        ≤ ∑ a : Fin r, ∑ b : Fin r, ravg (fun j : Fin q_e => ‖T_tilde (s j) z a b‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = ravg (fun j : Fin q_e => frobSq (T_tilde (s j) z)) :=
          sum_frob_ravg (fun j a b => ‖T_tilde (s j) z a b‖ ^ 2)
      _ ≤ ravg (fun _ : Fin q_e => (1 : ℝ)) := ravg_mono fun j => hTT_frob (s j) z
      _ = 1 := ravg_const 1
  have hA_err : ravg (fun z : G × G => frobSq (A_approx z - A_star z)) ≤ e ^ 2 := by
    have hsamp_frob : ravg (fun z : G × G => frobSq (A_approx z - A_tilde z)) ≤ (q_e : ℝ)⁻¹ := by
      refine (le_of_eq ?_).trans hsamp_err
      congr 1; funext z
      unfold frobSq
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.sub_apply, A_approx, A_tilde, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, Tvec]
    have htri : ∀ z : G × G, frobSq (A_approx z - A_star z) ≤
        2 * frobSq (A_approx z - A_tilde z) + 2 * frobSq (A_tilde z - A_star z) := fun z => by
      have h1 : frobNorm (A_approx z - A_star z) ≤
          frobNorm (A_approx z - A_tilde z) + frobNorm (A_tilde z - A_star z) := by
        have heq : A_approx z - A_star z = (A_approx z - A_tilde z) + (A_tilde z - A_star z) := by
          abel
        rw [heq]; exact frobNorm_add_le _ _
      rw [← frobNorm_sq, ← frobNorm_sq, ← frobNorm_sq]
      nlinarith [frobNorm_nonneg (A_approx z - A_star z), frobNorm_nonneg (A_approx z - A_tilde z),
        frobNorm_nonneg (A_tilde z - A_star z),
        sq_nonneg (frobNorm (A_approx z - A_tilde z) - frobNorm (A_tilde z - A_star z))]
    have hqe_inv : (q_e : ℝ)⁻¹ ≤ e ^ 2 / 16 := by
      have hge : 16 / e ^ 2 ≤ (q_e : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [q_e]; push_cast; linarith)
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hqe_pos) (by positivity)]
      have heq : (e ^ 2 / 16)⁻¹ = 16 / e ^ 2 := by field_simp [he.ne']
      linarith
    calc ravg (fun z : G × G => frobSq (A_approx z - A_star z))
        ≤ 2 * ravg (fun z : G × G => frobSq (A_approx z - A_tilde z)) +
          2 * ravg (fun z : G × G => frobSq (A_tilde z - A_star z)) := by
          refine (ravg_mono htri).trans ?_
          rw [ravg_add, ravg_const_mul, ravg_const_mul]
      _ ≤ 2 * (q_e : ℝ)⁻¹ + 2 * (e ^ 2 / 16) := by linarith [hsamp_frob, hAt_err]
      _ ≤ e ^ 2 := by have he2 : 0 < e ^ 2 := sq_pos_of_pos he; linarith
  exact ⟨A_approx, hA_step, hA_herm, hA_frob, hA_err⟩

/-- Paper Corollary 4.4 + Eq. (42): constructs a Hermitian contraction covariant field `A_star`
with uniform spectral gap `γ > 0` (depending only on `r, κ, η`, independent of `G`) on all but an
`η`-fraction of `G × G`, together with a single-accuracy Hermitian contraction step approximant
`A_approx` with step complexity `L_A` independent of `|G|`. -/
lemma separating_covariant_field.{u} {r : ℕ} (hr : 2 ≤ r)
    {η κ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hweyl_frob : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (Fin r))),
      |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ frobNorm (A - B)) :
    let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
    let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
    let m_max := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
        {L : ℕ}, 0 < L →
        ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
        κ ≤ (lam ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4 →
        ∀ (m_rank : G → ℕ)
        (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
        (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
        (cRow cRowTilde : G × G → Fin r → ℂ)
        {ζ e : ℝ}, 0 < ζ → 0 < e → 16 * ζ ≤ ε → 16 * ζ ≤ e →
        (∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
          (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ)) →
        (∀ z (l : Fin r), m_rank (z.1 - z.2) ≤ l.val →
          (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
            matUnit l l) →
        (∀ z,
          (Φ z : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) =
          Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *
            (Φ z : Matrix (Fin r) (Fin r) ℂ)) →
        (∀ z (k : Fin r), m_rank (z.1 - z.2) ≤ k.val → cRow z k = 0) →
        (∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1) →
        (∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1) →
        IsStep L cRowTilde →
        ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 →
        (∀ h, IsStep L (σ_tilde h)) →
        (∀ h, ravg (fun z : G × G =>
          frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
          ζ ^ 2) →
        (∀ (F : G × G → Fin r → ℂ),
          (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
          (∀ z, Matrix.diagonal (fun k : Fin r =>
            if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ
            F z = F z) →
          (∀ h z, F (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
          lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
            ravg (fun w : G × G × G × G =>
              ‖avg (fun h : G =>
                let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
                g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
                star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2)) →
        (∀ (X : G → ((G × G × G × G) × (Fin r × Fin r × Fin r × Fin r)) → ℂ),
          ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
          ∀ {q : ℕ}, 0 < q →
            ∃ s : Fin q → G,
              ravg (fun i =>
                ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) →
        (∀ (X : G → ((G × G) × (Fin r × Fin r)) → ℂ),
          ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
          ∀ {q : ℕ}, 0 < q →
            ∃ s : Fin q → G,
              ravg (fun i =>
                ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) →
        (∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
          (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
          ∃ D : Matrix.unitaryGroup (Fin r) ℂ,
            frobSq ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z -
                Z * (D : Matrix (Fin r) (Fin r) ℂ)) ≤
              Real.sqrt ((r : ℝ) ^ 3) *
                frobNorm ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) *
                  (Z * Zᴴ) * (U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)ᴴ -
                  Z * Zᴴ)) →
        ∀ (roundDisk : ℕ → ℂ → ℂ) (roundDiskIdx : (M : ℕ) → ℂ → Fin ((2 * M + 1) * (2 * M + 1))),
        (∀ M, ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z,
          roundDisk M z = f (roundDiskIdx M z)) →
        (∀ M z, ‖roundDisk M z‖ ≤ 1) →
        (∀ M, 0 < M → ∀ z, ‖z‖ ≤ 1 → ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ)) →
        let q_det := Nat.ceil (4 / ε ^ 2) + 1
        let K := L ^ (4 * q_det)
        let M_e := Nat.ceil (8 / (e / 8)) + 1
        let L_Xe := (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ m_max
        let q_e := Nat.ceil (16 / e ^ 2) + 1
        let L_A := (L * L_Xe) ^ q_e
        ∃ (A_star A_approx : G × G → Matrix (Fin r) (Fin r) ℂ),
          (∀ z, (A_star z).IsHermitian) ∧
          (∀ z, frobSq (A_star z) ≤ 1) ∧
          (∀ h z, A_star (z + (h, h)) =
            (σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
              (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ) ∧
          ravg (fun z : G × G =>
            @ite ℝ (mingapM (A_star z) ≤ γ) (Classical.propDecidable _) 1 0) < η ∧
          IsStep L_A A_approx ∧
          (∀ z, (A_approx z).IsHermitian) ∧
          (∀ z, frobSq (A_approx z) ≤ 1) ∧
          ravg (fun z : G × G => frobSq (A_approx z - A_star z)) ≤ e ^ 2 := by
  intro ε ν m_max
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hν1 : ν ≤ 1 := by
    dsimp only [ν]
    rw [div_le_one (by positivity)]
    have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hrp : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 15 := one_le_pow₀ hr1
    nlinarith
  have hm_pos : 1 ≤ m_max := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨N, γ0, hN_pos, hγ0_pos, hgrid⟩ :=
    exists_uniform_grid_gap hr hm_pos hν_pos hη hweyl_frob (sz_grid_bound hr)
  refine ⟨γ0 / (m_max : ℝ), by positivity, ?_⟩
  intro G _ _ _ _ L hL lam hlam hlam1 hκ_le m_rank Φ σ σ_tilde cRow cRowTilde ζ e hζ he hζ_ε hζ_e
    hΦ_cov hΦ_inact hΦ_Pact hc_act hc_norm hcT_norm hc_step hc_err hσ_step hσ_err hactive
    hsamp4 hsamp_mat halign roundDisk roundDiskIdx h_rd_val h_rd_le h_rd_err
    q_det K M_e L_Xe q_e L_A
  have hK_pos : 0 < K := pow_pos hL (4 * q_det)
  have hK3_pos : 0 < K ^ 3 := pow_pos hK_pos 3
  let α := { X : G × G → Matrix (Fin r) (Fin r) ℂ // IsTestField K X }
  have hα_ne : Nonempty α := by
    let l0 : Fin r := ⟨0, by omega⟩
    refine ⟨⟨fun _ => matUnit l0 l0, ?_⟩⟩
    refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, l0, l0, false,
      ⟨fun _ => ⟨0, hK3_pos⟩, fun _ => ⟨0, hK3_pos⟩, fun _ _ => 1, fun _ _ => rfl⟩,
      fun _ => by simp, fun _ => by simp, fun _ => by simp, fun a b => ?_⟩
    simp only [mul_one, one_smul, Bool.false_eq_true, ↓reduceIte]
    have hEh : (matUnit l0 l0)ᴴ = matUnit l0 l0 := by
      ext i j; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
      by_cases h : j = l0 ∧ i = l0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (i = l0 ∧ j = l0) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
        simp [h, h2]
    rw [hEh]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  let V : α → G → Matrix (Fin r) (Fin r) ℂ := fun X d => VField Φ X.val d
  have hV_frob : ∀ X d, frobSq (V X d) ≤ 1 := fun X d =>
    VField_frobSq_le_one Φ X.val (isTestField_frobSq_le_one X.prop) d
  have hdetect : ∀ (Q : G → Prop) [DecidablePred Q] (R : G → Matrix (Fin r) (Fin r) ℂ),
      η / 2 ≤ ravg (fun d => if Q d then (1 : ℝ) else 0) →
      (∀ d, Q d → IsRankTwoProj (R d)) →
      ∃ a : α, ν < ravg (fun d => if Q d then frobNorm (tracelessProj (R d) (V a d)) else 0) := by
    intro Q _ R hQ_mass hR
    obtain ⟨X, hX_test, hX_gt⟩ := separating_detection hr hL hlam hlam1 m_rank Φ σ σ_tilde
      cRow cRowTilde hζ hΦ_cov hΦ_inact hΦ_Pact hc_act hc_norm hcT_norm hc_step hc_err hσ_step
      hσ_err hactive hsamp4 halign (by linarith : 0 < η / 2) (by linarith : η / 2 < 1) hκ hκ_le
      hζ_ε Q R hQ_mass hR
    exact ⟨⟨X, hX_test⟩, hX_gt⟩
  obtain ⟨X_sel, hBad_lt⟩ := covariance_selection V hV_frob (by linarith : 0 < η / 2) hν_pos hν1
    hdetect (fun T hT hT_psd {t} ht ht1 v hv =>
      sherman_morrison_potential_step hT hT_psd ht ht1 v hv)
  classical
  let Bad : G → Prop := fun d =>
    ∃ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R ∧
      ∑ i : Fin m_max, frobSq (tracelessProj R (V (X_sel i) d)) ≤ ν ^ 2
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hgrid_avg : ravg (fun t : Fin m_max → Fin N =>
      ravg (fun d : G =>
        if ¬ Bad d ∧ mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
        then (1 : ℝ) else 0)) ≤ η / 4 := by
    rw [ravg_comm]
    have hpt_d : ∀ d : G,
        ravg (fun t : Fin m_max → Fin N =>
          if ¬ Bad d ∧
            mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
          then (1 : ℝ) else 0) ≤ η / 4 := by
      intro d
      by_cases hB : Bad d
      · have h0 : ∀ t : Fin m_max → Fin N,
            (if ¬ Bad d ∧
              mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
              then (1 : ℝ) else 0) = 0 := fun t => by simp [hB]
        simp_rw [h0]; rw [ravg_const]; positivity
      · have hsep_d : ∀ R : Matrix (Fin r) (Fin r) ℂ, IsRankTwoProj R →
            ν ^ 2 ≤ ∑ i : Fin m_max, frobSq (tracelessProj R (V (X_sel i) d)) := by
          intro R hR
          by_contra hlt; push Not at hlt
          exact hB ⟨R, hR, hlt.le⟩
        have hg := hgrid (fun i => V (X_sel i) d)
          (fun i => VField_isHermitian Φ (X_sel i).val (isTestField_isHermitian (X_sel i).prop) d)
          (fun i => hV_frob (X_sel i) d) hsep_d
        have hrew : (fun t : Fin m_max → Fin N =>
            if ¬ Bad d ∧
              mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
            then (1 : ℝ) else 0) =
            (fun t : Fin m_max → Fin N =>
              if mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
              then (1 : ℝ) else 0) := by
          funext t; simp [hB]
        rw [hrew]; exact hg
    exact (ravg_mono hpt_d).trans (le_of_eq (ravg_const _))
  have ht0_exists : ∃ t0 : Fin m_max → Fin N,
      ravg (fun d : G =>
        if ¬ Bad d ∧
          mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
        then (1 : ℝ) else 0) ≤ η / 4 := by
    by_contra hall; push Not at hall
    have hgt : η / 4 < ravg (fun t : Fin m_max → Fin N =>
        ravg (fun d : G =>
          if ¬ Bad d ∧
            mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
          then (1 : ℝ) else 0)) := by
      unfold ravg
      have hcard : (0 : ℝ) < (Fintype.card (Fin m_max → Fin N) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hsum : ∑ _t : Fin m_max → Fin N, (η / 4) <
          ∑ t : Fin m_max → Fin N, ravg (fun d : G =>
            if ¬ Bad d ∧
              mingapM (∑ i : Fin m_max, (((t i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
            then (1 : ℝ) else 0) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hall t
      have hmul := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmul
      rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at hmul
      exact hmul
    linarith
  obtain ⟨t0, ht0_le⟩ := ht0_exists
  let c : Fin m_max → ℝ := fun i => ((t0 i).val : ℝ) / ((m_max : ℝ) * (N : ℝ))
  have hc_nn : ∀ i, 0 ≤ c i := fun i => by dsimp only [c]; positivity
  have hc_sum : ∑ i : Fin m_max, c i ≤ 1 := by
    have hle : ∀ i : Fin m_max, c i ≤ (m_max : ℝ)⁻¹ := fun i => by
      dsimp only [c]
      have hti : ((t0 i).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (t0 i).isLt.le
      rw [div_le_iff₀ (by positivity)]
      have h1 : (m_max : ℝ)⁻¹ * ((m_max : ℝ) * (N : ℝ)) = (N : ℝ) := by
        have hm0 : (m_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0]
      linarith
    calc ∑ i : Fin m_max, c i
        ≤ ∑ _i : Fin m_max, (m_max : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := by
          have hm0 : (m_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [Finset.sum_const, nsmul_eq_mul, hm0]
  let X_comb : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    ∑ i : Fin m_max, (c i : ℂ) • (X_sel i).val z
  let A_star : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    Matrix.of fun a b => avg (fun h : G =>
      ((σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * X_comb (z + (h, h)) *
        (σ h z : Matrix (Fin r) (Fin r) ℂ)) a b)
  have hA_conj : ∀ z, A_star z =
      (Φ z : Matrix (Fin r) (Fin r) ℂ) * VField Φ X_comb (z.1 - z.2) *
        (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ := fun z =>
    covariantAvg_eq_conj_VField Φ σ hΦ_cov X_comb z
  have hXc_herm : ∀ z, (X_comb z).IsHermitian := fun z => by
    change (∑ i : Fin m_max, (c i : ℂ) • (X_sel i).val z)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isTestField_isHermitian (X_sel i).prop z).eq]
  have hXc_frob : ∀ z, frobSq (X_comb z) ≤ 1 := fun z => by
    have htri : ∀ s : Finset (Fin m_max),
        frobNorm (∑ i ∈ s, (c i : ℂ) • (X_sel i).val z) ≤ ∑ i ∈ s, c i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [frobNorm, frobSq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := frobNorm_add_le ((c a : ℂ) • (X_sel a).val z)
          (∑ i ∈ s, (c i : ℂ) • (X_sel i).val z)
        rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_nn a)] at h1
        have h2 : frobNorm ((X_sel a).val z) ≤ 1 := by
          simpa only [frobNorm, Real.sqrt_one] using
            Real.sqrt_le_sqrt (isTestField_frobSq_le_one (X_sel a).prop z)
        nlinarith [hc_nn a]
    have h1 : frobNorm (X_comb z) ≤ 1 := (htri Finset.univ).trans hc_sum
    rw [← frobNorm_sq]; nlinarith [frobNorm_nonneg (X_comb z)]
  have hA_herm : ∀ z, (A_star z).IsHermitian := fun z => by
    rw [hA_conj z]
    change ((Φ z : Matrix (Fin r) (Fin r) ℂ) * VField Φ X_comb (z.1 - z.2) *
      (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (VField_isHermitian Φ X_comb hXc_herm (z.1 - z.2)).eq, Matrix.mul_assoc]
  have hA_frob : ∀ z, frobSq (A_star z) ≤ 1 := fun z => by
    rw [hA_conj z]
    have hUstar : (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ =
        ((star (Φ z) : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
      simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose]
    rw [hUstar, frobSq_mul_unitary_right, frobSq_mul_unitary_left]
    exact VField_frobSq_le_one Φ X_comb hXc_frob (z.1 - z.2)
  have hA_cov : ∀ h z, A_star (z + (h, h)) =
      (σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
        (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ := fun h z => by
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add]; abel
    rw [hA_conj (z + (h, h)), hA_conj z, hd, hΦ_cov h z, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hV_comb : ∀ d : G, VField Φ X_comb d =
      (((m_max : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d := by
    intro d; ext a b
    simp only [VField, X_comb, V, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, avg]
    have hpt : ∀ t : G,
        ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (∑ i : Fin m_max, (c i : ℂ) • (X_sel i).val (d + t, t)) *
          (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) a b =
        ∑ i : Fin m_max, (c i : ℂ) *
          ((Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)ᴴ * (X_sel i).val (d + t, t) *
            (Φ (d + t, t) : Matrix (Fin r) (Fin r) ℂ)) a b := fun t => by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    have hc_eq : (c i : ℂ) = (((m_max : ℝ)⁻¹ : ℝ) : ℂ) * (((t0 i).val : ℝ) / (N : ℝ) : ℂ) := by
      dsimp only [c]; push_cast; ring
    rw [hc_eq]; ring
  have hgap_lt : ravg (fun z : G × G =>
      if mingapM (A_star z) ≤ γ0 / (m_max : ℝ) then (1 : ℝ) else 0) < η := by
    let e_dy : G × G ≃ G × G :=
      { toFun := fun dy => (dy.1 + dy.2, dy.2)
        invFun := fun xy => (xy.1 - xy.2, xy.2)
        left_inv := fun ⟨d, y⟩ => by ext <;> simp
        right_inv := fun ⟨x, y⟩ => by ext <;> simp }
    rw [← ravg_equiv e_dy, ravg_prod]
    have hinner : ∀ d : G,
        ravg (fun y : G =>
          if mingapM (A_star (d + y, y)) ≤ γ0 / (m_max : ℝ) then (1 : ℝ) else 0) =
        if mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
        then (1 : ℝ) else 0 := by
      intro d
      have hpt : ∀ y : G,
          mingapM (A_star (d + y, y)) =
          (m_max : ℝ)⁻¹ *
            mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) := by
        intro y
        rw [hA_conj (d + y, y), add_sub_cancel_right,
          mingapM_conj_unitary hr (VField_isHermitian Φ X_comb hXc_herm d), hV_comb d]
        have hsum_herm : (∑ i : Fin m_max,
            (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d).IsHermitian := by
          change (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d)ᴴ = _
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_smul,
            (VField_isHermitian Φ (X_sel i).val (isTestField_isHermitian (X_sel i).prop) d).eq]
          congr 1
          have hreal : (((t0 i).val : ℝ) / (N : ℝ) : ℂ) =
              (((((t0 i).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
          rw [hreal, Complex.star_def, Complex.conj_ofReal]
        exact mingapM_smul_pos hr hsum_herm (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
      have hiff : ∀ y : G,
          (mingapM (A_star (d + y, y)) ≤ γ0 / (m_max : ℝ)) ↔
          (mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0) := by
        intro y; rw [hpt y, div_eq_inv_mul]
        exact mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
      have hconst : ∀ y : G,
          (if mingapM (A_star (d + y, y)) ≤ γ0 / (m_max : ℝ) then (1 : ℝ) else 0) =
          (if mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
            then (1 : ℝ) else 0) := fun y => by simp only [hiff y]
      simp_rw [hconst]; exact ravg_const _
    simp only [e_dy, Equiv.coe_fn_mk]
    simp_rw [hinner]
    have hsplit : ∀ d : G,
        (if mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
          then (1 : ℝ) else 0) ≤
        (if Bad d then (1 : ℝ) else 0) +
        (if ¬ Bad d ∧
          mingapM (∑ i : Fin m_max, (((t0 i).val : ℝ) / (N : ℝ) : ℂ) • V (X_sel i) d) ≤ γ0
          then (1 : ℝ) else 0) := fun d => by
      by_cases hB : Bad d
      · simp only [ite_eq_left hB]; split_ifs <;> linarith
      · simp only [ite_eq_right hB, zero_add]
        split_ifs with h1 h2
        · linarith
        · exfalso; exact h2 ⟨hB, h1⟩
        · linarith
        · linarith
    have hle := (ravg_mono hsplit).trans (le_of_eq (ravg_add _ _))
    linarith [hBad_lt, ht0_le]
  obtain ⟨A_approx, hAp_step, hAp_herm, hAp_frob, hAp_err⟩ :=
    eq42_step_approx (by omega : 0 < r) hm_pos σ σ_tilde hζ he hζ_e hσ_step hσ_err
      (fun i => (X_sel i).val) (fun i => (X_sel i).prop) c hc_nn hc_sum
      roundDisk roundDiskIdx h_rd_val h_rd_le h_rd_err hsamp_mat
  exact ⟨A_star, A_approx, hA_herm, hA_frob, hA_cov, by simpa using hgap_lt, hAp_step, hAp_herm,
    hAp_frob, hAp_err⟩

end SeparatingFields

end Green55
