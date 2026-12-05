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

public import Erdos96.Defs

/-!
# Middle-Levels Graph and Base-5 Embedding for Erdős Problem 96

This module constructs the middle-levels bipartite graph $M_d$ on subsets of
$\operatorname{Fin} (2d - 1)$ of cardinalities $d - 1$ and $d$, together with its base-$5$
coordinate functions `mlX` and `mlT` and the quantitative separation and parabola bounds needed for
the Erdős Problem 96 construction.
-/

@[expose] public section

namespace Erdos96

/-- Vertices of the middle-levels bipartite graph: $(d - 1)$-element and $d$-element subsets of
`Fin (2 * d - 1)`. -/
abbrev MLVert (d : ℕ) :=
  {A : Finset (Fin (2 * d - 1)) // A.card = d - 1} ⊕
  {B : Finset (Fin (2 * d - 1)) // B.card = d}

/-- Edges of the middle-levels bipartite graph: inclusion pairs $(A, B)$ with $A \subseteq B$. -/
abbrev MLEdge (d : ℕ) :=
  {p : {A : Finset (Fin (2 * d - 1)) // A.card = d - 1} ×
       {B : Finset (Fin (2 * d - 1)) // B.card = d} // p.1.1 ⊆ p.2.1}

/-- The left endpoint of an edge in the middle-levels graph. -/
def mlLeft {d : ℕ} (e : MLEdge d) : MLVert d := Sum.inl e.1.1

/-- The right endpoint of an edge in the middle-levels graph. -/
def mlRight {d : ℕ} (e : MLEdge d) : MLVert d := Sum.inr e.1.2

/-- The underlying finite subset of `Fin (2 * d - 1)` associated to a vertex. -/
def mlFinset {d : ℕ} : MLVert d → Finset (Fin (2 * d - 1))
  | Sum.inl A => A.1
  | Sum.inr B => B.1

/-- The base-$5$ linear coordinate of a vertex. -/
noncomputable def mlX {d : ℕ} (v : MLVert d) : ℝ :=
  ∑ j ∈ mlFinset v, (5 : ℝ) ^ (j : ℕ)

/-- The shifted base-$25$ quadratic coordinate of a vertex. -/
noncomputable def mlT {d : ℕ} (v : MLVert d) : ℝ :=
  1 + ∑ j ∈ mlFinset v, ((5 : ℝ) ^ (j : ℕ)) ^ 2

/-- Left and right endpoints of edges belong to disjoint parts of the bipartition. -/
theorem ml_hLR {d : ℕ} (e₁ e₂ : MLEdge d) : mlLeft e₁ ≠ mlRight e₂ := by
  simp [mlLeft, mlRight]

/-- An edge of the middle-levels graph is uniquely determined by its two endpoints. -/
theorem ml_hSimple {d : ℕ} (e₁ e₂ : MLEdge d)
    (hL : mlLeft e₁ = mlLeft e₂) (hR : mlRight e₁ = mlRight e₂) : e₁ = e₂ := by
  apply Subtype.ext
  apply Prod.ext
  · exact Sum.inl.inj hL
  · exact Sum.inr.inj hR

/-- The underlying subset map `mlFinset` is injective whenever $1 \le d$. -/
theorem mlFinset_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (@mlFinset d) := by
  intro u v h
  cases u with
  | inl A =>
    cases v with
    | inl A' => exact congrArg Sum.inl (Subtype.ext h)
    | inr B =>
      have hcard : A.1.card = B.1.card := congrArg Finset.card h
      rw [A.2, B.2] at hcard
      omega
  | inr B =>
    cases v with
    | inl A =>
      have hcard : B.1.card = A.1.card := congrArg Finset.card h
      rw [B.2, A.2] at hcard
      omega
    | inr B' => exact congrArg Sum.inr (Subtype.ext h)

private lemma card_finset_card (n k : ℕ) :
    Fintype.card {A : Finset (Fin n) // A.card = k} = n.choose k := by
  let e : {A : Finset (Fin n) // A.card = k} ≃
      {A : Finset (Fin n) // A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))} :=
    Equiv.subtypeEquivRight fun A => by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma mlVert_card_eq (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (MLVert d) = 2 * (2 * d - 1).choose (d - 1) := by
  rw [Fintype.card_sum, card_finset_card, card_finset_card]
  have hsymm : (2 * d - 1).choose d = (2 * d - 1).choose (d - 1) := by
    have h := Nat.choose_symm (n := 2 * d - 1) (k := d) (by omega)
    have hsub : 2 * d - 1 - d = d - 1 := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsymm]
  omega

private lemma mlEdge_sdiff_card {d : ℕ} (hd : 2 ≤ d) (e : MLEdge d) :
    (e.1.2.1 \ e.1.1.1).card = 1 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr e.2, e.1.2.2, e.1.1.2]
  omega

private lemma mlEdge_exists_insert {d : ℕ} (hd : 2 ≤ d) (e : MLEdge d) :
    ∃ j : Fin (2 * d - 1), j ∉ e.1.1.1 ∧ e.1.2.1 = insert j e.1.1.1 := by
  have hcard : (e.1.2.1 \ e.1.1.1).card = 1 := mlEdge_sdiff_card hd e
  rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
  have hjmem : j ∈ e.1.2.1 \ e.1.1.1 := by rw [hj]; exact Finset.mem_singleton_self j
  rw [Finset.mem_sdiff] at hjmem
  refine ⟨j, hjmem.2, ?_⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hjmem.1
    · exact e.2 hxA
  · rw [Finset.card_insert_of_notMem hjmem.2, e.1.1.2, e.1.2.2]
    omega

private lemma mlEdge_card_eq (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (MLEdge d) = d * (2 * d - 1).choose (d - 1) := by
  let equiv : (Σ A : {A : Finset (Fin (2 * d - 1)) // A.card = d - 1},
      {j : Fin (2 * d - 1) // j ∉ A.1}) ≃ MLEdge d :=
    { toFun := fun ⟨A, j⟩ =>
        ⟨(A, ⟨insert j.1 A.1, by rw [Finset.card_insert_of_notMem j.2, A.2]; omega⟩),
          Finset.subset_insert j.1 A.1⟩
      invFun := fun e =>
        let hne : (e.1.2.1 \ e.1.1.1).Nonempty :=
          Finset.card_pos.mp (by rw [mlEdge_sdiff_card hd e]; omega)
        let j : Fin (2 * d - 1) := (e.1.2.1 \ e.1.1.1).min' hne
        have hj : j ∈ e.1.2.1 \ e.1.1.1 := Finset.min'_mem _ hne
        ⟨e.1.1, ⟨j, (Finset.mem_sdiff.mp hj).2⟩⟩
      left_inv := by
        rintro ⟨A, ⟨j, hj⟩⟩
        dsimp only
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        have hsdiff : insert j A.1 \ A.1 = {j} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxA, hxnA⟩
            · rfl
            · exact (hxnA hxA).elim
          · rintro rfl
            exact ⟨Or.inl rfl, hj⟩
        have hne : (insert j A.1 \ A.1).Nonempty := by
          rw [hsdiff]
          exact Finset.singleton_nonempty j
        have hmem : (insert j A.1 \ A.1).min' hne ∈ ({j} : Finset (Fin (2 * d - 1))) := by
          rw [← hsdiff]
          exact Finset.min'_mem _ hne
        exact Finset.mem_singleton.mp hmem
      right_inv := by
        intro e
        dsimp only
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have hne : (e.1.2.1 \ e.1.1.1).Nonempty :=
          Finset.card_pos.mp (by rw [mlEdge_sdiff_card hd e]; omega)
        have hjmem : (e.1.2.1 \ e.1.1.1).min' hne ∈ e.1.2.1 \ e.1.1.1 := Finset.min'_mem _ hne
        rw [Finset.mem_sdiff] at hjmem
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact hjmem.1
          · exact e.2 hxA
        · rw [Finset.card_insert_of_notMem hjmem.2, e.1.1.2, e.1.2.2]
          omega }
  rw [← Fintype.card_congr equiv, Fintype.card_sigma]
  have hfiber : ∀ A : {A : Finset (Fin (2 * d - 1)) // A.card = d - 1},
      Fintype.card {j : Fin (2 * d - 1) // j ∉ A.1} = d := by
    intro A
    let eA : {j : Fin (2 * d - 1) // j ∉ A.1} ≃ {j : Fin (2 * d - 1) // j ∈ A.1ᶜ} :=
      Equiv.subtypeEquivRight fun j => by simp
    rw [Fintype.card_congr eA, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, A.2]
    omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_finset_card, mul_comm]

/-- The middle-levels graph $M_d$ is $d$-regular: $2 |E(M_d)| = d |V(M_d)|$. -/
theorem mlEdge_card_rel (d : ℕ) (hd : 2 ≤ d) :
    2 * Fintype.card (MLEdge d) = d * Fintype.card (MLVert d) := by
  rw [mlEdge_card_eq d hd, mlVert_card_eq d hd]
  ring

/-- The middle-levels graph $M_d$ has at least one vertex for $d \ge 2$. -/
theorem mlVert_card_pos (d : ℕ) (hd : 2 ≤ d) : 0 < Fintype.card (MLVert d) := by
  rw [mlVert_card_eq d hd]
  have hpos : 0 < (2 * d - 1).choose (d - 1) := Nat.choose_pos (by omega)
  omega

/-- The middle-levels graph $M_d$ has at least one edge for $d \ge 2$. -/
theorem mlEdge_card_pos (d : ℕ) (hd : 2 ≤ d) : 0 < Fintype.card (MLEdge d) := by
  rw [mlEdge_card_eq d hd]
  have hpos : 0 < (2 * d - 1).choose (d - 1) := Nat.choose_pos (by omega)
  exact Nat.mul_pos (by omega) hpos

/-- Lower bound relating $d$ to the vertex count and $2^{|E(M_d)|}$. -/
theorem mlVert_mul_pow_ge (d : ℕ) (hd : 2 ≤ d) :
    d ≤ Fintype.card (MLVert d) * 2 ^ Fintype.card (MLEdge d) := by
  have hV : 1 ≤ Fintype.card (MLVert d) := mlVert_card_pos d hd
  have hE : d ≤ Fintype.card (MLEdge d) := by
    rw [mlEdge_card_eq d hd]
    have hpos : 1 ≤ (2 * d - 1).choose (d - 1) := Nat.choose_pos (by omega)
    calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * (2 * d - 1).choose (d - 1) := Nat.mul_le_mul_left d hpos
  have hpow : d ≤ 2 ^ Fintype.card (MLEdge d) :=
    le_trans hE (le_of_lt (Nat.lt_two_pow_self))
  calc
    d = 1 * d := (one_mul d).symm
    _ ≤ Fintype.card (MLVert d) * 2 ^ Fintype.card (MLEdge d) := Nat.mul_le_mul hV hpow

/-- Along every edge of $M_d$, `mlX` strictly increases and the increment of `mlT` is the square of
the increment of `mlX`. -/
theorem ml_edge_diff {d : ℕ} (hd : 2 ≤ d) (e : MLEdge d) :
    0 < mlX (mlRight e) - mlX (mlLeft e) ∧
    mlT (mlRight e) - mlT (mlLeft e) = (mlX (mlRight e) - mlX (mlLeft e)) ^ 2 := by
  rcases mlEdge_exists_insert hd e with ⟨j, hj, hB⟩
  have hX : mlX (mlRight e) - mlX (mlLeft e) = (5 : ℝ) ^ (j : ℕ) := by
    simp only [mlX, mlRight, mlLeft, mlFinset, hB, Finset.sum_insert hj]
    ring
  have hT : mlT (mlRight e) - mlT (mlLeft e) = ((5 : ℝ) ^ (j : ℕ)) ^ 2 := by
    simp only [mlT, mlRight, mlLeft, mlFinset, hB, Finset.sum_insert hj]
    ring
  refine ⟨?_, ?_⟩
  · rw [hX]
    positivity
  · rw [hX, hT]

/-- The quadratic coordinate `mlT` is strictly positive at every vertex. -/
theorem ml_T_pos {d : ℕ} (v : MLVert d) : 0 < mlT v := by
  unfold mlT
  have hnonneg : 0 ≤ ∑ j ∈ mlFinset v, ((5 : ℝ) ^ (j : ℕ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma geom_sum_mul_sub_one (b : ℝ) (m : ℕ) :
    (b - 1) * ∑ k ∈ Finset.range m, b ^ k = b ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma geom_sum_lt_div {b : ℝ} (hb : 1 < b) (m : ℕ) :
    ∑ k ∈ Finset.range m, b ^ k < b ^ m / (b - 1) := by
  have hb1 : 0 < b - 1 := by linarith
  rw [lt_div_iff₀ hb1, mul_comm, geom_sum_mul_sub_one]
  linarith

private lemma sum_fin_lt_pow_lt {n : ℕ} {b : ℝ} (hb : 1 < b) (T : Finset (Fin n)) (h : Fin n)
    (hT : ∀ j ∈ T, j < h) :
    ∑ j ∈ T, b ^ (j : ℕ) < b ^ (h : ℕ) / (b - 1) := by
  have hsub : T.image Fin.val ⊆ Finset.range (h : ℕ) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (hT j hj)
  have hsum_eq : ∑ j ∈ T, b ^ (j : ℕ) = ∑ k ∈ T.image Fin.val, b ^ k := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Fin.ext hxy
  have hle : ∑ k ∈ T.image Fin.val, b ^ k ≤ ∑ k ∈ Finset.range (h : ℕ), b ^ k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k _ _
    have hb0 : 0 ≤ b := by linarith
    positivity
  exact lt_of_le_of_lt (by rw [hsum_eq]; exact hle) (geom_sum_lt_div hb (h : ℕ))

private lemma sum_sub_eq_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ j ∈ B, f j) - (∑ j ∈ A, f j) = (∑ j ∈ B \ A, f j) - (∑ j ∈ A \ B, f j) := by
  have hB : ∑ j ∈ B \ A, f j + ∑ j ∈ B ∩ A, f j = ∑ j ∈ B, f j := by
    have hdisj : Disjoint (B \ A) (B ∩ A) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hunion : (B \ A) ∪ (B ∩ A) = B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hA : ∑ j ∈ A \ B, f j + ∑ j ∈ A ∩ B, f j = ∑ j ∈ A, f j := by
    have hdisj : Disjoint (A \ B) (A ∩ B) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hunion : (A \ B) ∪ (A ∩ B) = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  rw [← hB, ← hA, Finset.inter_comm B A]
  ring

private lemma base_pow_diff_bounds_pos {n : ℕ} {b : ℝ} (hb : 2 < b) (A B : Finset (Fin n))
    (h : Fin n) (hh : h ∈ B \ A) (hmax : ∀ j ∈ symmDiff A B, j ≤ h) :
    b ^ (h : ℕ) * (1 - 1 / (b - 1)) < (∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ)) ∧
    (∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ)) < b ^ (h : ℕ) * (1 + 1 / (b - 1)) := by
  have hb1 : 1 < b := by linarith
  have hb0 : 0 ≤ b := by linarith
  rw [sum_sub_eq_sdiff]
  have hBA : ∑ j ∈ B \ A, b ^ (j : ℕ) =
      b ^ (h : ℕ) + ∑ j ∈ (B \ A).erase h, b ^ (j : ℕ) := by
    rw [← Finset.add_sum_erase _ _ hh]
  rw [hBA]
  have hlt1 : ∑ j ∈ A \ B, b ^ (j : ℕ) < b ^ (h : ℕ) / (b - 1) := by
    apply sum_fin_lt_pow_lt hb1 (A \ B) h
    intro j hj
    have hle : j ≤ h := hmax j (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj)))
    have hne : j ≠ h := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_sdiff.mp hj).1
    exact lt_of_le_of_ne hle hne
  have hlt2 : ∑ j ∈ (B \ A).erase h, b ^ (j : ℕ) < b ^ (h : ℕ) / (b - 1) := by
    apply sum_fin_lt_pow_lt hb1 ((B \ A).erase h) h
    intro j hj
    have hmem : j ∈ B \ A := Finset.mem_of_mem_erase hj
    have hne : j ≠ h := Finset.ne_of_mem_erase hj
    have hle : j ≤ h := hmax j (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hmem)))
    exact lt_of_le_of_ne hle hne
  have hnn1 : 0 ≤ ∑ j ∈ A \ B, b ^ (j : ℕ) := Finset.sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∑ j ∈ (B \ A).erase h, b ^ (j : ℕ) := Finset.sum_nonneg fun _ _ => by positivity
  have hmul1 : b ^ (h : ℕ) * (1 - 1 / (b - 1)) = b ^ (h : ℕ) - b ^ (h : ℕ) / (b - 1) := by ring
  have hmul2 : b ^ (h : ℕ) * (1 + 1 / (b - 1)) = b ^ (h : ℕ) + b ^ (h : ℕ) / (b - 1) := by ring
  rw [hmul1, hmul2]
  constructor <;> linarith

private lemma base_pow_diff_abs_bounds {n : ℕ} {b : ℝ} (hb : 2 < b) {A B : Finset (Fin n)}
    (hS : (symmDiff A B).Nonempty) :
    let h := (symmDiff A B).max' hS
    b ^ (h : ℕ) * (1 - 1 / (b - 1)) < |(∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ))| ∧
    |(∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ))| < b ^ (h : ℕ) * (1 + 1 / (b - 1)) := by
  intro h
  have hhmem : h ∈ symmDiff A B := Finset.max'_mem (symmDiff A B) hS
  have hmax : ∀ j ∈ symmDiff A B, j ≤ h := fun j hj => Finset.le_max' (symmDiff A B) j hj
  have hpos_coeff : 0 < 1 - 1 / (b - 1) := by
    have hb1 : 0 < b - 1 := by linarith
    rw [sub_pos, div_lt_one hb1]
    linarith
  have hpos_lhs : 0 < b ^ (h : ℕ) * (1 - 1 / (b - 1)) := by
    have hb0 : 0 < b := by linarith
    exact mul_pos (pow_pos hb0 _) hpos_coeff
  rcases Finset.mem_symmDiff.mp hhmem with hhAB | hhBA
  · have hmax' : ∀ j ∈ symmDiff B A, j ≤ h := by
      intro j hj
      exact hmax j (by rwa [symmDiff_comm] at hj)
    have ⟨hlo, hhi⟩ := base_pow_diff_bounds_pos hb B A h (Finset.mem_sdiff.mpr hhAB) hmax'
    have hpos_diff : 0 < (∑ j ∈ A, b ^ (j : ℕ)) - (∑ j ∈ B, b ^ (j : ℕ)) := lt_trans hpos_lhs hlo
    have habs : |(∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ))| =
        (∑ j ∈ A, b ^ (j : ℕ)) - (∑ j ∈ B, b ^ (j : ℕ)) := by
      rw [abs_sub_comm, abs_of_pos hpos_diff]
    rw [habs]
    exact ⟨hlo, hhi⟩
  · have ⟨hlo, hhi⟩ := base_pow_diff_bounds_pos hb A B h (Finset.mem_sdiff.mpr hhBA) hmax
    have hpos_diff : 0 < (∑ j ∈ B, b ^ (j : ℕ)) - (∑ j ∈ A, b ^ (j : ℕ)) := lt_trans hpos_lhs hlo
    rw [abs_of_pos hpos_diff]
    exact ⟨hlo, hhi⟩

private lemma symmDiff_mlFinset_nonempty {d : ℕ} (hd : 2 ≤ d) {u v : MLVert d} (h : u ≠ v) :
    (symmDiff (mlFinset u) (mlFinset v)).Nonempty := by
  have hne : mlFinset u ≠ mlFinset v := fun heq => h (mlFinset_injective (by omega) heq)
  exact Finset.nonempty_iff_ne_empty.mpr (by
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp))

private lemma mlT_sub_eq_pow25 {d : ℕ} (u v : MLVert d) :
    mlT v - mlT u =
      (∑ j ∈ mlFinset v, (25 : ℝ) ^ (j : ℕ)) - (∑ j ∈ mlFinset u, (25 : ℝ) ^ (j : ℕ)) := by
  have hpow : ∀ j : Fin (2 * d - 1), ((5 : ℝ) ^ (j : ℕ)) ^ 2 = (25 : ℝ) ^ (j : ℕ) := by
    intro j
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [mlT, hpow]
  ring

/-- Distinct vertices of $M_d$ have distinct linear coordinates `mlX`. -/
theorem ml_X_ne {d : ℕ} (hd : 2 ≤ d) {u v : MLVert d} (h : u ≠ v) : mlX u ≠ mlX v := by
  have hS := symmDiff_mlFinset_nonempty hd h
  have ⟨hlo, _⟩ := base_pow_diff_abs_bounds (b := (5 : ℝ)) (by norm_num) hS
  have hpos : 0 < |(∑ j ∈ mlFinset v, (5 : ℝ) ^ (j : ℕ)) -
      (∑ j ∈ mlFinset u, (5 : ℝ) ^ (j : ℕ))| := by
    have hM : 0 < (5 : ℝ) ^ (((symmDiff (mlFinset u) (mlFinset v)).max' hS : Fin (2 * d - 1)) : ℕ) :=
      by positivity
    have hc : (0 : ℝ) < 1 - 1 / ((5 : ℝ) - 1) := by norm_num
    exact lt_trans (mul_pos hM hc) hlo
  intro heq
  rw [mlX, mlX] at heq
  rw [heq, sub_self, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Distinct vertices of $M_d$ have distinct quadratic coordinates `mlT`. -/
theorem ml_T_ne {d : ℕ} (hd : 2 ≤ d) {u v : MLVert d} (h : u ≠ v) : mlT u ≠ mlT v := by
  have hS := symmDiff_mlFinset_nonempty hd h
  have ⟨hlo, _⟩ := base_pow_diff_abs_bounds (b := (25 : ℝ)) (by norm_num) hS
  have hpos : 0 < |mlT v - mlT u| := by
    rw [mlT_sub_eq_pow25]
    have hM : 0 < (25 : ℝ) ^ (((symmDiff (mlFinset u) (mlFinset v)).max' hS : Fin (2 * d - 1)) : ℕ) :=
      by positivity
    have hc : (0 : ℝ) < 1 - 1 / ((25 : ℝ) - 1) := by norm_num
    exact lt_trans (mul_pos hM hc) hlo
  intro heq
  rw [heq, sub_self, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Quantitative parabola-separation inequality between `mlT` and `mlX` for all distinct vertices
of $M_d$. -/
theorem ml_ineq {d : ℕ} (hd : 2 ≤ d) {u v : MLVert d} (h : u ≠ v) :
    |mlT v - mlT u| < (50 / 27 : ℝ) * (mlX v - mlX u) ^ 2 := by
  have hS := symmDiff_mlFinset_nonempty hd h
  set k : ℕ := ((symmDiff (mlFinset u) (mlFinset v)).max' hS : ℕ)
  set M : ℝ := (5 : ℝ) ^ k
  have hMpos : 0 < M := by positivity
  have hXlo : (3 / 4 : ℝ) * M < |mlX v - mlX u| := by
    have ⟨hlo, _⟩ := base_pow_diff_abs_bounds (b := (5 : ℝ)) (by norm_num) hS
    have hcoeff : M * (1 - 1 / ((5 : ℝ) - 1)) = (3 / 4 : ℝ) * M := by ring
    simpa only [mlX, M, k, hcoeff] using hlo
  have hThi : |mlT v - mlT u| < (25 / 24 : ℝ) * M ^ 2 := by
    have ⟨_, hhi⟩ := base_pow_diff_abs_bounds (b := (25 : ℝ)) (by norm_num) hS
    have h25 : (25 : ℝ) ^ k = M ^ 2 := by
      dsimp only [M]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hcoeff : (25 : ℝ) ^ k * (1 + 1 / ((25 : ℝ) - 1)) = (25 / 24 : ℝ) * M ^ 2 := by
      rw [h25]
      ring
    rw [mlT_sub_eq_pow25]
    simpa only [k, hcoeff] using hhi
  have hXsq : ((3 / 4 : ℝ) * M) ^ 2 < (mlX v - mlX u) ^ 2 := by
    have h0 : 0 ≤ (3 / 4 : ℝ) * M := by positivity
    have hsq : ((3 / 4 : ℝ) * M) ^ 2 < |mlX v - mlX u| ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (mlX v - mlX u)]) hXlo
    simpa only [sq_abs] using hsq
  calc
    |mlT v - mlT u| < (25 / 24 : ℝ) * M ^ 2 := hThi
    _ = (50 / 27 : ℝ) * ((3 / 4 : ℝ) * M) ^ 2 := by ring
    _ < (50 / 27 : ℝ) * (mlX v - mlX u) ^ 2 := by
      exact mul_lt_mul_of_pos_left hXsq (by norm_num)

end Erdos96
