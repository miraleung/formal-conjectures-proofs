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

public import BalisterGyoriSchelp.Defs
public import BalisterGyoriSchelp.Part1
public import BalisterGyoriSchelp.Part2
public import BalisterGyoriSchelp.Part3
public import BalisterGyoriSchelp.Part4
public import Mathlib

/-!
# Balister–Győri–Schelp Conjecture — Bridge

Bridges Parts 1–4 to prove `Arxiv.«2607.08630».Bridge.prove_bgs`.
-/

@[expose] public section

namespace Arxiv.«2607.08630»

namespace Bridge

local instance (priority := high) : AddCommGroup (ZMod 2) :=
  (ZMod.instField 2).toAddCommGroup

private lemma part1_W_eq_part2_W {s : ℕ} (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Part1.W a β = Part2.W s a β := by
  ext x y
  simp only [Part1.W, Part2.W, Matrix.of_apply, Part2.sgnPow_eq_neg_one_pow]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma sgnPow_pm_one (x : ZMod 2) : Part2.sgnPow x = 1 ∨ Part2.sgnPow x = -1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · left; exact Part2.sgnPow_zero
  · right; exact Part2.sgnPow_one

private noncomputable def bgsSys {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part3.SignedTransSystem (Fin (2 ^ (s - 1)))
      (Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (Part4.ClassVec s) where
  b := fun i =>
    (Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩ + v i,
     Part2.adaptedDual hs v hv_nonzero ⟨s - 1, by omega⟩ +
       Part2.adaptedDual hs v hv_nonzero
         (Part2.height hs v hv_nonzero (v i) (hv_nonzero i)))
  form := Part2.form
  form_symm := Part2.form_symm
  B := fun i =>
    Part1.B_mat
      (Part1.W (Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩)
        (Part2.adaptedDual hs v hv_nonzero ⟨s - 1, by omega⟩))
      v (fun j => Part2.adaptedDual hs v hv_nonzero
        (Part2.height hs v hv_nonzero (v j) (hv_nonzero j))) i
  isSignedTrans := fun κ X => ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ X = c • Part2.W s κ.1 κ.2
  isSignedTrans_B := fun i => by
    let s_last : Fin s := ⟨s - 1, by omega⟩
    let e_s := Part2.adaptedBasis hs v hv_nonzero s_last
    let e_s_dual := Part2.adaptedDual hs v hv_nonzero s_last
    let η_i := Part2.adaptedDual hs v hv_nonzero
      (Part2.height hs v hv_nonzero (v i) (hv_nonzero i))
    refine ⟨-Part2.sgnPow (η_i e_s), ?_, ?_⟩
    · rcases sgnPow_pm_one (η_i e_s) with h | h <;> [right; left] <;> linarith
    · change -Part1.W e_s e_s_dual * Part1.W (v i) η_i =
        (-Part2.sgnPow (η_i e_s)) • Part2.W s (e_s + v i) (e_s_dual + η_i)
      rw [part1_W_eq_part2_W, part1_W_eq_part2_W, Matrix.neg_mul, Part2.W_mul, neg_smul]
  isSignedTrans_one := ⟨1, Or.inl rfl, by
    change (1 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) = (1 : ℚ) • Part2.W s 0 0
    rw [one_smul, Part2.W_zero]⟩
  isSignedTrans_mul := by
    rintro κ₁ κ₂ X Y ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ * c₂ * Part2.sgnPow (κ₂.2 κ₁.1), ?_, ?_⟩
    · rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
        rcases sgnPow_pm_one (κ₂.2 κ₁.1) with h | h <;> simp [h]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Part2.W_mul, smul_smul, smul_smul]; rfl
  comm_law := by
    rintro κ₁ κ₂ X Y ⟨c₁, _, rfl⟩ ⟨c₂, _, rfl⟩
    rw [Part2.W_comm s c₂ c₁ κ₂.1 κ₁.1 κ₂.2 κ₁.2, Part2.form_symm]
    rcases zmod2_eq_zero_or_one (Part2.form κ₁ κ₂) with h | h
    · simp [h, Part2.sgnPow_zero]
    · simp [h, Part2.sgnPow_one]

private noncomputable def bgsFlagData {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part4.FlagData s (2 ^ (s - 1)) where
  e_s := Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩
  s_last := ⟨s - 1, by omega⟩
  eDual := Part2.adaptedDual hs v hv_nonzero
  d := v
  h := fun i => Part2.height hs v hv_nonzero (v i) (hv_nonzero i)
  h_le_last := fun i => Fin.le_def.mpr
    (Nat.le_pred_of_lt (Part2.height hs v hv_nonzero (v i) (hv_nonzero i)).isLt)
  h_eq := fun i => Part2.adaptedDual_height hs v hv_nonzero (v i) (hv_nonzero i)
  h_gt := fun i m hm => Part2.adaptedDual_vanish_gt hs v hv_nonzero (v i) (hv_nonzero i) m hm

private lemma part3IsTree_iff_part4IsTree {α : Type*} [DecidableEq α]
    {A : Finset α} {T : Finset (Finset α)} :
    Part3.IsTree A T ↔ Part4.IsTree A T := by
  constructor
  · intro hT
    induction hT with
    | leaf a => exact Part4.IsTree.leaf a
    | node A A' A'' T' T'' _ hDisj hU hEq _ _ ih1 ih2 =>
      exact Part4.IsTree.node hDisj hU hEq ih1 ih2
  · intro hT
    induction hT with
    | leaf x => exact Part3.IsTree.leaf x
    | node hdisj hunion hcard hT' hT'' ih1 ih2 =>
      rename_i A A' A'' T' T''
      have h1 : 0 < A'.card := hT'.nonempty.card_pos
      have h2 : 0 < A''.card := hT''.nonempty.card_pos
      have hA2 : 2 ≤ A.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
        omega
      exact Part3.IsTree.node A A' A'' T' T'' hA2 hdisj hunion hcard ih1 ih2

private lemma isGoodTree_iff_isGood {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {T : Finset (Finset (Fin (2 ^ (s - 1))))}
    (hT : Part4.IsTree Finset.univ T) :
    Part3.IsGoodTree (bgsSys hs v hv_nonzero) T ↔
      Part4.IsGood (bgsFlagData hs v hv_nonzero) T := by
  constructor
  · intro h C hC C' hC' C'' hC'' hunion hdisj hcard
    have h1 := (hT.subset_and_nonempty C' hC').2.card_pos
    have h2 := (hT.subset_and_nonempty C'' hC'').2.card_pos
    have hC2 : 2 ≤ C.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      omega
    exact h C hC hC2 C' hC' C'' hC'' hdisj hunion hcard
  · intro h C hC _ C' hC' C'' hC'' hdisj hunion hcard
    exact h C hC C' hC' C'' hC'' hunion hdisj hcard

private noncomputable def bgsHeightPartition {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part4.HeightPartition (bgsFlagData hs v hv_nonzero) (2 ^ (s - 2)) := by
  classical
  let M := 2 ^ (s - 1)
  let m := 2 ^ (s - 2)
  let F := bgsFlagData hs v hv_nonzero
  have hM_eq : M = 2 * m := by
    change 2 ^ (s - 1) = 2 * 2 ^ (s - 2)
    have hexp : s - 1 = (s - 2) + 1 := by omega
    rw [hexp, pow_succ']
  let r_fn : Fin M → Fin s × Fin M := fun i => (F.h i, i)
  let ord : LinearOrder (Fin M) :=
    LinearOrder.lift' (fun i : Fin M => toLex (r_fn i)) fun a b hab =>
      congrArg Prod.snd (toLex.injective hab)
  let σEquiv :=
    @Finset.orderIsoOfFin (Fin M) ord (Finset.univ : Finset (Fin M)) M
      (by simp : (Finset.univ : Finset (Fin M)).card = M)
  let σ : Fin M ≃ Fin M :=
    σEquiv.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hσ_mono : ∀ a b : Fin M, a.1 ≤ b.1 → F.h (σ a) ≤ F.h (σ b) := by
    intro a b hab
    have hlex : toLex (r_fn (σ a)) ≤ toLex (r_fn (σ b)) :=
      @OrderIso.monotone _ _ _ (@Subtype.preorder _ ord.toPreorder _) σEquiv
        a b (Fin.le_def.mpr hab)
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have heven_fiber : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i = j).card :=
    fun j => Part2.even_height_count hs v hv_nonzero j
  have heven_lt : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i < j).card := by
    intro j
    have hpart : (Finset.univ.filter fun i : Fin M => F.h i < j) =
        (Finset.univ.filter fun k : Fin s => k < j).biUnion
          (fun k => Finset.univ.filter fun i : Fin M => F.h i = k) := by
      ext i; simp [Finset.mem_biUnion]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.even_sum _ fun k _ => heven_fiber k
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
  have heven_le : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i ≤ j).card := by
    intro j
    have hpart : (Finset.univ.filter fun i : Fin M => F.h i ≤ j) =
        (Finset.univ.filter fun i : Fin M => F.h i < j) ∪
          (Finset.univ.filter fun i : Fin M => F.h i = j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    rw [hpart, Finset.card_union_of_disjoint]
    · exact (heven_lt j).add (heven_fiber j)
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      omega
  have hlt_iff : ∀ (j : Fin s) (k : Fin M),
      F.h (σ k) < j ↔ k.1 < (Finset.univ.filter fun i : Fin M => F.h i < j).card := by
    intro j k
    let S := Finset.univ.filter fun i : Fin M => F.h i < j
    have hmap : S = (Finset.univ.filter fun a : Fin M => F.h (σ a) < j).map σ.toEmbedding := by
      ext i
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · intro hi; exact ⟨σ.symm i, by simpa using hi, by simp⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    have hdown : ∀ a b : Fin M, a ≤ b → F.h (σ b) < j → F.h (σ a) < j :=
      fun a b hab hb => lt_of_le_of_lt (hσ_mono a b hab) hb
    have hfilt : (Finset.univ.filter fun a : Fin M => F.h (σ a) < j) =
        Finset.univ.filter fun a : Fin M => a.1 < S.card := by
      have hcard_eq : (Finset.univ.filter fun a : Fin M => F.h (σ a) < j).card = S.card := by
        rw [hmap, Finset.card_map]
      ext a
      by_cases ha : F.h (σ a) < j
      · have hsub : Finset.Iic a ⊆ Finset.univ.filter fun b : Fin M => F.h (σ b) < j := by
          intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdown b a (Finset.mem_Iic.mp hb) ha⟩
        have hle_card : a.1 + 1 ≤ S.card := by
          rw [← hcard_eq, ← Fin.card_Iic a]
          exact Finset.card_le_card hsub
        simp [ha, show a.1 < S.card by omega]
      · have hsub : (Finset.univ.filter fun b : Fin M => F.h (σ b) < j) ⊆ Finset.Iio a := by
          intro b hb
          rw [Finset.mem_Iio]
          by_contra hnot
          exact ha (hdown a b (Fin.le_def.mpr (Nat.le_of_not_lt hnot))
            (Finset.mem_filter.mp hb).2)
        have hlt_card : S.card ≤ a.1 := by
          rw [← hcard_eq, ← Fin.card_Iio a]
          exact Finset.card_le_card hsub
        simp [ha, show ¬ a.1 < S.card by omega]
    have := congrArg (fun T : Finset (Fin M) => k ∈ T) hfilt
    simpa [Finset.mem_filter] using this
  have hsame : ∀ r : Fin m,
      F.h (σ ⟨2 * r.1, by omega⟩) = F.h (σ ⟨2 * r.1 + 1, by omega⟩) := by
    intro r
    set j := F.h (σ ⟨2 * r.1, by omega⟩)
    set k₁ : Fin M := ⟨2 * r.1, by omega⟩
    set k₂ : Fin M := ⟨2 * r.1 + 1, by omega⟩
    have hle : j ≤ F.h (σ k₂) := hσ_mono k₁ k₂ (by simp [k₁, k₂])
    apply le_antisymm hle
    by_contra hlt
    -- `j < F.h (σ k₂)`, so `¬ F.h (σ k₂) < j` and actually `F.h (σ k₁) < F.h (σ k₂)`.
    -- Let `j₂ := F.h (σ k₂)`. Then `F.h (σ k₁) < j₂`, so `k₁.1 < countLt j₂`.
    -- Since `countLt j₂` is even, `2 * r.1 < 2 * a` implies `2 * r.1 + 1 < 2 * a`,
    -- so `k₂.1 < countLt j₂`, hence `F.h (σ k₂) < j₂`, contradiction!
    have h1 : F.h (σ k₁) < F.h (σ k₂) := not_le.mp hlt
    rw [hlt_iff (F.h (σ k₂)) k₁] at h1
    rcases heven_lt (F.h (σ k₂)) with ⟨a, ha⟩
    rw [ha] at h1
    have h2 : k₂.1 < (Finset.univ.filter fun i : Fin M => F.h i < F.h (σ k₂)).card := by
      rw [ha]
      simp only [k₁, k₂] at h1 ⊢
      omega
    rw [← hlt_iff (F.h (σ k₂)) k₂] at h2
    exact lt_irrefl _ h2
  refine
    { P := fun r => {σ ⟨2 * r.1, by omega⟩, σ ⟨2 * r.1 + 1, by omega⟩}
      card_eq := fun r => by
        rw [Finset.card_pair]
        intro heq
        have := congrArg Fin.val (σ.injective heq)
        simp at this
      disj := fun r₁ r₂ hne => by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          have := congrArg Fin.val (σ.injective h) <;> simp at this <;>
          exact hne (Fin.ext (by omega))
      cover := fun x => by
        let k := σ.symm x
        have hk2 : k.1 < 2 * m := hM_eq ▸ k.isLt
        refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hev : k.1 % 2 = 0
        · left
          have hk : (⟨2 * (k.1 / 2), by omega⟩ : Fin M) = k := Fin.ext (by simp; omega)
          rw [hk]; simp [k]
        · right
          have hk : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin M) = k := Fin.ext (by simp; omega)
          rw [hk]; simp [k]
      same_height := fun r x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact hsame r
        · exact (hsame r).symm
        · rfl
      mono_height := fun r₁ r₂ hr x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases eq_or_lt_of_le hr with rfl | hlt
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · exact le_of_eq (hsame r₁)
          · exact le_of_eq (hsame r₁).symm
          · rfl
        · have hlt' : r₁.1 < r₂.1 := hlt
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega) }

private lemma sum_equiv_eq_sum_orderings {s M : ℕ}
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (sys : Part3.SignedTransSystem (Fin M) (Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (Part4.ClassVec s))
    (hB : ∀ i, sys.B i = Part1.B_mat J0 v η i) (S : Finset (Fin M)) :
    (∑ w : Fin S.card ≃ S,
      Matrix.trace (List.ofFn fun j : Fin S.card => Part1.B_mat J0 v η (w j)).prod) =
    ∑ w ∈ Part3.orderings S, Matrix.trace (Part3.wordProd sys w) := by
  classical
  refine Finset.sum_bij (fun (w : Fin S.card ≃ S) _ => List.ofFn fun j => (w j).1)
    ?_ ?_ ?_ ?_
  · intro w _
    rw [Part3.mem_orderings_iff]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro a b h
      exact w.injective (Subtype.ext h)
    · ext x
      simp only [List.mem_toFinset, List.mem_ofFn]
      constructor
      · rintro ⟨j, rfl⟩; exact (w j).2
      · intro hx; exact ⟨w.symm ⟨x, hx⟩, by simp⟩
  · intro w₁ _ w₂ _ h
    apply Equiv.ext
    intro j
    have hlen := congrArg (fun l => l[j.1]?) h
    have hval : (w₁ j).1 = (w₂ j).1 := by simpa [List.getElem?_ofFn] using hlen
    exact Subtype.ext hval
  · intro w hw
    rw [Part3.mem_orderings_iff] at hw
    have hlen : w.length = S.card := by
      rw [← hw.2, List.toFinset_card_of_nodup hw.1]
    let f : Fin S.card → S := fun j =>
      ⟨w[j.1]'(by omega), hw.2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have := hw.1.getElem_inj_iff.mp (congrArg Subtype.val hab)
      exact Fin.ext this
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
    refine ⟨Equiv.ofBijective f hf_bij, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp [f]
  · intro w _
    congr 1
    simp [Part3.wordProd, List.map_ofFn, Function.comp_def, hB]

theorem prove_bgs (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ 𝔽₂ s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  classical
  let M := 2 ^ (s - 1)
  let : LinearOrder (𝔽₂ s) :=
    LinearOrder.lift' (Fintype.equivFin (𝔽₂ s)) (Fintype.equivFin (𝔽₂ s)).injective
  have hcard : Fintype.card (𝔽₂ s) = 2 * M := by
    simp only [M, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hexp : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  have heven : Even (Fintype.card (𝔽₂ s)) := ⟨M, by omega⟩
  let s_last : Fin s := ⟨s - 1, by omega⟩
  let e_s := Part2.adaptedBasis hs v hv_nonzero s_last
  let e_s_dual := Part2.adaptedDual hs v hv_nonzero s_last
  let η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2) := fun i =>
    Part2.adaptedDual hs v hv_nonzero (Part2.height hs v hv_nonzero (v i) (hv_nonzero i))
  let J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ := Part1.W e_s e_s_dual
  have hes : e_s_dual e_s = 1 := by
    simp [e_s_dual, e_s, Part2.adaptedDual, Module.Basis.coord_apply]
  have he_s_ne : e_s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hes
    exact zero_ne_one hes
  have hdiag : ∀ x, J0 x x = 0 := Part1.W_diag_zero he_s_ne e_s_dual
  have hskew : ∀ x y, J0 x y = -J0 y x := Part1.W_skew hes
  have hsq : J0 * J0 = -1 := Part1.J0_sq_eq_neg_one hes
  have hη : ∀ i, η i (v i) = 1 :=
    fun i => Part2.adaptedDual_height hs v hv_nonzero (v i) (hv_nonzero i)
  let Fpoly := Part1.certPoly J0 v η
  have hF0 : Fpoly.coeff ∅ = 1 := Part1.certificate_empty hdiag hskew hsq heven v η
  let Lpoly := Part1.SquarefreePoly.log1p (Fpoly - 1)
  have hpart := Part1.SquarefreePoly.partition_expansion hF0
  let sys := bgsSys hs v hv_nonzero
  let tr : Matrix (𝔽₂ s) (𝔽₂ s) ℚ →+ ℚ :=
    { toFun := Matrix.trace
      map_zero' := Matrix.trace_zero (𝔽₂ s) ℚ
      map_add' := Matrix.trace_add }
  have hL_eq : ∀ S : Finset (Fin M), 1 ≤ S.card →
      Lpoly.coeff S = ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w ∈ Part3.orderings S, tr (Part3.wordProd sys w) := by
    intro S hS
    rw [Part1.trace_formula hdiag hskew hsq heven hv_nonzero hη S hS]
    congr 1
    exact sum_equiv_eq_sum_orderings J0 v η sys (fun _ => rfl) S
  have htr_st : ∀ κ X, sys.isSignedTrans κ X →
      tr X = 0 ∨ tr X = (2 : ℚ) ^ s ∨ tr X = -((2 : ℚ) ^ s) := by
    rintro κ X ⟨c, hc, rfl⟩
    dsimp only [tr]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.trace_smul, smul_eq_mul, Part2.W_trace]
    split_ifs
    · rcases hc with rfl | rfl <;> simp
    · left; simp
  have htr_one : tr 1 = (2 : ℚ) ^ s := by
    dsimp only [tr]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp [Matrix.trace_one, ZMod.card]
  have hzero : ∀ {X : Matrix (𝔽₂ s) (𝔽₂ s) ℚ},
      sys.isSignedTrans 0 X → X = 1 ∨ X = -1 := by
    rintro X ⟨c, hc, rfl⟩
    have hW0 : Part2.W s (0 : Part4.ClassVec s).1 (0 : Part4.ClassVec s).2 = 1 :=
      Part2.W_zero s
    rw [hW0]
    rcases hc with rfl | rfl <;> [left; right] <;> simp
  have hclass : Part3.classSum sys Finset.univ = 0 := by
    simp only [Part3.classSum, sys, bgsSys]
    have hM_even : Even M := ⟨2 ^ (s - 2), by
      dsimp only [M]
      have hexp : s - 1 = (s - 2) + 1 := by omega
      rw [hexp, pow_succ']; ring⟩
    rcases hM_even with ⟨k, hk⟩
    have h2v : ∀ x : 𝔽₂ s, (2 * k) • x = 0 := by
      intro x
      have hx : x + x = 0 := by ext j; simp [CharTwo.add_self_eq_zero]
      rw [mul_comm 2 k, mul_smul, two_smul, hx, smul_zero]
    have h2f : ∀ f : 𝔽₂ s →ₗ[ZMod 2] ZMod 2, (2 * k) • f = 0 := by
      intro f
      have hf : f + f = 0 := by ext y; simp [CharTwo.add_self_eq_zero]
      rw [mul_comm 2 k, mul_smul, two_smul, hf, smul_zero]
    ext1
    · simp only [Prod.fst_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Prod.fst_zero, hv_sum, add_zero]
      rw [show (2 ^ (s - 1) : ℕ) = 2 * k by dsimp only [M] at hk; omega]
      exact h2v _
    · simp only [Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Prod.snd_zero, Part2.adaptedDual_sum_eq_zero hs v hv_nonzero, add_zero]
      rw [show (2 ^ (s - 1) : ℕ) = 2 * k by dsimp only [M] at hk; omega]
      exact h2f _
  have hodd_parity : Odd (Fintype.card
      {T : Finset (Finset (Fin M)) // Part4.IsTree Finset.univ T ∧
        Part4.IsGood (bgsFlagData hs v hv_nonzero) T}) :=
    Part4.prop_parity (bgsFlagData hs v hv_nonzero) (bgsHeightPartition hs v hv_nonzero)
  have hodd_trees : Odd ((Part3.allTrees (Finset.univ : Finset (Fin M))).filter
      (Part3.IsGoodTree sys)).card := by
    have hcard_eq : ((Part3.allTrees (Finset.univ : Finset (Fin M))).filter
        (Part3.IsGoodTree sys)).card =
        Fintype.card {T : Finset (Finset (Fin M)) // Part4.IsTree Finset.univ T ∧
          Part4.IsGood (bgsFlagData hs v hv_nonzero) T} := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨T, hT⟩ => by
            have hT' := Finset.mem_filter.mp hT
            have hIsTree3 := (Part3.mem_allTrees_iff ⟨s - 1, by simp [M]⟩).mp hT'.1
            have hIsTree4 := part3IsTree_iff_part4IsTree.mp hIsTree3
            exact ⟨T, hIsTree4, (isGoodTree_iff_isGood hs v hv_nonzero hIsTree4).mp hT'.2⟩
          invFun := fun ⟨T, hT, hgood⟩ =>
            ⟨T, Finset.mem_filter.mpr
              ⟨(Part3.mem_allTrees_iff ⟨s - 1, by simp [M]⟩).mpr
                 (part3IsTree_iff_part4IsTree.mpr hT),
               (isGoodTree_iff_isGood hs v hv_nonzero hT).mpr hgood⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    rwa [hcard_eq]
  have hfull := Part3.full_label_set_valuation sys tr s (by omega) htr_one hzero
    (Finset.univ : Finset (Fin M)) (by simp [M]) hclass hodd_trees
  dsimp only at hfull
  rw [← hL_eq Finset.univ (by simp [M]; exact Nat.one_le_pow _ 2 (by omega))] at hfull
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_univ : padicValRat 2 (Lpoly.coeff Finset.univ) = (M - 1 : ℤ) := by
    simpa [M] using hfull.2
  have hne_univ : Lpoly.coeff Finset.univ ≠ 0 := hfull.1
  have hproper : ∀ S : Finset (Fin M), 1 ≤ S.card → S.card < M →
      Lpoly.coeff S = 0 ∨ (S.card : ℤ) ≤ padicValRat 2 (Lpoly.coeff S) := by
    intro S hS_pos hS_lt
    rw [hL_eq S hS_pos]
    exact Part3.proper_label_set_valuation sys tr s hs htr_st S hS_pos hS_lt
  -- Now show `Fpoly.coeff Finset.univ ≠ 0` using 2-adic valuation on `hpart`!
  let π₀ : Finpartition (Finset.univ : Finset (Fin M)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hπ₀_val : ∏ S ∈ π₀.parts, Lpoly.coeff S = Lpoly.coeff Finset.univ := by
    simp [π₀, Finpartition.indiscrete_parts]
  have hother_ge : ∀ π : Finpartition (Finset.univ : Finset (Fin M)), π ≠ π₀ →
      (∏ S ∈ π.parts, Lpoly.coeff S) = 0 ∨
        (M : ℤ) ≤ padicValRat 2 (∏ S ∈ π.parts, Lpoly.coeff S) := by
    intro π hne
    by_cases hzero_part : ∃ S ∈ π.parts, Lpoly.coeff S = 0
    · left
      rcases hzero_part with ⟨S, hS, hS0⟩
      exact Finset.prod_eq_zero hS hS0
    · right
      push Not at hzero_part
      have hcard_lt : ∀ S ∈ π.parts, S.card < M := by
        intro S hS
        have hle := Finset.card_le_univ S
        rcases eq_or_lt_of_le (show S.card ≤ M by simpa using hle) with h | h
        · exfalso
          apply hne
          have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h)
          ext T
          simp only [π₀, Finpartition.indiscrete_parts, Finset.mem_singleton]
          constructor
          · intro hT
            by_contra hTne
            have hdisj : Disjoint T Finset.univ := by
              rw [← hSuniv]
              exact π.disjoint hT hS (fun hTS => hTne (hTS ▸ hSuniv))
            rw [Finset.disjoint_left] at hdisj
            exact π.ne_bot hT
              (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hdisj hx (Finset.mem_univ x))
          · rintro rfl; exact hSuniv ▸ hS
        · exact h
      have hval_S : ∀ S ∈ π.parts, (S.card : ℤ) ≤ padicValRat 2 (Lpoly.coeff S) := by
        intro S hS
        have hpos : 1 ≤ S.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hS))
        rcases hproper S hpos (hcard_lt S hS) with h0 | hval
        · exact absurd h0 (hzero_part S hS)
        · exact hval
      have hprod_aux : ∀ Q : Finset (Finset (Fin M)),
          (∀ S ∈ Q, Lpoly.coeff S ≠ 0) →
          padicValRat 2 (∏ S ∈ Q, Lpoly.coeff S) =
            ∑ S ∈ Q, padicValRat 2 (Lpoly.coeff S) := by
        intro Q hQ
        induction Q using Finset.induction with
        | empty => simp
        | @insert S P hS ih =>
          rw [Finset.prod_insert hS, Finset.sum_insert hS, padicValRat.mul]
          · rw [ih (fun T hT => hQ T (Finset.mem_insert_of_mem hT))]
          · exact hQ S (Finset.mem_insert_self _ _)
          · exact Finset.prod_ne_zero_iff.mpr fun T hT => hQ T (Finset.mem_insert_of_mem hT)
      have hprod_val := hprod_aux π.parts hzero_part
      rw [hprod_val]
      have hsum_card : ∑ S ∈ π.parts, (S.card : ℤ) = (M : ℤ) := by
        norm_cast
        simpa [M] using π.sum_card_parts
      calc (M : ℤ) = ∑ S ∈ π.parts, (S.card : ℤ) := hsum_card.symm
        _ ≤ ∑ S ∈ π.parts, padicValRat 2 (Lpoly.coeff S) :=
          Finset.sum_le_sum fun S hS => hval_S S hS
  -- Combine π₀ with the rest of the partitions!
  let rest := ∑ π ∈ Finset.univ.erase π₀, ∏ S ∈ π.parts, Lpoly.coeff S
  have hF_split : Fpoly.coeff Finset.univ = Lpoly.coeff Finset.univ + rest := by
    rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ π₀), hπ₀_val]
  have hF_ne : Fpoly.coeff Finset.univ ≠ 0 := by
    intro h0
    have hrest_eq : rest = -(Lpoly.coeff Finset.univ) := by linarith
    have hrest_ne : rest ≠ 0 := by rw [hrest_eq]; exact neg_ne_zero.mpr hne_univ
    have hrest_val : padicValRat 2 rest = (M - 1 : ℤ) := by
      rw [hrest_eq, padicValRat.neg, hval_univ]
    -- On the other hand, every nonzero term in `rest` has `padicValRat 2 ≥ M`,
    -- so `rest` is divisible by `2^M` in `ℤ_(2)`!
    have hsum_ge : ∀ (P : Finset (Finpartition (Finset.univ : Finset (Fin M)))),
        (∀ π ∈ P, π ≠ π₀) →
        (∑ π ∈ P, ∏ S ∈ π.parts, Lpoly.coeff S) = 0 ∨
          (M : ℤ) ≤ padicValRat 2 (∑ π ∈ P, ∏ S ∈ π.parts, Lpoly.coeff S) := by
      intro P hP
      induction P using Finset.induction with
      | empty => left; simp
      | @insert π P hπ ih =>
        rw [Finset.sum_insert hπ]
        rcases hother_ge π (hP π (Finset.mem_insert_self _ _)) with h1 | hv1
        · rw [h1, zero_add]
          exact ih fun π' hπ' => hP π' (Finset.mem_insert_of_mem hπ')
        · rcases ih (fun π' hπ' => hP π' (Finset.mem_insert_of_mem hπ')) with h2 | hv2
          · rw [h2, add_zero]; right; exact hv1
          · by_cases hsum0 : (∏ S ∈ π.parts, Lpoly.coeff S) +
                ∑ π' ∈ P, ∏ S ∈ π'.parts, Lpoly.coeff S = 0
            · left; exact hsum0
            · right
              exact le_trans (le_min hv1 hv2) (padicValRat.min_le_padicValRat_add hsum0)
    rcases hsum_ge (Finset.univ.erase π₀) (fun _ h => (Finset.mem_erase.mp h).1) with h0' | hv
    · exact hrest_ne h0'
    · dsimp only [rest] at hrest_val
      rw [hrest_val] at hv
      omega
  exact Part1.certificate_realization hcard J0 v η hF_ne

end Bridge

end Arxiv.«2607.08630»
