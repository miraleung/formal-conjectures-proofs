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
public import Mathlib

/-!
# Balister–Győri–Schelp Conjecture — Part2

Signed translation matrices and even-flag factorization.
-/

@[expose] public section

namespace Arxiv.«2607.08630»

namespace Part2


open scoped BigOperators Matrix

section SignedTranslations

/-- Sign map $(-1)^c \in \mathbb{Q}$ for $c \in \mathbb{F}_2$. -/
def sgnPow (c : ZMod 2) : ℚ := if c = 0 then 1 else -1

@[local simp]
lemma sgnPow_zero : sgnPow 0 = 1 := rfl

@[local simp]
lemma sgnPow_one : sgnPow 1 = -1 := by decide

lemma sgnPow_add (a b : ZMod 2) : sgnPow (a + b) = sgnPow a * sgnPow b := by
  fin_cases a <;> fin_cases b <;> simp [sgnPow] <;> decide

@[local simp]
lemma sgnPow_sq (a : ZMod 2) : sgnPow a * sgnPow a = 1 := by
  fin_cases a <;> simp [sgnPow] <;> decide

@[local simp]
lemma sgnPow_neg (a : ZMod 2) : sgnPow (-a) = sgnPow a := by
  fin_cases a <;> simp [sgnPow] <;> decide

lemma sgnPow_eq_neg_one_pow (a : ZMod 2) : sgnPow a = (-1 : ℚ) ^ a.val := by
  fin_cases a <;> simp [sgnPow] <;> decide

/-- Signed translation matrix $W(a, \beta)$ on $\mathbb{F}_2^s$ with entries
$W(a, \beta)_{x, y} = (-1)^{\beta(x)}$ if $y = x + a$ and $0$ otherwise. -/
def W (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  fun x y => if y = x + a then sgnPow (β x) else 0

lemma W_apply (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x y : 𝔽₂ s) :
    W s a β x y = if y = x + a then sgnPow (β x) else 0 := rfl

lemma W_zero (s : ℕ) : W s 0 0 = 1 := by
  ext x y
  simp [W, Matrix.one_apply, eq_comm]

lemma W_diag_zero {s : ℕ} {a : 𝔽₂ s} (ha : a ≠ 0) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2)
    (x : 𝔽₂ s) : W s a β x x = 0 := by
  simp only [W, ite_eq_right_iff]
  intro h
  exfalso
  apply ha
  have h' : x + a = x + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

private lemma f2_add_self {s : ℕ} (a : 𝔽₂ s) : a + a = 0 := by
  ext i
  have h : (2 : ZMod 2) = 0 := rfl
  rw [Pi.add_apply, Pi.zero_apply, ← two_smul (ZMod 2) (a i), smul_eq_mul, h, zero_mul]

lemma W_skew {s : ℕ} {a : 𝔽₂ s} {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hβ : β a = 1) :
    (W s a β)ᵀ = - W s a β := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, W]
  have hiff : x = y + a ↔ y = x + a := by
    constructor <;> intro h
    · rw [h, add_assoc, f2_add_self, add_zero]
    · rw [h, add_assoc, f2_add_self, add_zero]
  by_cases hy : y = x + a
  · have hx : x = y + a := hiff.mpr hy
    rw [if_pos hx, if_pos hy, hy, map_add, hβ, sgnPow_add, sgnPow_one]
    ring
  · have hx : x ≠ y + a := mt hiff.mp hy
    rw [if_neg hx, if_neg hy, neg_zero]

/-- Symplectic/bilinear form on $\mathbb{F}_2^s \times (\mathbb{F}_2^s)^*$ given by
$\langle (a, \beta), (c, \gamma) \rangle = \beta(c) + \gamma(a)$. -/
def form {s : ℕ} (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) : ZMod 2 :=
  κ.2 κ'.1 + κ'.2 κ.1

lemma form_symm {s : ℕ} (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ κ' = form κ' κ :=
  add_comm _ _

lemma form_self {s : ℕ} (κ : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ κ = 0 := by
  simp only [form]
  generalize κ.2 κ.1 = y
  fin_cases y <;> decide

lemma form_add_left {s : ℕ} (κ₁ κ₂ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form (κ₁ + κ₂) κ' = form κ₁ κ' + form κ₂ κ' := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_add_right {s : ℕ} (κ κ₁' κ₂' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ (κ₁' + κ₂') = form κ κ₁' + form κ κ₂' := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_smul_left {s : ℕ} (r : ZMod 2)
    (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form (r • κ) κ' = r * form κ κ' := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, map_smul]
  ring

lemma form_smul_right {s : ℕ} (r : ZMod 2)
    (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ (r • κ') = r * form κ κ' := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, map_smul]
  ring

/-- Lemma `lem:calculus` (i): product of two signed translations. -/
lemma W_mul (s : ℕ) (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W s a β * W s c γ = (sgnPow (γ a)) • W s (a + c) (β + γ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, W]
  have hsum : (∑ z : 𝔽₂ s, (if z = x + a then sgnPow (β x) else 0) *
      (if y = z + c then sgnPow (γ z) else 0)) =
      if y = (x + a) + c then sgnPow (β x) * sgnPow (γ (x + a)) else 0 := by
    rw [Finset.sum_eq_single (x + a)]
    · simp
    · intro z _ hz
      simp [hz]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum, add_assoc]
  by_cases hy : y = x + (a + c)
  · rw [if_pos hy, if_pos hy, map_add, sgnPow_add, LinearMap.add_apply, sgnPow_add]
    ring
  · rw [if_neg hy, if_neg hy, mul_zero]

/-- Lemma `lem:calculus` (ii): commutation relation for scaled signed translations. -/
lemma W_comm (s : ℕ) (c1 c2 : ℚ) (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    (c1 • W s a β) * (c2 • W s c γ) =
      (sgnPow (form (a, β) (c, γ))) • ((c2 • W s c γ) * (c1 • W s a β)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, W_mul, Matrix.smul_mul, Matrix.mul_smul, W_mul]
  rw [add_comm c a, add_comm γ β]
  simp only [smul_smul, form]
  congr 1
  rw [sgnPow_add]
  calc
    c1 * (c2 * sgnPow (γ a))
        = sgnPow (γ a) * (sgnPow (β c) * sgnPow (β c)) * (c2 * c1) := by
          rw [sgnPow_sq, mul_one]; ring
    _ = sgnPow (β c) * sgnPow (γ a) * (c2 * (c1 * sgnPow (β c))) := by ring

/-- Lemma `lem:calculus` (iii): trace of a signed translation. -/
lemma W_trace (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    (W s a β).trace = if a = 0 ∧ β = 0 then (2 ^ s : ℚ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hβ : β = 0
    · subst hβ
      rw [if_pos ⟨rfl, rfl⟩, W_zero, Matrix.trace_one]
      simp [ZMod.card]
    · rw [if_neg (by simp [hβ])]
      have hex : ∃ x₀ : 𝔽₂ s, β x₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hβ
        apply LinearMap.ext
        intro x
        exact h x
      rcases hex with ⟨x₀, hx₀⟩
      have hx₀_one : β x₀ = 1 := by
        generalize hy : β x₀ = y at hx₀
        fin_cases y
        · exact absurd rfl hx₀
        · rfl
      have htr : (W s 0 β).trace = ∑ x : 𝔽₂ s, sgnPow (β x) := by
        simp [Matrix.trace, W]
      have hneg : ∑ x : 𝔽₂ s, sgnPow (β x) = - ∑ x : 𝔽₂ s, sgnPow (β x) := by
        calc
          ∑ x : 𝔽₂ s, sgnPow (β x)
              = ∑ x : 𝔽₂ s, sgnPow (β (x + x₀)) := by
                exact (Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun _ => rfl).symm
          _ = ∑ x : 𝔽₂ s, - sgnPow (β x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [map_add, hx₀_one, sgnPow_add, sgnPow_one, mul_neg_one]
          _ = - ∑ x : 𝔽₂ s, sgnPow (β x) := by rw [Finset.sum_neg_distrib]
      rw [htr]
      linarith
  · rw [if_neg (by simp [ha]), Matrix.trace]
    simp only [Matrix.diag_apply]
    exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x

end SignedTranslations

section EvenFlag

local instance (priority := high) : AddCommGroup (ZMod 2) :=
  (ZMod.instField 2).toAddCommGroup

lemma finrank_f2 (s : ℕ) : Module.finrank (ZMod 2) (𝔽₂ s) = s := by
  simp

lemma card_quotient_f2 {s : ℕ} (K : Submodule (ZMod 2) (𝔽₂ s)) :
    Fintype.card (𝔽₂ s ⧸ K) = 2 ^ (Module.finrank (ZMod 2) (𝔽₂ s ⧸ K)) := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := 𝔽₂ s ⧸ K)
  simpa [ZMod.card] using h

lemma exists_even_coset {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (j : ℕ) (hj : j < s) (K : Submodule (ZMod 2) (𝔽₂ s))
    (hdim : Module.finrank (ZMod 2) K = j)
    (heven : open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card) :
    ∃ x : 𝔽₂ s, x ∉ K ∧
      open Classical in
      Even (Finset.univ.filter fun i => v i ∈ K ⊔ Submodule.span (ZMod 2) {x}).card := by
  classical
  let S : Finset (Fin (2 ^ (s - 1))) := Finset.univ.filter fun i => v i ∉ K
  have hS_add : (Finset.univ.filter fun i => v i ∈ K).card + S.card = 2 ^ (s - 1) := by
    have hunion : (Finset.univ.filter fun i => v i ∈ K) ∪ S = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      tauto
    have hdisj : Disjoint (Finset.univ.filter fun i => v i ∈ K) S := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, S] at hi₁ hi₂
      exact hi₂.2 hi₁.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hM_even : Even (2 ^ (s - 1)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hs)
    rw [hk, pow_succ, mul_comm]
    exact even_two_mul _
  have hS_even : Even S.card := by
    rcases heven with ⟨a, ha⟩
    rcases hM_even with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    omega
  let Q := 𝔽₂ s ⧸ K
  have hdimQ : Module.finrank (ZMod 2) Q = s - j := by
    change Module.finrank (ZMod 2) (𝔽₂ s ⧸ K) = s - j
    have h := Submodule.finrank_quotient_add_finrank K
    rw [hdim, finrank_f2] at h
    omega
  have hcardQ : Fintype.card Q = 2 ^ (s - j) := by
    rw [card_quotient_f2 K, hdimQ]
  let nzQ : Finset Q := Finset.univ.erase 0
  have hnzQ_card : nzQ.card = 2 ^ (s - j) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardQ]
  have hnzQ_odd : Odd nzQ.card := by
    rw [hnzQ_card]
    have hpos : 1 ≤ s - j := Nat.sub_pos_of_lt hj
    have hev : Even (2 ^ (s - j)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hk, pow_succ, mul_comm]
      exact even_two_mul _
    rcases hev with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      have : 0 < 2 ^ (s - j) := pow_pos (by decide) _
      omega
    refine ⟨m - 1, ?_⟩
    omega
  have hpart : S.card = ∑ q ∈ nzQ, (S.filter fun i => K.mkQ (v i) = q).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, nzQ, Finset.mem_erase,
        Finset.mem_univ, and_true, S]
      constructor
      · intro hi
        refine ⟨K.mkQ (v i), ?_, hi, rfl⟩
        intro hzero
        exact hi.2 ((Submodule.Quotient.mk_eq_zero K).mp hzero)
      · rintro ⟨q, _, hi, _⟩
        exact hi
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
  have hex_q : ∃ q ∈ nzQ, Even (S.filter fun i => K.mkQ (v i) = q).card := by
    by_contra hnone
    push Not at hnone
    have hmod : S.card % 2 = (∑ _q ∈ nzQ, 1) % 2 := by
      rw [hpart, Finset.sum_nat_mod]
      have hsum : (∑ q ∈ nzQ, (S.filter fun i => K.mkQ (v i) = q).card % 2) =
          ∑ _q ∈ nzQ, 1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hnone q hq))
      rw [hsum, Finset.sum_nat_mod]
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hmod
    rw [Nat.even_iff.mp hS_even, Nat.odd_iff.mp hnzQ_odd] at hmod
    omega
  rcases hex_q with ⟨q₀, hq₀_mem, hq₀_even⟩
  obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective K q₀
  have hx_not : x ∉ K := by
    intro hxK
    have hq0 : q₀ = 0 := by
      rw [← hx_eq]
      exact (Submodule.Quotient.mk_eq_zero K).mpr hxK
    exact (Finset.mem_erase.mp hq₀_mem).1 hq0
  refine ⟨x, hx_not, ?_⟩
  let K' := K ⊔ Submodule.span (ZMod 2) {x}
  have hmem_K' : ∀ u : 𝔽₂ s, u ∈ K' ↔ u ∈ K ∨ K.mkQ u = q₀ := by
    intro u
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨k, hk, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; left; simpa using hk
      · have hc1 : c = 1 := by
          generalize hy : c = y at hc
          fin_cases y
          · exact absurd rfl hc
          · rfl
        subst hc1
        right
        simp only [one_smul, map_add, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero K).mpr hk, zero_add]
        exact hx_eq
    · rintro (hu | hq)
      · exact ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩
      · have hsub : u - x ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K, Submodule.Quotient.mk_sub]
          change K.mkQ u - K.mkQ x = 0
          rw [hq, ← hx_eq, ← Submodule.mkQ_apply, sub_self]
        refine ⟨u - x, hsub, x, Submodule.subset_span (Set.mem_singleton x), ?_⟩
        abel
  have hfilter : (Finset.univ.filter fun i => v i ∈ K') =
      (Finset.univ.filter fun i => v i ∈ K) ∪
        (S.filter fun i => K.mkQ (v i) = q₀) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, S]
    rw [hmem_K']
    tauto
  have hdisj : Disjoint (Finset.univ.filter fun i => v i ∈ K)
      (S.filter fun i => K.mkQ (v i) = q₀) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, S] at hi₁ hi₂
    exact hi₂.1.2 hi₁.2
  rw [hfilter, Finset.card_union_of_disjoint hdisj]
  exact heven.add hq₀_even

lemma finrank_sup_span_singleton {s : ℕ} (K : Submodule (ZMod 2) (𝔽₂ s))
    {x : 𝔽₂ s} (hx : x ∉ K) :
    Module.finrank (ZMod 2) ↥(K ⊔ Submodule.span (ZMod 2) {x}) =
      Module.finrank (ZMod 2) K + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ K.zero_mem)
  have hinf : K ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hyK, hyspan⟩ := Submodule.mem_inf.mp hy
    rw [Submodule.mem_span_singleton] at hyspan
    rcases hyspan with ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; simp
    · have hc1 : c = 1 := by
        generalize hy : c = y at hc
        fin_cases y
        · exact absurd rfl hc
        · rfl
      subst hc1; exfalso; apply hx; simpa using hyK
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) = 1 :=
    finrank_span_singleton hx0
  have h := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod 2) {x})
  rw [hinf, finrank_bot, add_zero, hspan_dim] at h
  exact h

noncomputable def evenFlagStep {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (j : ℕ) (hj : j < s)
    (K : { K : Submodule (ZMod 2) (𝔽₂ s) //
      Module.finrank (ZMod 2) K = j ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card }) :
    { K' : Submodule (ZMod 2) (𝔽₂ s) //
      K.1 ≤ K' ∧ Module.finrank (ZMod 2) K' = j + 1 ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K').card } :=
  let h := exists_even_coset hs v j hj K.1 K.2.1 K.2.2
  let x := Classical.choose h
  let hx := Classical.choose_spec h
  ⟨K.1 ⊔ Submodule.span (ZMod 2) {x}, le_sup_left,
    by rw [finrank_sup_span_singleton K.1 hx.1, K.2.1], hx.2⟩

noncomputable def evenFlagRec {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    (j : ℕ) → j ≤ s → { K : Submodule (ZMod 2) (𝔽₂ s) //
      Module.finrank (ZMod 2) K = j ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card }
  | 0, _ => ⟨⊥, finrank_bot _ _, by
      classical
      have hempty :
          (Finset.univ.filter fun i => v i ∈ (⊥ : Submodule (ZMod 2) (𝔽₂ s))) = ∅ := by
        ext i
        simp [Submodule.mem_bot, hv_nonzero i]
      rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩⟩
  | j + 1, hj =>
    let prev := evenFlagRec hs v hv_nonzero j (Nat.le_of_succ_le hj)
    let step := evenFlagStep hs v j (Nat.lt_of_succ_le hj) prev
    ⟨step.1, step.2.2.1, step.2.2.2⟩

/-- An even flag $H_0 \subset H_1 \subset \dots \subset H_s$ of $\mathbb{F}_2^s$
for a list of nonzero vectors $v : \mathrm{Fin}(2^{s-1}) \to \mathbb{F}_2^s$. -/
noncomputable def evenFlag {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Fin (s + 1) → Submodule (ZMod 2) (𝔽₂ s) :=
  fun j => (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).1

lemma evenFlag_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    evenFlag hs v hv_nonzero 0 = ⊥ := rfl

lemma evenFlag_finrank {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    Module.finrank (ZMod 2) (evenFlag hs v hv_nonzero j) = j.1 :=
  (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).2.1

lemma evenFlag_top {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    evenFlag hs v hv_nonzero (Fin.last s) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [evenFlag_finrank, Fin.val_last, finrank_f2]

lemma evenFlag_step_le {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin s) :
    evenFlag hs v hv_nonzero j.castSucc ≤ evenFlag hs v hv_nonzero j.succ := by
  show (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.castSucc.2)).1 ≤
    (evenFlagRec hs v hv_nonzero (j.1 + 1) (Nat.le_of_lt_succ j.succ.2)).1
  exact (evenFlagStep hs v j.1 j.2
    (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_succ_le j.2))).2.1

lemma evenFlag_monotone {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Monotone (evenFlag hs v hv_nonzero) := by
  intro i j hij
  have h : ∀ d : ℕ, ∀ a : Fin (s + 1), (ha : a.1 + d ≤ s) →
      evenFlag hs v hv_nonzero a ≤
        evenFlag hs v hv_nonzero ⟨a.1 + d, Nat.lt_succ_of_le ha⟩ := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have hlt : a.1 + d < s := by omega
      have h1 := ih a (Nat.le_of_succ_le ha)
      have h2 := evenFlag_step_le hs v hv_nonzero ⟨a.1 + d, hlt⟩
      exact h1.trans h2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  have hle : i.1 + d ≤ s := by
    have := j.2
    omega
  have hres := h d i hle
  have heq : (⟨i.1 + d, Nat.lt_succ_of_le hle⟩ : Fin (s + 1)) = j := by
    ext; exact hd.symm
  rwa [heq] at hres

open Classical in
lemma evenFlag_even {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    Even (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j).card :=
  (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).2.2

/-- Given any flag `H` with `H 0 = ⊥`, `H.castSucc ≤ H.succ`, and `finrank (H j) = j`,
we can extract an adapted basis `e : Basis (Fin s) (ZMod 2) (𝔽₂ s)` with
`e j ∈ H j.succ` and `e j ∉ H j.castSucc`. -/
lemma exists_in_layer {s : ℕ} (H : Fin (s + 1) → Submodule (ZMod 2) (𝔽₂ s))
    (hstep : ∀ j : Fin s, H j.castSucc ≤ H j.succ)
    (hdim : ∀ j : Fin (s + 1), Module.finrank (ZMod 2) (H j) = j.1)
    (j : Fin s) :
    ∃ x : 𝔽₂ s, x ∈ H j.succ ∧ x ∉ H j.castSucc := by
  by_contra h
  push Not at h
  have heq : H j.succ = H j.castSucc := le_antisymm h (hstep j)
  have hd := congrArg (fun M : Submodule (ZMod 2) (𝔽₂ s) => Module.finrank (ZMod 2) M) heq
  rw [hdim j.succ, hdim j.castSucc] at hd
  simp only [Fin.val_succ, Fin.val_castSucc] at hd
  omega

/-- Adapted vector family for an even flag. -/
noncomputable def flagVecs {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Fin s → 𝔽₂ s :=
  fun j => Classical.choose
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)

lemma flagVecs_mem {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    flagVecs hs v hv_nonzero j ∈ evenFlag hs v hv_nonzero j.succ :=
  (Classical.choose_spec
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)).1

lemma flagVecs_not_mem {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    flagVecs hs v hv_nonzero j ∉ evenFlag hs v hv_nonzero j.castSucc :=
  (Classical.choose_spec
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)).2

lemma flagVecs_linearIndependent {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    LinearIndependent (ZMod 2) (flagVecs hs v hv_nonzero) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let T : Finset (Fin s) := Finset.univ.filter fun j => c j ≠ 0
  have hT : T.Nonempty := by
    rcases hne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let m := T.max' hT
  have hm_mem : m ∈ T := Finset.max'_mem T hT
  have hcm : c m = 1 := by
    have hcm_ne := (Finset.mem_filter.mp hm_mem).2
    generalize hy : c m = y at hcm_ne
    fin_cases y
    · exact absurd rfl hcm_ne
    · rfl
  have hrest : ∀ j : Fin s, j ≠ m →
      c j • flagVecs hs v hv_nonzero j ∈ evenFlag hs v hv_nonzero m.castSucc := by
    intro j hjm
    by_cases hj_lt : j < m
    · apply Submodule.smul_mem
      apply evenFlag_monotone hs v hv_nonzero
      · show j.succ ≤ m.castSucc
        exact Fin.le_def.mpr hj_lt
      · exact flagVecs_mem hs v hv_nonzero j
    · have hm_lt : m < j := lt_of_le_of_ne (not_lt.mp hj_lt) hjm.symm
      have hj_zero : c j = 0 := by
        by_contra hcj
        have hle := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        exact absurd hm_lt (not_lt.mpr hle)
      rw [hj_zero, zero_smul]
      exact Submodule.zero_mem _
  have hsum_mem : (∑ j ∈ Finset.univ.erase m, c j • flagVecs hs v hv_nonzero j) ∈
      evenFlag hs v hv_nonzero m.castSucc :=
    Submodule.sum_mem _ fun j hj => hrest j (Finset.mem_erase.mp hj).1
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j => c j • flagVecs hs v hv_nonzero j) (Finset.mem_univ m)
  rw [hc, hcm, one_smul] at hsplit
  have heq : flagVecs hs v hv_nonzero m =
      - ∑ j ∈ Finset.univ.erase m, c j • flagVecs hs v hv_nonzero j :=
    eq_neg_of_add_eq_zero_left hsplit
  apply flagVecs_not_mem hs v hv_nonzero m
  rw [heq]
  exact Submodule.neg_mem _ hsum_mem

/-- Basis of $\mathbb{F}_2^s$ adapted to the even flag `evenFlag hs v hv_nonzero`. -/
noncomputable def adaptedBasis {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Module.Basis (Fin s) (ZMod 2) (𝔽₂ s) :=
  letI : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (flagVecs_linearIndependent hs v hv_nonzero)
    (by simp)

lemma adaptedBasis_apply {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    adaptedBasis hs v hv_nonzero j = flagVecs hs v hv_nonzero j := by
  let _ : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  rw [adaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Dual functionals $e_j^* \in (\mathbb{F}_2^s)^*$ of the adapted basis. -/
noncomputable def adaptedDual {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin s) : 𝔽₂ s →ₗ[ZMod 2] ZMod 2 :=
  (adaptedBasis hs v hv_nonzero).coord j

lemma evenFlag_eq_span {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    evenFlag hs v hv_nonzero j =
      Submodule.span (ZMod 2)
        ((adaptedBasis hs v hv_nonzero) '' {i : Fin s | i.1 < j.1}) := by
  classical
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    rw [adaptedBasis_apply]
    apply evenFlag_monotone hs v hv_nonzero (show i.succ ≤ j from Fin.le_def.mpr hi)
    exact flagVecs_mem hs v hv_nonzero i
  · rw [evenFlag_finrank]
    have hli := (adaptedBasis hs v hv_nonzero).linearIndependent.comp
      (Subtype.val : {i : Fin s | i.1 < j.1} → Fin s) Subtype.val_injective
    have hsp : Submodule.span (ZMod 2)
        ((adaptedBasis hs v hv_nonzero) '' {i : Fin s | i.1 < j.1}) =
        Submodule.span (ZMod 2)
          (Set.range (adaptedBasis hs v hv_nonzero ∘
            (Subtype.val : {i : Fin s | i.1 < j.1} → Fin s))) := by
      congr 1; ext x; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_subtype]
    have hj_le : j.1 ≤ s := Nat.le_of_lt_succ j.2
    have hbij : (Finset.univ.filter fun i : Fin s => i.1 < j.1).card = j.1 := by
      have hmap : (Finset.univ : Finset (Fin j.1)).map
          ⟨fun x : Fin j.1 => Fin.castLE hj_le x,
            fun a b h => Fin.ext (by simpa using Fin.ext_iff.mp h)⟩ =
          Finset.univ.filter fun i : Fin s => i.1 < j.1 := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      rw [← hmap, Finset.card_map, Finset.card_fin]
    exact hbij

lemma mem_evenFlag_iff_dual {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) (u : 𝔽₂ s) :
    u ∈ evenFlag hs v hv_nonzero j ↔
      ∀ m : Fin s, j.1 ≤ m.1 → adaptedDual hs v hv_nonzero m u = 0 := by
  let e := adaptedBasis hs v hv_nonzero
  have hu_repr : u = ∑ i : Fin s, e.equivFun u i • e i := (e.sum_equivFun u).symm
  constructor
  · intro hu m hm
    rw [evenFlag_eq_span hs v hv_nonzero j] at hu
    have hsp : Submodule.span (ZMod 2) (e '' {i : Fin s | i.1 < j.1}) =
        Submodule.span (ZMod 2) (Set.range fun i : {i : Fin s | i.1 < j.1} => e i.1) := by
      congr 1; ext x; simp
    rw [hsp, Finsupp.mem_span_range_iff_exists_finsupp] at hu
    rcases hu with ⟨c, hc⟩
    rw [← hc]
    simp only [adaptedDual, map_finsuppSum, map_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hne : m ≠ i.1 := fun h => by
      have hi : i.1.1 < j.1 := i.2
      rw [← h] at hi
      omega
    dsimp only
    rw [Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply, if_neg (Ne.symm hne), mul_zero]
  · intro hzero
    rw [evenFlag_eq_span hs v hv_nonzero j, hu_repr]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.1 < j.1
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · have hle : j.1 ≤ i.1 := not_lt.mp hi
      rw [show e.equivFun u i = adaptedDual hs v hv_nonzero i u from rfl, hzero i hle, zero_smul]
      exact Submodule.zero_mem _

private lemma exists_dual_ne_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {u : 𝔽₂ s} (hu : u ≠ 0) :
    ∃ j : Fin s, adaptedDual hs v hv_nonzero j u ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  have hu_repr : (∑ j : Fin s, adaptedDual hs v hv_nonzero j u •
      adaptedBasis hs v hv_nonzero j) = u :=
    (adaptedBasis hs v hv_nonzero).sum_equivFun u
  rw [← hu_repr]
  exact Finset.sum_eq_zero fun j _ => by
    rw [h j, zero_smul]

/-- Height of a nonzero vector $u \in \mathbb{F}_2^s$ with respect to the adapted basis:
the largest index $j$ with $e_j^*(u) \ne 0$. -/
noncomputable def height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) : Fin s :=
  open Classical in
  (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0).max'
    (by
      rcases exists_dual_ne_zero hs v hv_nonzero hu with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

lemma adaptedDual_height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) :
    adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u = 1 := by
  classical
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0)
    (by
      rcases exists_dual_ne_zero hs v hv_nonzero hu with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hne : adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u ≠ 0 :=
    (Finset.mem_filter.mp hmem).2
  generalize hy : adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u = y at hne
  fin_cases y
  · exact absurd rfl hne
  · rfl

/-- Equation `eq:vanish`: $e_m^*(u) = 0$ whenever $m > h(u)$. -/
lemma adaptedDual_vanish_gt {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) (m : Fin s)
    (hm : height hs v hv_nonzero u hu < m) :
    adaptedDual hs v hv_nonzero m u = 0 := by
  classical
  by_contra hne
  have hle := Finset.le_max'
    (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0)
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
  exact absurd hm (not_lt.mpr hle)

/-- Equation `eq:sameheight`: if $h(u) = h(w)$ then $e_m^*(u + w) = 0$ for all $m \ge h(u)$. -/
lemma adaptedDual_same_height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {u w : 𝔽₂ s} (hu : u ≠ 0) (hw : w ≠ 0)
    (hh : height hs v hv_nonzero u hu = height hs v hv_nonzero w hw)
    (m : Fin s) (hm : height hs v hv_nonzero u hu ≤ m) :
    adaptedDual hs v hv_nonzero m (u + w) = 0 := by
  rw [map_add]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [adaptedDual_height hs v hv_nonzero u hu, hh,
      adaptedDual_height hs v hv_nonzero w hw]
    rfl
  · rw [adaptedDual_vanish_gt hs v hv_nonzero u hu m hlt,
      adaptedDual_vanish_gt hs v hv_nonzero w hw m (hh ▸ hlt), add_zero]

lemma height_eq_iff_mem_layer {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) (j : Fin s) :
    height hs v hv_nonzero u hu = j ↔
      u ∈ evenFlag hs v hv_nonzero j.succ ∧ u ∉ evenFlag hs v hv_nonzero j.castSucc := by
  classical
  rw [mem_evenFlag_iff_dual, mem_evenFlag_iff_dual]
  simp only [Fin.val_succ, Fin.val_castSucc, not_forall]
  constructor
  · rintro rfl
    refine ⟨fun m hm => adaptedDual_vanish_gt hs v hv_nonzero u hu m hm, ?_⟩
    refine ⟨height hs v hv_nonzero u hu, le_rfl, ?_⟩
    rw [adaptedDual_height]
    decide
  · rintro ⟨hgt, m₀, hm₀_ge, hm₀_ne⟩
    apply le_antisymm
    · by_contra hnot
      have hlt : j < height hs v hv_nonzero u hu := not_le.mp hnot
      have h0 := hgt (height hs v hv_nonzero u hu) hlt
      rw [adaptedDual_height] at h0
      exact one_ne_zero h0
    · exact le_trans (Fin.le_def.mpr hm₀_ge) (Finset.le_max' _ m₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀_ne⟩))

/-- Every layer of the even flag contains an even number of $v_i$'s. -/
lemma even_height_count {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    open Classical in
    Even (Finset.univ.filter fun i =>
      height hs v hv_nonzero (v i) (hv_nonzero i) = j).card := by
  classical
  have hpart : (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.succ) =
      (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.castSucc) ∪
        (Finset.univ.filter fun i =>
          height hs v hv_nonzero (v i) (hv_nonzero i) = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rw [height_eq_iff_mem_layer]
    constructor
    · intro hi
      by_cases hic : v i ∈ evenFlag hs v hv_nonzero j.castSucc
      · left; exact hic
      · right; exact ⟨hi, hic⟩
    · rintro (hi | ⟨hi, _⟩)
      · exact evenFlag_step_le hs v hv_nonzero j hi
      · exact hi
  have hdisj : Disjoint
      (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.castSucc)
      (Finset.univ.filter fun i =>
        height hs v hv_nonzero (v i) (hv_nonzero i) = j) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    rw [height_eq_iff_mem_layer] at hi₂
    exact hi₂.2.2 hi₁.2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have he1 := evenFlag_even hs v hv_nonzero j.succ
  have he2 := evenFlag_even hs v hv_nonzero j.castSucc
  rcases he1 with ⟨a, ha⟩
  rcases he2 with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- Equation `eq:balance`: $\sum_i e_{h(v_i)}^* = 0$. -/
lemma adaptedDual_sum_eq_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    ∑ i : Fin (2 ^ (s - 1)),
      adaptedDual hs v hv_nonzero (height hs v hv_nonzero (v i) (hv_nonzero i)) = 0 := by
  classical
  let h : Fin (2 ^ (s - 1)) → Fin s :=
    fun i => height hs v hv_nonzero (v i) (hv_nonzero i)
  rw [← Finset.sum_fiberwise Finset.univ h]
  apply Finset.sum_eq_zero
  intro j _
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i => h i = j),
      adaptedDual hs v hv_nonzero (height hs v hv_nonzero (v i) (hv_nonzero i))) =
      ∑ _i ∈ Finset.univ.filter (fun i => h i = j), adaptedDual hs v hv_nonzero j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : h i = j := (Finset.mem_filter.mp hi).2
    rw [show height hs v hv_nonzero (v i) (hv_nonzero i) = h i from rfl, hij]
  rw [hcongr, Finset.sum_const]
  rcases even_height_count hs v hv_nonzero j with ⟨k, hk⟩
  have hcard : (Finset.univ.filter fun i => h i = j).card = 2 * k := by
    dsimp only [h]
    rw [hk]
    ring
  rw [hcard, mul_comm 2 k, mul_nsmul]
  have h2 : ∀ f : 𝔽₂ s →ₗ[ZMod 2] ZMod 2, 2 • f = 0 := by
    intro f
    rw [two_smul]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    generalize f x = y
    fin_cases y <;> rfl
  simp [h2]

end EvenFlag


end Part2

end Arxiv.«2607.08630»
