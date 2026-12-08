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

public import RudinsConjectureUnique.Defs

@[expose] public section

namespace RudinsConjecture

theorem rudins_conjecture_unique_disproof :
    ¬ (∀ (N : ℕ), 6 ≤ N → ∀ (q a : ℕ), IsNontrivial q a → Q N q a = Qmax N → q = 24) := by
  classical
  intro huniq
  have h81 : IsNontrivial 8 1 := ⟨by norm_num, by norm_num, by decide, by decide⟩
  set S : Set ℕ := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q 7 q a = m}
  have hSne : S.Nonempty := ⟨Q 7 8 1, 8, 1, h81, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨7, ?_⟩
    rintro m ⟨q, a, _, rfl⟩
    have hsub : {n : ℕ | n < 7 ∧ IsSquare (q * n + a)} ⊆ ((Finset.range 7 : Finset ℕ) : Set ℕ) := by
      intro n hn
      simp [hn.1]
    calc Q 7 q a
        ≤ ((Finset.range 7 : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.range 7).finite_toSet
      _ = 7 := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hmem : Qmax 7 ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨q₀, a₀, hqa₀, hmax₀⟩ := hmem
  have hq₀ : q₀ = 24 := huniq 7 (by norm_num) q₀ a₀ hqa₀ hmax₀
  subst hq₀
  have hle : Q 7 24 a₀ ≤ 4 := by
    have hcop : Nat.Coprime 24 a₀ := hqa₀.2.2.1
    set T : Finset ℕ := (Finset.range 7).filter (fun n => IsSquare (24 * n + a₀))
    have hset : {n : ℕ | n < 7 ∧ IsSquare (24 * n + a₀)} = (T : Set ℕ) := by
      ext n
      simp [T]
    rw [Q, hset, Set.ncard_coe_finset]
    by_contra hlt
    have hge : 5 ≤ T.card := by omega
    have hsq_root : ∀ n ∈ T, Nat.sqrt (24 * n + a₀) * Nat.sqrt (24 * n + a₀) = 24 * n + a₀ := by
      intro n hn
      have hsq : IsSquare (24 * n + a₀) := (Finset.mem_filter.mp hn).2
      obtain ⟨r, hr⟩ := hsq
      rw [hr, Nat.sqrt_eq]
    set U : Finset ℕ := T.image (fun n => Nat.sqrt (24 * n + a₀))
    have hinj : Set.InjOn (fun n => Nat.sqrt (24 * n + a₀)) (T : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hsq_root n₁ hn₁
      have h2 := hsq_root n₂ hn₂
      dsimp only at heq
      rw [heq] at h1
      omega
    have hUcard : 5 ≤ U.card := by
      rw [Finset.card_image_of_injOn hinj]
      exact hge
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    set mmin : ℕ := U.min' hUne
    set mmax : ℕ := U.max' hUne
    have hmod6 : ∀ m ∈ U, m % 6 = 1 ∨ m % 6 = 5 := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hsq := hsq_root n hn
      have hndiv2 : ¬ (2 ∣ a₀) := by
        intro h2
        have hg : 2 ∣ Nat.gcd 24 a₀ := Nat.dvd_gcd (by decide) h2
        rw [hcop.gcd_eq_one] at hg
        omega
      have hndiv3 : ¬ (3 ∣ a₀) := by
        intro h3
        have hg : 3 ∣ Nat.gcd 24 a₀ := Nat.dvd_gcd (by decide) h3
        rw [hcop.gcd_eq_one] at hg
        omega
      have ha2 : a₀ % 2 = 1 := by omega
      have ha3 : a₀ % 3 ≠ 0 := by omega
      have hm_sq_mod : (Nat.sqrt (24 * n + a₀) * Nat.sqrt (24 * n + a₀)) % 6 = a₀ % 6 := by
        rw [hsq]
        omega
      rw [Nat.mul_mod] at hm_sq_mod
      have hlt6 : Nat.sqrt (24 * n + a₀) % 6 < 6 := Nat.mod_lt _ (by norm_num)
      generalize Nat.sqrt (24 * n + a₀) % 6 = r at hlt6 hm_sq_mod ⊢
      interval_cases r <;> omega
    have hmmin_ge : 1 ≤ mmin := by
      have := hmod6 mmin (Finset.min'_mem U hUne)
      omega
    have hgap : mmin + 12 ≤ mmax := by
      by_contra hlt_gap
      set V : Finset ℕ := (Finset.range 12).filter (fun d => (mmin + d) % 6 = 1 ∨ (mmin + d) % 6 = 5)
      have hVcard : V.card = 4 := by
        have hcongr : V = (Finset.range 12).filter
            (fun d => (mmin % 6 + d) % 6 = 1 ∨ (mmin % 6 + d) % 6 = 5) := by
          apply Finset.filter_congr
          intro d _
          have h : (mmin + d) % 6 = (mmin % 6 + d) % 6 := by omega
          rw [h]
        rw [hcongr]
        have hlt6 : mmin % 6 < 6 := Nat.mod_lt mmin (by norm_num)
        generalize mmin % 6 = r at hlt6 ⊢
        interval_cases r <;> decide
      have hUsub : U ⊆ V.image (fun d => mmin + d) := by
        intro m hm
        have hle_m : mmin ≤ m := Finset.min'_le U m hm
        have hm_le : m ≤ mmax := Finset.le_max' U m hm
        refine Finset.mem_image.mpr ⟨m - mmin, ?_, by omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have heq : mmin + (m - mmin) = m := by omega
        rw [heq]
        exact hmod6 m hm
      have hle4 : U.card ≤ 4 :=
        calc U.card
            ≤ (V.image (fun d => mmin + d)).card := Finset.card_le_card hUsub
          _ ≤ V.card := Finset.card_image_le
          _ = 4 := hVcard
      omega
    obtain ⟨n₁, hn₁, hm₁⟩ := Finset.mem_image.mp (Finset.min'_mem U hUne)
    obtain ⟨n₂, hn₂, hm₂⟩ := Finset.mem_image.mp (Finset.max'_mem U hUne)
    have h1 : mmin * mmin = 24 * n₁ + a₀ := by
      change U.min' hUne * U.min' hUne = _
      rw [← hm₁]
      exact hsq_root n₁ hn₁
    have h2 : mmax * mmax = 24 * n₂ + a₀ := by
      change U.max' hUne * U.max' hUne = _
      rw [← hm₂]
      exact hsq_root n₂ hn₂
    have hn₂_lt : n₂ < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1
    nlinarith
  have h81_le : Q 7 8 1 ≤ Qmax 7 := le_csSup hSbdd ⟨8, 1, h81, rfl⟩
  have h81_ge : 4 ≤ Q 7 8 1 := by
    have hsub : (({0, 1, 3, 6} : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | n < 7 ∧ IsSquare (8 * n + 1)} := by
      intro n hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, 1, by norm_num⟩
      · exact ⟨by norm_num, 3, by norm_num⟩
      · exact ⟨by norm_num, 5, by norm_num⟩
      · exact ⟨by norm_num, 7, by norm_num⟩
    have hfin : {n : ℕ | n < 7 ∧ IsSquare (8 * n + 1)}.Finite :=
      (Set.finite_lt_nat 7).subset (fun _ h => h.1)
    have hcard : (({0, 1, 3, 6} : Finset ℕ) : Set ℕ).ncard = 4 := by
      rw [Set.ncard_coe_finset]
      decide
    rw [← hcard]
    exact Set.ncard_le_ncard hsub hfin
  have h81_eq : Q 7 8 1 = Qmax 7 := by omega
  have h8_eq_24 : (8 : ℕ) = 24 := huniq 7 (by norm_num) 8 1 h81 h81_eq
  omega

end RudinsConjecture
