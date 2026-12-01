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

public import Erdos676.ChebyshevFourier

/-!
# CRT Counting, First Moment, and Two-Position Selberg Sieve for Erdős Problem 676

Parts 2 and 3 of the disproof of Erdős Problem 676 (Sections 3.1 and 3.2 of
Howe–Huffman–Kohlmeyer–Kruer).
-/

@[expose] public section

namespace Erdos676.Helpers

open Finset Filter Real

noncomputable section

/- ### Part 2: Shared CRT Counting, Product Weights, and Section 3.1 (First Moment) -/

/-- Chinese Remainder Theorem residue-class aggregation over a finite set of distinct primes. -/
lemma crt_residue_classes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ S, ∀ r ∈ R p, r < p ^ 2) :
    ∃ C : Finset ℕ,
      (∀ c ∈ C, c < ∏ p ∈ S, p ^ 2) ∧
      C.card = ∏ p ∈ S, (R p).card ∧
      ∀ n : ℤ,
        (∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ R p) ↔
          (n % (((∏ p ∈ S, p ^ 2 : ℕ) : ℤ))).toNat ∈ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0}, by simp, by simp, fun n => ?_⟩
    simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hR' : ∀ q ∈ S, ∀ r ∈ R q, r < q ^ 2 := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    obtain ⟨C', hC'lt, hC'card, hC'iff⟩ := ih hS' hR'
    set M' : ℕ := ∏ q ∈ S, q ^ 2
    have hM'pos : 0 < M' := Finset.prod_pos fun q hq => pow_pos (hS' q hq).pos 2
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hcop : Nat.Coprime (p ^ 2) M' := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((Nat.coprime_primes hp (hS' q hq)).mpr hne).pow 2 2
    let f : ℕ × ℕ → ℕ := fun rs => (Nat.chineseRemainder hcop rs.1 rs.2).val % (p ^ 2 * M')
    have hf_mod1 : ∀ r s, r < p ^ 2 → f (r, s) % p ^ 2 = r := by
      intro r s hr
      dsimp only [f]
      have hdvd : p ^ 2 ∣ p ^ 2 * M' := dvd_mul_right _ _
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have h1 := (Nat.chineseRemainder hcop r s).property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h1
      exact h1
    have hf_mod2 : ∀ r s, s < M' → f (r, s) % M' = s := by
      intro r s hs
      dsimp only [f]
      have hdvd : M' ∣ p ^ 2 * M' := dvd_mul_left _ _
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have h2 := (Nat.chineseRemainder hcop r s).property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at h2
      exact h2
    refine ⟨(R p ×ˢ C').image f, ?_, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨⟨r, s⟩, _, rfl⟩
      rw [Finset.prod_insert hpS]
      exact Nat.mod_lt _ (Nat.mul_pos hp2pos hM'pos)
    · rw [Finset.prod_insert hpS, Finset.card_image_of_injOn, Finset.card_product, hC'card]
      rintro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      have hr1 : r1 < p ^ 2 := hR p (Finset.mem_insert_self p S) r1 h1.1
      have hr2 : r2 < p ^ 2 := hR p (Finset.mem_insert_self p S) r2 h2.1
      have hs1 : s1 < M' := hC'lt s1 h1.2
      have hs2 : s2 < M' := hC'lt s2 h2.2
      have hr : r1 = r2 := by rw [← hf_mod1 r1 s1 hr1, ← hf_mod1 r2 s2 hr2, heq]
      have hs : s1 = s2 := by rw [← hf_mod2 r1 s1 hs1, ← hf_mod2 r2 s2 hs2, heq]
      exact Prod.ext hr hs
    · intro n
      rw [Finset.prod_insert hpS]
      set x : ℕ := (n % ((p ^ 2 * M' : ℕ) : ℤ)).toNat
      have hx_eq : (x : ℤ) = n % ((p ^ 2 * M' : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast (Nat.mul_pos hp2pos hM'pos).ne'))
      have hx_lt : x < p ^ 2 * M' := by
        have : (x : ℤ) < ((p ^ 2 * M' : ℕ) : ℤ) := by
          rw [hx_eq]; exact Int.emod_lt_of_pos n (by exact_mod_cast Nat.mul_pos hp2pos hM'pos)
        exact_mod_cast this
      have hmod_p : x % p ^ 2 = (n % ((p : ℤ) ^ 2)).toNat := by
        have h1 : ((x % p ^ 2 : ℕ) : ℤ) = n % ((p : ℤ) ^ 2) := by
          rw [Int.natCast_emod, hx_eq]
          have hdvd : ((p : ℤ) ^ 2) ∣ ((p ^ 2 * M' : ℕ) : ℤ) := by
            push_cast; exact dvd_mul_right _ _
          exact Int.emod_emod_of_dvd n hdvd
        have hnn : 0 ≤ n % ((p : ℤ) ^ 2) := Int.emod_nonneg n (by exact_mod_cast hp2pos.ne')
        exact_mod_cast (h1.trans (Int.toNat_of_nonneg hnn).symm)
      have hmod_M' : x % M' = (n % (M' : ℤ)).toNat := by
        have h1 : ((x % M' : ℕ) : ℤ) = n % (M' : ℤ) := by
          rw [Int.natCast_emod, hx_eq]
          have hdvd : (M' : ℤ) ∣ ((p ^ 2 * M' : ℕ) : ℤ) := by
            push_cast; exact dvd_mul_left _ _
          exact Int.emod_emod_of_dvd n hdvd
        have hnn : 0 ≤ n % (M' : ℤ) := Int.emod_nonneg n (by exact_mod_cast hM'pos.ne')
        exact_mod_cast (h1.trans (Int.toNat_of_nonneg hnn).symm)
      constructor
      · intro hall
        have hr_mem : x % p ^ 2 ∈ R p := by
          rw [hmod_p]; exact hall p (Finset.mem_insert_self p S)
        have hs_mem : x % M' ∈ C' := by
          rw [hmod_M', ← hC'iff n]
          exact fun q hq => hall q (Finset.mem_insert_of_mem hq)
        rw [Finset.mem_image]
        refine ⟨(x % p ^ 2, x % M'), Finset.mem_product.mpr ⟨hr_mem, hs_mem⟩, ?_⟩
        set y := f (x % p ^ 2, x % M')
        have hy_lt : y < p ^ 2 * M' := Nat.mod_lt _ (Nat.mul_pos hp2pos hM'pos)
        have h1 : y ≡ x [MOD p ^ 2] := by
          rw [Nat.ModEq, hf_mod1 _ _ (Nat.mod_lt _ hp2pos)]
        have h2 : y ≡ x [MOD M'] := by
          rw [Nat.ModEq, hf_mod2 _ _ (Nat.mod_lt _ hM'pos)]
        have h12 : y ≡ x [MOD p ^ 2 * M'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx_lt] at h12
        exact h12
      · intro hxC
        rw [Finset.mem_image] at hxC
        rcases hxC with ⟨⟨r, s⟩, hrs, heq⟩
        rw [Finset.mem_product] at hrs
        have hr_lt : r < p ^ 2 := hR p (Finset.mem_insert_self p S) r hrs.1
        have hs_lt : s < M' := hC'lt s hrs.2
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · rw [← hmod_p, ← heq, hf_mod1 r s hr_lt]; exact hrs.1
        · have hs_eq : (n % (M' : ℤ)).toNat ∈ C' := by
            rw [← hmod_M', ← heq, hf_mod2 r s hs_lt]; exact hrs.2
          exact (hC'iff n).mpr hs_eq q hqS

/-- Shared CRT counting lemma: on any interval `[a, a + L)`, the count of integers landing
in `R p` modulo `p^2` for all `p ∈ S` equals `L * ∏ (|R p| / p^2)` up to error `∏ |R p|`. -/
lemma crt_residue_sets_count (a : ℤ) (L : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ S, ∀ r ∈ R p, r < p ^ 2) :
    |(((Finset.Ico a (a + (L : ℤ))).filter
        (fun n => ∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ R p)).card : ℝ) -
      (L : ℝ) * ∏ p ∈ S, ((R p).card : ℝ) / ((p : ℝ) ^ 2)| ≤
      ∏ p ∈ S, ((R p).card : ℝ) := by
  classical
  obtain ⟨C, hClt, hCcard, hCiff⟩ := crt_residue_classes S hS R hR
  set M : ℕ := ∏ p ∈ S, p ^ 2
  have hMpos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 2
  have hfilter_eq : (Finset.Ico a (a + (L : ℤ))).filter
        (fun n => ∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ R p) =
      C.biUnion (fun c =>
        (Finset.Ico a (a + (L : ℤ))).filter (fun n => n % (M : ℤ) = (c : ℤ))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro ⟨hnI, hall⟩
      refine ⟨(n % (M : ℤ)).toNat, (hCiff n).mp hall, hnI, ?_⟩
      exact (Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast hMpos.ne'))).symm
    · rintro ⟨c, hcC, hnI, hmod⟩
      refine ⟨hnI, (hCiff n).mpr ?_⟩
      rw [hmod, Int.toNat_natCast]
      exact hcC
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ) (fun c =>
      (Finset.Ico a (a + (L : ℤ))).filter (fun n => n % (M : ℤ) = (c : ℤ))) := by
    intro c1 _ c2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have : (c1 : ℤ) = (c2 : ℤ) := hn1.2.symm.trans hn2.2
    exact hne (by exact_mod_cast this)
  have hcard_eq : (((Finset.Ico a (a + (L : ℤ))).filter
      (fun n => ∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ R p)).card : ℝ) =
      ∑ c ∈ C, (((Finset.Ico a (a + (L : ℤ))).filter
        (fun n => n % (M : ℤ) = (c : ℤ))).card : ℝ) := by
    rw [hfilter_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hprod_eq : (L : ℝ) * ∏ p ∈ S, ((R p).card : ℝ) / ((p : ℝ) ^ 2) =
      ∑ _c ∈ C, ((L : ℝ) / (M : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.prod_div_distrib]
    have hnum : (C.card : ℝ) = ∏ p ∈ S, ((R p).card : ℝ) := by
      rw [hCcard, Nat.cast_prod]
    have hden : (M : ℝ) = ∏ p ∈ S, ((p : ℝ) ^ 2) := by
      simp only [M, Nat.cast_prod, Nat.cast_pow]
    rw [hnum, hden]; ring
  rw [hcard_eq, hprod_eq, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ C, ((((Finset.Ico a (a + (L : ℤ))).filter
            (fun n => n % (M : ℤ) = (c : ℤ))).card : ℝ) - (L : ℝ) / (M : ℝ))|
      ≤ ∑ c ∈ C, |(((Finset.Ico a (a + (L : ℤ))).filter
            (fun n => n % (M : ℤ) = (c : ℤ))).card : ℝ) - (L : ℝ) / (M : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ C, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro c hc
        have hb := card_Ico_mod_eq_bounds a L M c hMpos (hClt c hc)
        have hlo : ((L / M : ℕ) : ℝ) ≤
            (((Finset.Ico a (a + (L : ℤ))).filter (fun n => n % (M : ℤ) = (c : ℤ))).card : ℝ) := by
          exact_mod_cast hb.1
        have hhi : (((Finset.Ico a (a + (L : ℤ))).filter
            (fun n => n % (M : ℤ) = (c : ℤ))).card : ℝ) ≤ ((L / M : ℕ) : ℝ) + 1 := by
          exact_mod_cast hb.2
        have hdiv_lo : ((L / M : ℕ) : ℝ) ≤ (L : ℝ) / (M : ℝ) := by
          exact_mod_cast Nat.cast_div_le (m := L) (n := M)
        have hdiv_hi : (L : ℝ) / (M : ℝ) ≤ ((L / M : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ (show (0 : ℝ) < (M : ℝ) by exact_mod_cast hMpos)]
          have h1 : L < (L / M + 1) * M := by
            have hdm := Nat.div_add_mod L M
            have hlt := Nat.mod_lt L hMpos
            nlinarith
          have h2 : (L : ℝ) ≤ (((L / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast h1.le
          push_cast at h2; linarith
        rw [abs_le]; constructor <;> linarith
    _ = ∏ p ∈ S, ((R p).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hCcard, Nat.cast_prod]

/-- Finite product-weight distribution on subsets of `P` with marginal probabilities `q p`. -/
def prodWeight (P : Finset ℕ) (q : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  (∏ p ∈ A, q p) * (∏ p ∈ P \ A, (1 - q p))

lemma prodWeight_nonneg {P A : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) (hAP : A ⊆ P) :
    0 ≤ prodWeight P q A := by
  unfold prodWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg fun p hp => (hq p (hAP hp)).1
  · exact Finset.prod_nonneg fun p hp => by linarith [(hq p (Finset.mem_sdiff.mp hp).1).2]

lemma sum_prodWeight (P : Finset ℕ) (q : ℕ → ℝ) :
    ∑ A ∈ P.powerset, prodWeight P q A = 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [prodWeight]
  | insert p P hpP ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ P.powerset, prodWeight (insert p P) q A =
          (1 - q p) * ∑ A ∈ P.powerset, prodWeight P q A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hpA : p ∉ A := fun h => hpP (Finset.mem_powerset.mp hA h)
        have hsdiff : insert p P \ A = insert p (P \ A) := Finset.insert_sdiff_of_notMem _ hpA
        have hp_not : p ∉ P \ A := fun h => hpP (Finset.mem_sdiff.mp h).1
        unfold prodWeight
        rw [hsdiff, Finset.prod_insert hp_not]; ring
      have h2 : ∑ A ∈ P.powerset.image (insert p), prodWeight (insert p P) q A =
          q p * ∑ A ∈ P.powerset, prodWeight P q A := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hpA : p ∉ A := fun h => hpP (Finset.mem_powerset.mp hA h)
          have hsdiff : insert p P \ insert p A = P \ A := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxP, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hxP, fun hxA => hnot (Or.inr hxA)⟩
            · rintro ⟨hxP, hxA⟩
              refine ⟨Or.inr hxP, ?_⟩
              rintro (rfl | hxA')
              · exact hpP hxP
              · exact hxA hxA'
          unfold prodWeight
          rw [Finset.prod_insert hpA, hsdiff]; ring
        · intro A hA B hB heq
          have hpA : p ∉ A := fun h => hpP (Finset.mem_powerset.mp hA h)
          have hpB : p ∉ B := fun h => hpP (Finset.mem_powerset.mp hB h)
          have := congrArg (fun s => Finset.erase s p) heq
          simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rw [Finset.mem_image] at hAim
      rcases hAim with ⟨B, _, rfl⟩
      exact hpP (Finset.mem_powerset.mp hA (Finset.mem_insert_self p B))

lemma sum_prodWeight_subset {P S : Finset ℕ} (q : ℕ → ℝ) (hSP : S ⊆ P) :
    ∑ A ∈ P.powerset.filter (fun A => S ⊆ A), prodWeight P q A = ∏ p ∈ S, q p := by
  classical
  have hbij : ∑ A ∈ P.powerset.filter (fun A => S ⊆ A), prodWeight P q A =
      ∑ B ∈ (P \ S).powerset, prodWeight P q (S ∪ B) := by
    symm
    refine Finset.sum_bij (fun B _ => S ∪ B) ?_ ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hBPS : B ⊆ P \ S := Finset.mem_powerset.mp hB
      exact ⟨Finset.union_subset hSP (hBPS.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro B1 hB1 B2 hB2 heq
      have h1 : Disjoint S B1 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB1)
      have h2 : Disjoint S B2 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB2)
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        have hxS : x ∉ S := fun h => Finset.disjoint_left.mp h1 h hx1
        exact (hx.mp (Or.inr hx1)).resolve_left hxS
      · intro hx2
        have hxS : x ∉ S := fun h => Finset.disjoint_left.mp h2 h hx2
        exact (hx.mpr (Or.inr hx2)).resolve_left hxS
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨A \ S, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 le_rfl), ?_⟩
      exact Finset.union_sdiff_of_subset hA.2
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ B ∈ (P \ S).powerset,
      prodWeight P q (S ∪ B) = (∏ p ∈ S, q p) * prodWeight (P \ S) q B := by
    intro B hB
    have hdisj : Disjoint S B :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB)
    have hsdiff : P \ (S ∪ B) = (P \ S) \ B := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    unfold prodWeight
    rw [Finset.prod_union hdisj, hsdiff]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_prodWeight, mul_one]

lemma sum_prodWeight_choose (P : Finset ℕ) (q : ℕ → ℝ) (i : ℕ) :
    ∑ A ∈ P.powerset, ((A.card.choose i : ℕ) : ℝ) * prodWeight P q A =
      ∑ S ∈ P.powersetCard i, ∏ p ∈ S, q p := by
  classical
  have hchoose : ∀ A ∈ P.powerset,
      ((A.card.choose i : ℕ) : ℝ) =
        ∑ S ∈ P.powersetCard i, if S ⊆ A then (1 : ℝ) else 0 := by
    intro A hA
    have hsub : A.powersetCard i = (P.powersetCard i).filter (fun S => S ⊆ A) := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      exact ⟨fun ⟨hSA, hcard⟩ => ⟨⟨hSA.trans (Finset.mem_powerset.mp hA), hcard⟩, hSA⟩,
        fun ⟨⟨_, hcard⟩, hSA⟩ => ⟨hSA, hcard⟩⟩
    rw [← Finset.card_powersetCard, hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num
  calc ∑ A ∈ P.powerset, ((A.card.choose i : ℕ) : ℝ) * prodWeight P q A
      = ∑ A ∈ P.powerset,
          (∑ S ∈ P.powersetCard i, if S ⊆ A then (1 : ℝ) else 0) * prodWeight P q A :=
        Finset.sum_congr rfl fun A hA => by rw [hchoose A hA]
    _ = ∑ A ∈ P.powerset,
          ∑ S ∈ P.powersetCard i, (if S ⊆ A then prodWeight P q A else 0) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ = ∑ S ∈ P.powersetCard i,
          ∑ A ∈ P.powerset, (if S ⊆ A then prodWeight P q A else 0) := Finset.sum_comm
    _ = ∑ S ∈ P.powersetCard i, ∏ p ∈ S, q p := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter]
        exact sum_prodWeight_subset q (Finset.mem_powersetCard.mp hS).1

lemma sum_powersetCard_prod_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    ∑ S ∈ P.powersetCard k, ∏ p ∈ S, f p ≤ (∑ p ∈ P, f p) ^ k / (k.factorial : ℝ) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), ∏ p ∈ S, f p ≤
        (∑ p ∈ P, f p) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), ∏ p ∈ S, f p =
          ∑ S ∈ P.powersetCard (k + 1), ∑ q ∈ S, f q * ∏ p ∈ S.erase q, f p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        have hterm : ∀ q ∈ S, f q * ∏ p ∈ S.erase q, f p = ∏ p ∈ S, f p := fun q hq =>
          Finset.mul_prod_erase S f hq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
      have hswap : ∑ S ∈ P.powersetCard (k + 1), ∑ q ∈ S, f q * ∏ p ∈ S.erase q, f p =
          ∑ T ∈ P.powersetCard k, ∑ q ∈ P \ T, f q * ∏ p ∈ T, f p := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨S, q⟩ hx
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
          refine ⟨⟨(Finset.erase_subset q S).trans hx.1.1, ?_⟩, ?_⟩
          · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
          · exact Finset.mem_sdiff.mpr ⟨hx.1.1 hx.2, Finset.notMem_erase q S⟩
        · rintro ⟨S1, q1⟩ hx1 ⟨S2, q2⟩ hx2 heq
          rw [Finset.mem_sigma] at hx1 hx2
          have hq : q1 = q2 := by simpa using congrArg Sigma.snd heq
          subst hq
          have hS : S1.erase q1 = S2.erase q1 := by simpa using congrArg Sigma.fst heq
          have hS' : insert q1 (S1.erase q1) = insert q1 (S2.erase q1) := by rw [hS]
          rw [Finset.insert_erase hx1.2, Finset.insert_erase hx2.2] at hS'
          subst hS'; rfl
        · rintro ⟨T, q⟩ hy
          rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy
          refine ⟨⟨insert q T, q⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_powersetCard]
            exact ⟨⟨Finset.insert_subset hy.2.1 hy.1.1,
              by rw [Finset.card_insert_of_notMem hy.2.2, hy.1.2]⟩,
              Finset.mem_insert_self q T⟩
          · simp [Finset.erase_insert hy.2.2]
        · rintro ⟨S, q⟩ _; rfl
      rw [hlhs, hswap]
      calc ∑ T ∈ P.powersetCard k, ∑ q ∈ P \ T, f q * ∏ p ∈ T, f p
          ≤ ∑ T ∈ P.powersetCard k, ∑ q ∈ P, f q * ∏ p ∈ T, f p := by
            apply Finset.sum_le_sum; intro T hT
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            intro q hq _
            exact mul_nonneg (hf q hq)
              (Finset.prod_nonneg fun p hp => hf p ((Finset.mem_powersetCard.mp hT).1 hp))
        _ = (∑ p ∈ P, f p) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p := by
            simp_rw [← Finset.sum_mul]
            rw [Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg hf
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hfac_pos]
    have hfac_eq : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_eq, pow_succ']
    have hih' : (k.factorial : ℝ) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p ≤
        (∑ p ∈ P, f p) ^ k := by
      have := (le_div_iff₀ (show (0 : ℝ) < (k.factorial : ℝ) by positivity)).mp ih
      linarith
    have h1 : (∑ p ∈ P, f p) * ((k.factorial : ℝ) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p) ≤
        (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ k :=
      mul_le_mul_of_nonneg_left hih' hsum_nn
    have h2 : (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), ∏ p ∈ S, f p) ≤
        (k.factorial : ℝ) * ((∑ p ∈ P, f p) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    linarith

/-- Elementary factorial growth: `C^k ≤ k!` for all `k ≥ 2 * C^2`. -/
lemma pow_le_factorial_of_ge {C k : ℕ} (hk : 2 * C ^ 2 ≤ k) : C ^ k ≤ k.factorial := by
  by_cases hC : C = 0
  · subst hC; cases k with
    | zero => simp
    | succ k => simp
  have hbase : C ^ (2 * C ^ 2) ≤ (2 * C ^ 2).factorial := by
    have hprod_le : ∏ i ∈ Finset.Ioc (C ^ 2) (2 * C ^ 2), i ≤ (2 * C ^ 2).factorial := by
      have hfac : ∀ n : ℕ, n.factorial = ∏ i ∈ Finset.Icc 1 n, i := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.prod_insert (by simp), Nat.factorial_succ, ihn]
      rw [hfac (2 * C ^ 2)]
      have hsub : Finset.Ioc (C ^ 2) (2 * C ^ 2) ⊆ Finset.Icc 1 (2 * C ^ 2) := by
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [Finset.mem_Icc]
        exact ⟨by nlinarith [Nat.one_le_iff_ne_zero.mpr hC], hi.2⟩
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun i hi _ => (Finset.mem_Icc.mp hi).1
    have hprod_ge : C ^ (2 * C ^ 2) ≤ ∏ i ∈ Finset.Ioc (C ^ 2) (2 * C ^ 2), i := by
      calc C ^ (2 * C ^ 2) = (C ^ 2) ^ (C ^ 2) := by rw [← pow_mul, mul_comm]
        _ = ∏ _i ∈ Finset.Ioc (C ^ 2) (2 * C ^ 2), (C ^ 2) := by
            rw [Finset.prod_const, Nat.card_Ioc]
            have : 2 * C ^ 2 - C ^ 2 = C ^ 2 := by omega
            rw [this]
        _ ≤ ∏ i ∈ Finset.Ioc (C ^ 2) (2 * C ^ 2), i :=
            Finset.prod_le_prod fun i hi => (Finset.mem_Ioc.mp hi).1.le
    exact hprod_ge.trans hprod_le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hadd : 2 * C ^ 2 + (d + 1) = (2 * C ^ 2 + d) + 1 := by omega
    rw [hadd, Nat.factorial_succ, pow_succ']
    have hle : C ≤ 2 * C ^ 2 + d + 1 := by
      have : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr hC
      nlinarith
    exact Nat.mul_le_mul hle (by simpa [hadd] using ih)

/-- Truncated alternating binomial sum `∑_{i=0}^k (-1)^i * choose m i`. -/
def bonfPoly (k m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((-1 : ℝ) ^ i) * ((m.choose i : ℕ) : ℝ)

lemma bonfPoly_zero (k : ℕ) : bonfPoly k 0 = 1 := by
  unfold bonfPoly
  rw [Finset.sum_range_succ']
  simp

lemma bonfPoly_succ (k m : ℕ) :
    bonfPoly k (m + 1) = ((-1 : ℝ) ^ k) * ((m.choose k : ℕ) : ℝ) := by
  induction k with
  | zero => simp [bonfPoly]
  | succ k ih =>
    unfold bonfPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma bonfPoly_even_ge (d m : ℕ) :
    (if m = 0 then (1 : ℝ) else 0) ≤ bonfPoly (2 * d) m := by
  cases m with
  | zero => simp [bonfPoly_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, bonfPoly_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    positivity

lemma bonfPoly_odd_le (d m : ℕ) :
    bonfPoly (2 * d + 1) m ≤ if m = 0 then (1 : ℝ) else 0 := by
  cases m with
  | zero => simp [bonfPoly_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, bonfPoly_succ]
    have hneg : (-1 : ℝ) ^ (2 * d + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hneg]
    have hnn : (0 : ℝ) ≤ ((m.choose (2 * d + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma bonfPoly_sub_pred (k m : ℕ) :
    bonfPoly (k + 1) m - bonfPoly k m = ((-1 : ℝ) ^ (k + 1)) * ((m.choose (k + 1) : ℕ) : ℝ) := by
  unfold bonfPoly
  rw [Finset.sum_range_succ]
  ring

/-- Telescoping lower bound for a product of indicators sandwiched by Bonferroni bounds. -/
lemma prod_ge_bonf_telescope {α : Type*} [DecidableEq α] (J : Finset α)
    (L S U : α → ℝ)
    (hLS : ∀ j ∈ J, L j ≤ S j) (hSU : ∀ j ∈ J, S j ≤ U j)
    (hSnn : ∀ j ∈ J, 0 ≤ S j) :
    ∏ j ∈ J, U j - ∑ j ∈ J, (U j - L j) * ∏ i ∈ J.erase j, U i ≤ ∏ j ∈ J, S j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hLS' : ∀ j ∈ J, L j ≤ S j := fun j hj => hLS j (Finset.mem_insert_of_mem hj)
    have hSU' : ∀ j ∈ J, S j ≤ U j := fun j hj => hSU j (Finset.mem_insert_of_mem hj)
    have hSnn' : ∀ j ∈ J, 0 ≤ S j := fun j hj => hSnn j (Finset.mem_insert_of_mem hj)
    have hih := ih hLS' hSU' hSnn'
    have hUa_nn : 0 ≤ U a :=
      (hSnn a (Finset.mem_insert_self a J)).trans (hSU a (Finset.mem_insert_self a J))
    have hULa_nn : 0 ≤ U a - L a := by
      linarith [hLS a (Finset.mem_insert_self a J), hSU a (Finset.mem_insert_self a J)]
    have hprod_le : ∏ j ∈ J, S j ≤ ∏ j ∈ J, U j :=
      Finset.prod_le_prod₀ hSnn' hSU'
    have hprod_Snn : 0 ≤ ∏ j ∈ J, S j := Finset.prod_nonneg hSnn'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum_rew : ∑ j ∈ J, (U j - L j) * ∏ i ∈ (insert a J).erase j, U i =
        U a * ∑ j ∈ J, (U j - L j) * ∏ i ∈ J.erase j, U i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      have herase : (insert a J).erase j = insert a (J.erase j) := Finset.erase_insert_of_ne hne
      rw [herase, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]; ring
    rw [hsum_rew]
    have h1 : U a * (∏ j ∈ J, U j - ∑ j ∈ J, (U j - L j) * ∏ i ∈ J.erase j, U i) ≤
        U a * ∏ j ∈ J, S j := mul_le_mul_of_nonneg_left hih hUa_nn
    have h2 : (U a - L a) * ∏ j ∈ J, S j ≤ (U a - L a) * ∏ j ∈ J, U j :=
      mul_le_mul_of_nonneg_left hprod_le hULa_nn
    have h3 : L a * ∏ j ∈ J, S j ≤ S a * ∏ j ∈ J, S j :=
      mul_le_mul_of_nonneg_right (hLS a (Finset.mem_insert_self a J)) hprod_Snn
    linarith

/-- Small-prime sieve indicator `S_z(n) = ∏_{p ≤ z} (1 - A_p(n))`. -/
def Sz (z : ℝ) (n : ℤ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - Ap p n)

/-- Small-prime density product `V(z) = ∏_{p ≤ z} (1 - 1 / p)`. -/
def Vz (z : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))

/-- Local window average `B(n) = (1 / H) ∑_{j=0}^{H-1} S_z(n + j)`. -/
def Bavg (z : ℝ) (H : ℕ) (n : ℤ) : ℝ :=
  (1 / (H : ℝ)) * ∑ j ∈ Finset.range H, Sz z (n + (j : ℤ))

lemma Sz_nonneg (z : ℝ) (n : ℤ) : 0 ≤ Sz z n := by
  unfold Sz
  exact Finset.prod_nonneg fun p _ => by linarith [Ap_le_one p n]

lemma Sz_le_one (z : ℝ) (n : ℤ) : Sz z n ≤ 1 := by
  unfold Sz
  exact Finset.prod_le_one₀ (fun p _ => by linarith [Ap_le_one p n])
    (fun p _ => by linarith [Ap_nonneg p n])

lemma Vz_pos (z : ℝ) : 0 < Vz z := by
  unfold Vz
  apply Finset.prod_pos; intro p hp
  have hpr : p.Prime := (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

lemma prod_Ap_eq_ite (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℤ) :
    ∏ p ∈ S, Ap p n =
      if ∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ Finset.range p then (1 : ℝ) else 0 := by
  classical
  have hmem_iff : ∀ p ∈ S,
      ((n % ((p : ℤ) ^ 2)).toNat ∈ Finset.range p) ↔ n % ((p : ℤ) ^ 2) < (p : ℤ) := by
    intro p hp
    have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast (hS p hp).pos) 2
    have hnn : 0 ≤ n % ((p : ℤ) ^ 2) := Int.emod_nonneg n hp2pos.ne'
    rw [Finset.mem_range]
    constructor
    · intro h
      have h' : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by exact_mod_cast h
      rwa [Int.toNat_of_nonneg hnn] at h'
    · intro h
      have h' : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by
        rwa [Int.toNat_of_nonneg hnn]
      exact_mod_cast h'
  split_ifs with hall
  · apply Finset.prod_eq_one; intro p hp
    unfold Ap; exact if_pos ((hmem_iff p hp).mp (hall p hp))
  · push Not at hall
    rcases hall with ⟨p0, hp0, hnot⟩
    apply Finset.prod_eq_zero hp0
    unfold Ap; exact if_neg (fun h => hnot ((hmem_iff p0 hp0).mpr h))

/-- CRT transfer for a product of block-level linear combinations of prime-subset indicators. -/
lemma block_product_crt_transfer (a : ℤ) (X Mmax : ℕ) (idx : Finset ℕ)
    (P : ℕ → Finset ℕ) (hP_prime : ∀ j ∈ idx, ∀ p ∈ P j, p.Prime)
    (hP_disj : Set.PairwiseDisjoint (idx : Set ℕ) P)
    (F : ℕ → Finset (Finset ℕ)) (hF_sub : ∀ j ∈ idx, ∀ S ∈ F j, S ⊆ P j)
    (w : ℕ → Finset ℕ → ℝ) (hw : ∀ j ∈ idx, ∀ S ∈ F j, |w j S| ≤ 1)
    (hMbound : ∀ g ∈ idx.pi F, ∏ j ∈ idx.attach, ∏ p ∈ g j.1 j.2, p ≤ Mmax) :
    |∑ n ∈ Finset.Ico a (a + (X : ℤ)),
        ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, Ap p n -
      (X : ℝ) * ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, (1 / (p : ℝ))| ≤
      (Mmax : ℝ) ^ 2 := by
  classical
  let U : (∀ j ∈ idx, Finset ℕ) → Finset ℕ := fun g =>
    idx.attach.biUnion (fun j => g j.1 j.2)
  let cw : (∀ j ∈ idx, Finset ℕ) → ℝ := fun g => ∏ j ∈ idx.attach, w j.1 (g j.1 j.2)
  have hUg_disj : ∀ g ∈ idx.pi F,
      Set.PairwiseDisjoint (idx.attach : Set {x // x ∈ idx}) (fun j => g j.1 j.2) := by
    intro g hg j1 _ j2 _ hne
    have hne1 : j1.1 ≠ j2.1 := fun h => hne (Subtype.ext h)
    have hdj := hP_disj j1.2 j2.2 hne1
    exact hdj.mono (hF_sub j1.1 j1.2 _ (Finset.mem_pi.mp hg j1.1 j1.2))
      (hF_sub j2.1 j2.2 _ (Finset.mem_pi.mp hg j2.1 j2.2))
  have hUg_prime : ∀ g ∈ idx.pi F, ∀ p ∈ U g, p.Prime := by
    intro g hg p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨j, _, hpj⟩
    exact hP_prime j.1 j.2 p (hF_sub j.1 j.2 _ (Finset.mem_pi.mp hg j.1 j.2) hpj)
  have hprod_expand : ∀ n : ℤ,
      ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, Ap p n =
        ∑ g ∈ idx.pi F, cw g * ∏ p ∈ U g, Ap p n := by
    intro n
    rw [Finset.prod_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (Finset.prod_biUnion (hUg_disj g hg)).symm
  have hmain_expand :
      ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, (1 / (p : ℝ)) =
        ∑ g ∈ idx.pi F, cw g * ∏ p ∈ U g, (1 / (p : ℝ)) := by
    rw [Finset.prod_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (Finset.prod_biUnion (hUg_disj g hg)).symm
  have hcw_le : ∀ g ∈ idx.pi F, |cw g| ≤ 1 := by
    intro g hg
    dsimp only [cw]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j _ => hw j.1 j.2 _ (Finset.mem_pi.mp hg j.1 j.2))
  have hterm_err : ∀ g ∈ idx.pi F,
      |∑ n ∈ Finset.Ico a (a + (X : ℤ)), ∏ p ∈ U g, Ap p n -
        (X : ℝ) * ∏ p ∈ U g, (1 / (p : ℝ))| ≤ ∏ p ∈ U g, (p : ℝ) := by
    intro g hg
    have hS := hUg_prime g hg
    have hR : ∀ p ∈ U g, ∀ r ∈ Finset.range p, r < p ^ 2 := by
      intro p hp r hr
      have hpr := hS p hp
      have hrp : r < p := Finset.mem_range.mp hr
      have hp2 : 2 ≤ p := hpr.two_le
      nlinarith
    have hcrt := crt_residue_sets_count a X (U g) hS (fun p => Finset.range p) hR
    have hsum_eq : ∑ n ∈ Finset.Ico a (a + (X : ℤ)), ∏ p ∈ U g, Ap p n =
        (((Finset.Ico a (a + (X : ℤ))).filter
          (fun n => ∀ p ∈ U g, (n % ((p : ℤ) ^ 2)).toNat ∈ Finset.range p)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [prod_Ap_eq_ite (U g) hS n]
      split_ifs <;> simp
    have hprod_eq : ∏ p ∈ U g, (((Finset.range p).card : ℝ) / ((p : ℝ) ^ 2)) =
        ∏ p ∈ U g, (1 / (p : ℝ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Finset.card_range]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).pos.ne'
      field_simp [hp0]
    have hrhs_eq : ∏ p ∈ U g, ((Finset.range p).card : ℝ) = ∏ p ∈ U g, (p : ℝ) := by
      refine Finset.prod_congr rfl fun p _ => by rw [Finset.card_range]
    rw [hsum_eq, ← hprod_eq, ← hrhs_eq]
    exact hcrt
  have hinj : Set.InjOn (fun g => ∏ p ∈ U g, p) (idx.pi F : Set (∀ j ∈ idx, Finset ℕ)) := by
    intro g1 hg1 g2 hg2 heq
    have hg1' : g1 ∈ idx.pi F := Finset.mem_coe.mp hg1
    have hg2' : g2 ∈ idx.pi F := Finset.mem_coe.mp hg2
    have hU_eq : U g1 = U g2 := by
      have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).primeFactors = S := by
        intro S hSp
        induction S using Finset.induction_on with
        | empty => simp
        | insert p S hpS ih =>
          have hp := hSp p (Finset.mem_insert_self p S)
          have hS' : ∀ q ∈ S, q.Prime := fun q hq => hSp q (Finset.mem_insert_of_mem hq)
          have hprod_ne : ∏ q ∈ S, q ≠ 0 :=
            (Finset.prod_pos fun q hq => (hS' q hq).pos).ne'
          rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hprod_ne,
            hp.primeFactors, ih hS']
          ext x; simp
      dsimp only at heq
      calc U g1 = (∏ p ∈ U g1, p).primeFactors := (hpf (U g1) (hUg_prime g1 hg1')).symm
        _ = (∏ p ∈ U g2, p).primeFactors := by rw [heq]
        _ = U g2 := hpf (U g2) (hUg_prime g2 hg2')
    funext j hj
    ext p
    have hrec : ∀ g ∈ idx.pi F, ∀ x, x ∈ g j hj ↔ x ∈ U g ∧ x ∈ P j := by
      intro g hg x
      constructor
      · intro hx
        exact ⟨Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hx⟩,
          hF_sub j hj _ (Finset.mem_pi.mp hg j hj) hx⟩
      · rintro ⟨hxU, hxP⟩
        rw [Finset.mem_biUnion] at hxU
        rcases hxU with ⟨⟨j', hj'⟩, _, hxj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact hxj'
        · exfalso
          have hxj'P : x ∈ P j' := hF_sub j' hj' _ (Finset.mem_pi.mp hg j' hj') hxj'
          exact Finset.disjoint_left.mp (hP_disj hj' hj hjj) hxj'P hxP
    rw [hrec g1 hg1', hrec g2 hg2', hU_eq]
  have hmaps : Set.MapsTo (fun g => ∏ p ∈ U g, p)
      (idx.pi F : Set (∀ j ∈ idx, Finset ℕ)) (Finset.Icc 1 Mmax : Set ℕ) := by
    intro g hg
    have hg' : g ∈ idx.pi F := Finset.mem_coe.mp hg
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨Finset.prod_pos fun p hp => (hUg_prime g hg' p hp).pos, ?_⟩
    have hprod_bi : ∏ p ∈ U g, p = ∏ j ∈ idx.attach, ∏ p ∈ g j.1 j.2, p :=
      Finset.prod_biUnion (hUg_disj g hg')
    dsimp only
    rw [hprod_bi]
    exact hMbound g hg'
  calc |∑ n ∈ Finset.Ico a (a + (X : ℤ)),
          ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, Ap p n -
        (X : ℝ) * ∏ j ∈ idx, ∑ S ∈ F j, w j S * ∏ p ∈ S, (1 / (p : ℝ))|
      = |∑ g ∈ idx.pi F, cw g *
          (∑ n ∈ Finset.Ico a (a + (X : ℤ)), ∏ p ∈ U g, Ap p n -
            (X : ℝ) * ∏ p ∈ U g, (1 / (p : ℝ)))| := by
        congr 1
        simp_rw [hprod_expand]
        rw [Finset.sum_comm, hmain_expand, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ g ∈ idx.pi F, |cw g *
          (∑ n ∈ Finset.Ico a (a + (X : ℤ)), ∏ p ∈ U g, Ap p n -
            (X : ℝ) * ∏ p ∈ U g, (1 / (p : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ idx.pi F, ((∏ p ∈ U g, p : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro g hg
        rw [abs_mul, Nat.cast_prod]
        calc |cw g| * |∑ n ∈ Finset.Ico a (a + (X : ℤ)), ∏ p ∈ U g, Ap p n -
                (X : ℝ) * ∏ p ∈ U g, (1 / (p : ℝ))|
            ≤ 1 * ∏ p ∈ U g, (p : ℝ) :=
              mul_le_mul (hcw_le g hg) (hterm_err g hg) (abs_nonneg _) zero_le_one
          _ = ∏ p ∈ U g, (p : ℝ) := one_mul _
    _ ≤ ∑ m ∈ Finset.Icc 1 Mmax, (m : ℝ) := by
        have hsum_img : ∑ g ∈ idx.pi F, ((∏ p ∈ U g, p : ℕ) : ℝ) =
            ∑ m ∈ (idx.pi F).image (fun g => ∏ p ∈ U g, p), (m : ℝ) :=
          (Finset.sum_image hinj).symm
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro m hm
        rw [Finset.mem_image] at hm
        rcases hm with ⟨g, hg, rfl⟩
        exact hmaps hg
    _ ≤ (Mmax : ℝ) ^ 2 := by
        calc ∑ m ∈ Finset.Icc 1 Mmax, (m : ℝ)
            ≤ ∑ _m ∈ Finset.Icc 1 Mmax, (Mmax : ℝ) :=
              Finset.sum_le_sum fun m hm => by exact_mod_cast (Finset.mem_Icc.mp hm).2
          _ = ((Finset.Icc 1 Mmax).card : ℝ) * (Mmax : ℝ) := by simp
          _ = (Mmax : ℝ) ^ 2 := by rw [Nat.card_Icc]; simp [sq]

/-- Geometric series helper `∑_{j < n} (1 / 2)^j ≤ 2` and `∑_{j < n} j * (1 / 2)^j ≤ 2`. -/
lemma sum_half_pow_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) = 2 - 2 * ((1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

lemma sum_mul_half_pow_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) * ((1 / 2 : ℝ) ^ j)) ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, ((j : ℝ) * ((1 / 2 : ℝ) ^ j)) =
      2 - 2 * (((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]; ring
  rw [h]
  have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) := by positivity
  linarith

/-- For `0 ≤ t ≤ 1/2`, `exp (-2 * t) ≤ 1 - t`. -/
lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
    have hle : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    exact hle.trans (by linarith [Real.add_one_le_exp (2 * t)])
  have h2 := inv_anti₀ (inv_pos.mpr hpos) h1
  rw [inv_inv, ← Real.exp_neg] at h2
  simpa using h2

/-- Single-block Bonferroni expectation estimates under the product weight `q p = 1 / p`. -/
lemma bonf_single_block_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum50 : ∑ p ∈ P, (1 / (p : ℝ)) ≤ 50) (d : ℕ) (hd : 10000 ≤ d) :
    let q : ℕ → ℝ := fun p => 1 / (p : ℝ)
    let V : ℝ := ∏ p ∈ P, (1 - q p)
    let EU : ℝ := ∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * d),
      ((-1 : ℝ) ^ S.card) * ∏ p ∈ S, q p
    let ED : ℝ := ∑ S ∈ P.powersetCard (2 * d), ∏ p ∈ S, q p
    Real.exp (-100) ≤ V ∧ V ≤ EU ∧ 0 ≤ ED ∧ ED ≤ (1 / 2 : ℝ) ^ (2 * d) ∧ EU - V ≤ ED := by
  classical
  intro q V EU ED
  have hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    dsimp only [q]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hV_ge : Real.exp (-100) ≤ V := by
    calc Real.exp (-100)
        ≤ Real.exp (-2 * ∑ p ∈ P, q p) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ p ∈ P, Real.exp (-2 * q p) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ p ∈ P, (1 - q p) := by
          apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
          have hq2 : q p ≤ 1 / 2 := by dsimp only [q]; rw [div_le_iff₀ (by linarith)]; linarith
          exact exp_neg_two_mul_le_one_sub (hq p hp).1 hq2
  have hEU_eq : EU = ∑ A ∈ P.powerset, bonfPoly (2 * d) A.card * prodWeight P q A := by
    have hsplit : P.powerset.filter (fun S => S.card ≤ 2 * d) =
        (Finset.range (2 * d + 1)).biUnion (fun i => P.powersetCard i) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro ⟨hSP, hcard⟩; exact ⟨S.card, by omega, hSP, rfl⟩
      · rintro ⟨i, hi, hSP, rfl⟩; exact ⟨hSP, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * d + 1) : Set ℕ)
        (fun i => P.powersetCard i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSj
      exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
    calc EU = ∑ i ∈ Finset.range (2 * d + 1),
            ∑ S ∈ P.powersetCard i, ((-1 : ℝ) ^ S.card) * ∏ p ∈ S, q p := by
          dsimp only [EU]; rw [hsplit, Finset.sum_biUnion hdisj]
      _ = ∑ i ∈ Finset.range (2 * d + 1),
            ((-1 : ℝ) ^ i) * ∑ S ∈ P.powersetCard i, ∏ p ∈ S, q p := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ∑ i ∈ Finset.range (2 * d + 1),
            ((-1 : ℝ) ^ i) * ∑ A ∈ P.powerset, ((A.card.choose i : ℕ) : ℝ) * prodWeight P q A := by
          refine Finset.sum_congr rfl fun i _ => by rw [sum_prodWeight_choose]
      _ = ∑ A ∈ P.powerset, bonfPoly (2 * d) A.card * prodWeight P q A := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => ?_
          unfold bonfPoly; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hED_eq : ED = ∑ A ∈ P.powerset, ((A.card.choose (2 * d) : ℕ) : ℝ) * prodWeight P q A :=
    (sum_prodWeight_choose P q (2 * d)).symm
  have hV_eq : V = ∑ A ∈ P.powerset, (if A.card = 0 then (1 : ℝ) else 0) * prodWeight P q A := by
    rw [Finset.sum_eq_single ∅]
    · simp [prodWeight, V]
    · intro A _ hAne
      have : A.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)
      simp [this]
    · intro h; exact absurd (Finset.empty_mem_powerset P) h
  have hV_le_EU : V ≤ EU := by
    rw [hV_eq, hEU_eq]
    apply Finset.sum_le_sum; intro A hA
    exact mul_le_mul_of_nonneg_right (bonfPoly_even_ge d A.card)
      (prodWeight_nonneg hq (Finset.mem_powerset.mp hA))
  have hED_nn : 0 ≤ ED :=
    Finset.sum_nonneg fun S hS => Finset.prod_nonneg fun p hp =>
      (hq p ((Finset.mem_powersetCard.mp hS).1 hp)).1
  have hED_le : ED ≤ (1 / 2 : ℝ) ^ (2 * d) := by
    have hpow_fac : (100 : ℕ) ^ (2 * d) ≤ (2 * d).factorial :=
      pow_le_factorial_of_ge (by omega)
    have hpow_facR : (100 : ℝ) ^ (2 * d) ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast hpow_fac
    have hsum_nn : 0 ≤ ∑ p ∈ P, q p := Finset.sum_nonneg fun p hp => (hq p hp).1
    calc ED ≤ (∑ p ∈ P, q p) ^ (2 * d) / ((2 * d).factorial : ℝ) :=
          sum_powersetCard_prod_le P q (fun p hp => (hq p hp).1) (2 * d)
      _ ≤ (50 : ℝ) ^ (2 * d) / ((2 * d).factorial : ℝ) := by gcongr
      _ ≤ (50 : ℝ) ^ (2 * d) / (100 : ℝ) ^ (2 * d) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ (2 * d) := by rw [← div_pow]; norm_num
  have hEU_sub : EU - V ≤ ED := by
    rw [hEU_eq, hV_eq, hED_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro A hA
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (prodWeight_nonneg hq (Finset.mem_powerset.mp hA))
    have hodd : bonfPoly (2 * (d - 1) + 1) A.card ≤ if A.card = 0 then (1 : ℝ) else 0 :=
      bonfPoly_odd_le (d - 1) A.card
    have h2d : 2 * (d - 1) + 1 + 1 = 2 * d := by omega
    have hdiff := bonfPoly_sub_pred (2 * (d - 1) + 1) A.card
    rw [h2d] at hdiff
    have hsign : (-1 : ℝ) ^ (2 * d) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul] at hdiff
    linarith
  exact ⟨hV_ge, hV_le_EU, hED_nn, hED_le, hEU_sub⟩

/-- Dyadic block partition of `Nat.primesLE ⌊z⌋₊` into `J` disjoint blocks
with bounded reciprocal sums. -/
lemma dyadic_blocks_partition {z : ℝ} (hz : 4 ≤ z) :
    let J : ℕ := Nat.clog 2 (Nat.ceil (Real.log z / Real.log 2)) + 1
    let P : ℕ → Finset ℕ := fun j =>
      (Nat.primesLE ⌊z ^ ((1 / 2 : ℝ) ^ j)⌋₊).filter
        (fun p : ℕ => z ^ ((1 / 2 : ℝ) ^ (j + 1)) < (p : ℝ))
    (∀ j ∈ Finset.range J, ∀ p ∈ P j, p.Prime) ∧
    Set.PairwiseDisjoint (Finset.range J : Set ℕ) P ∧
    (Finset.range J).biUnion P = Nat.primesLE ⌊z⌋₊ ∧
    (∀ j ∈ Finset.range J, ∑ p ∈ P j, (1 / (p : ℝ)) ≤ 50) := by
  classical
  intro J P
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ_pos : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have h2J_gt : Real.log z / Real.log 2 < (2 : ℝ) ^ J := by
    have h1 : Real.log z / Real.log 2 ≤ (Nat.ceil (Real.log z / Real.log 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.log z / Real.log 2) ≤ 2 ^ (J - 1) := by
      have : J - 1 = Nat.clog 2 (Nat.ceil (Real.log z / Real.log 2)) := by omega
      rw [this]; exact Nat.le_pow_clog (by norm_num) _
    have h2R : (Nat.ceil (Real.log z / Real.log 2) : ℝ) ≤ (2 : ℝ) ^ (J - 1) := by exact_mod_cast h2
    have h3 : (2 : ℝ) ^ (J - 1) < (2 : ℝ) ^ J := by
      have hJeq : J = (J - 1) + 1 := by omega
      conv_rhs => rw [hJeq, pow_succ]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (J - 1) by positivity]
    linarith
  have hz_low : z ^ ((1 / 2 : ℝ) ^ J) < 2 := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hz_pos _) (by norm_num),
      Real.log_rpow hz_pos]
    have h1 := (div_lt_iff₀ hlog2_pos).mp h2J_gt
    have hpow : (1 / 2 : ℝ) ^ J = ((2 : ℝ) ^ J)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow, inv_mul_lt_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j _ p hp
    exact (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)).2
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have haux : ∀ a b : ℕ, a < b → p ∈ P a → p ∈ P b → False := by
      intro a b hab hpa hpb
      have hp_lo : z ^ ((1 / 2 : ℝ) ^ (a + 1)) < (p : ℝ) := (Finset.mem_filter.mp hpa).2
      have hp_hi : (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ b) := by
        have hmem := Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hpb).1)
        exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
      have hexp : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmon : z ^ ((1 / 2 : ℝ) ^ b) ≤ z ^ ((1 / 2 : ℝ) ^ (a + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      linarith
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact haux i j hlt hpi hpj
    · exact haux j i hgt hpj hpi
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, P, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, hpj, _⟩
      have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hpj)
      have hle : (p : ℝ) ≤ z := by
        have h1 : (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j) :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
        have h2 : z ^ ((1 / 2 : ℝ) ^ j) ≤ z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (pow_le_one₀ (by norm_num) (by norm_num))
        simpa using h1.trans h2
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hle), hmem.2⟩
    · intro hp
      have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)
      have hp_le : (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ 0) := by
        simpa using
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
      have hp_gt : z ^ ((1 / 2 : ℝ) ^ J) < (p : ℝ) :=
        lt_of_lt_of_le hz_low (by exact_mod_cast hmem.2.two_le)
      have hex : ∃ j < J, z ^ ((1 / 2 : ℝ) ^ (j + 1)) < (p : ℝ) ∧
          (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j) := by
        have hind : ∀ m : ℕ, z ^ ((1 / 2 : ℝ) ^ m) < (p : ℝ) →
            ∃ j < m, z ^ ((1 / 2 : ℝ) ^ (j + 1)) < (p : ℝ) ∧
              (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j) := by
          intro m
          induction m with
          | zero => intro h; linarith
          | succ m ihm =>
            intro hgt
            by_cases hle : (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ m)
            · exact ⟨m, Nat.lt_succ_self m, hgt, hle⟩
            · push Not at hle
              obtain ⟨j, hj, h1, h2⟩ := ihm hle
              exact ⟨j, by omega, h1, h2⟩
        exact hind J hp_gt
      rcases hex with ⟨j, hj, hlo, hhi⟩
      exact ⟨j, hj, Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hhi), hmem.2⟩, hlo⟩
  · intro j _
    set lo := z ^ ((1 / 2 : ℝ) ^ (j + 1))
    set hi := z ^ ((1 / 2 : ℝ) ^ j)
    by_cases hlo2 : 2 ≤ lo
    · have hle : lo ≤ hi := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity])
      have hm := (abs_le.mp (mertens_second_diff hlo2 hle)).2
      have hsub : P j ⊆ (Nat.primesLE ⌊hi⌋₊).filter (fun p : ℕ => ⌊lo⌋₊ < p) := by
        intro p hp; rw [Finset.mem_filter] at hp ⊢
        refine ⟨hp.1, ?_⟩
        exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (by positivity)) hp.2)
      have hratio : Real.log hi / Real.log lo = 2 := by
        dsimp only [hi, lo]
        rw [Real.log_rpow hz_pos, Real.log_rpow hz_pos, pow_succ]
        have h1 : (1 / 2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hlogz_pos.ne', h1]
      have hloglo2 : 69 / 100 ≤ Real.log lo := by
        have := Real.log_le_log (by norm_num) hlo2
        linarith [Real.log_two_gt_d9]
      have h33 : 33 / Real.log lo ≤ 49 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc ∑ p ∈ P j, (1 / (p : ℝ))
          ≤ ∑ p ∈ (Nat.primesLE ⌊hi⌋₊).filter (fun p : ℕ => ⌊lo⌋₊ < p), (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log hi / Real.log lo) + 33 / Real.log lo := by linarith
        _ = Real.log 2 + 33 / Real.log lo := by rw [hratio]
        _ ≤ 50 := by linarith [Real.log_two_lt_d9]
    · push Not at hlo2
      have hhi4 : hi < 4 := by
        have hsq : hi = lo ^ 2 := by
          dsimp only [hi, lo]
          rw [← Real.rpow_natCast (z ^ ((1 / 2 : ℝ) ^ (j + 1))) 2, ← Real.rpow_mul hz_pos.le]
          congr 1; rw [pow_succ]; norm_num; ring
        rw [hsq]; nlinarith [show (0 : ℝ) ≤ lo by positivity]
      have hsub : P j ⊆ Finset.Icc 2 3 := by
        intro p hp
        have hmem := Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)
        have hle : (p : ℝ) ≤ hi :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
        have hp4 : p < 4 := by exact_mod_cast (lt_of_le_of_lt hle hhi4)
        exact Finset.mem_Icc.mpr ⟨hmem.2.two_le, by omega⟩
      have h23 : ∑ p ∈ Finset.Icc (2 : ℕ) 3, (1 / (p : ℝ)) ≤ 50 := by
        have hI : Finset.Icc (2 : ℕ) 3 = {2, 3} := by decide
        rw [hI, Finset.sum_pair (by norm_num)]; norm_num
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hsub (fun _ _ _ => by positivity)).trans h23

/-- Pointwise evaluation of block Bonferroni polynomials against `K = #{p ∈ P : Ap p n = 1}`. -/
lemma bonf_block_eval (P : Finset ℕ) (d : ℕ) (n : ℤ) :
    let K := (P.filter (fun p => Ap p n = 1)).card
    (∏ p ∈ P, (1 - Ap p n) = if K = 0 then (1 : ℝ) else 0) ∧
    (∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * d),
      ((-1 : ℝ) ^ S.card) * ∏ p ∈ S, Ap p n = bonfPoly (2 * d) K) ∧
    (∑ S ∈ P.powersetCard (2 * d), ∏ p ∈ S, Ap p n = ((K.choose (2 * d) : ℕ) : ℝ)) := by
  classical
  intro K
  have hprod_ind : ∀ S ⊆ P, ∏ p ∈ S, Ap p n =
      if S ⊆ P.filter (fun p => Ap p n = 1) then (1 : ℝ) else 0 := by
    intro S hSP
    split_ifs with hsub
    · apply Finset.prod_eq_one; intro p hp
      exact (Finset.mem_filter.mp (hsub hp)).2
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨p0, hp0S, hp0not⟩
      apply Finset.prod_eq_zero hp0S
      by_contra hne
      exact hp0not (Finset.mem_filter.mpr ⟨hSP hp0S, Ap_eq_one_of_ne_zero hne⟩)
  have hS : ∏ p ∈ P, (1 - Ap p n) = if K = 0 then (1 : ℝ) else 0 := by
    dsimp only [K]
    split_ifs with h0
    · apply Finset.prod_eq_one; intro p hp
      have hnot : p ∉ P.filter (fun p => Ap p n = 1) := by
        rw [Finset.card_eq_zero.mp h0]; simp
      have hAp0 : Ap p n = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Ap_eq_one_of_ne_zero hne⟩)
      linarith
    · have hne : (P.filter (fun p => Ap p n = 1)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rcases hne with ⟨p0, hp0⟩
      rw [Finset.mem_filter] at hp0
      apply Finset.prod_eq_zero hp0.1; linarith
  have hD : ∀ i : ℕ, ∑ S ∈ P.powersetCard i, ∏ p ∈ S, Ap p n = ((K.choose i : ℕ) : ℝ) := by
    intro i
    have h1 : ∑ S ∈ P.powersetCard i, ∏ p ∈ S, Ap p n =
        (((P.powersetCard i).filter (fun S => S ⊆ P.filter (fun p => Ap p n = 1))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hprod_ind S (Finset.mem_powersetCard.mp hS).1]
      split_ifs <;> simp
    have h2 : (P.powersetCard i).filter (fun S => S ⊆ P.filter (fun p => Ap p n = 1)) =
        (P.filter (fun p => Ap p n = 1)).powersetCard i := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
        fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (Finset.filter_subset _ _), hc⟩, hsub⟩⟩
    rw [h1, h2, Finset.card_powersetCard]
  have hU : ∑ S ∈ P.powerset.filter (fun S => S.card ≤ 2 * d),
      ((-1 : ℝ) ^ S.card) * ∏ p ∈ S, Ap p n = bonfPoly (2 * d) K := by
    have hsplit : P.powerset.filter (fun S => S.card ≤ 2 * d) =
        (Finset.range (2 * d + 1)).biUnion (fun i => P.powersetCard i) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨hSP, hc⟩ => ⟨S.card, by omega, hSP, rfl⟩,
        fun ⟨i, hi, hSP, hc⟩ => ⟨hSP, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * d + 1) : Set ℕ)
        (fun i => P.powersetCard i) := by
      intro i _ k _ hik
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSk
      exact hik ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSk).2)
    rw [hsplit, Finset.sum_biUnion hdisj]
    unfold bonfPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hD i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  exact ⟨hS, hU, hD (2 * d)⟩

/-- Multi-block product-weight lower bound: `(1 - α^2) * ∏ V_j ≤ ∏ EU_j - ∑ ED_j * ∏_{i≠j} EU_i`. -/
lemma bonf_blocks_product_ge (J L : ℕ) (Vblk EU ED : ℕ → ℝ)
    (hblk : ∀ j ∈ Finset.range J,
      Real.exp (-100) ≤ Vblk j ∧ Vblk j ≤ EU j ∧ 0 ≤ ED j ∧
      ED j ≤ (1 / 2 : ℝ) ^ (2 * (L + 10000 + j)) ∧ EU j - Vblk j ≤ ED j) :
    (1 - (((2 : ℝ)⁻¹) ^ L) ^ 2) * (∏ j ∈ Finset.range J, Vblk j) ≤
      ∏ j ∈ Finset.range J, EU j -
        ∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i := by
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  set Vtot : ℝ := ∏ j ∈ Finset.range J, Vblk j
  have hVtot_pos : 0 < Vtot :=
    Finset.prod_pos fun j hj => lt_of_lt_of_le (Real.exp_pos _) (hblk j hj).1
  set c20k : ℝ := (1 / 2 : ℝ) ^ 20000
  have hhalf_tiny : c20k * Real.exp 100 ≤ 1 / 4 := by
    dsimp only [c20k]
    have he4 : Real.exp 100 ≤ (2 : ℝ) ^ 200 := by
      have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 100 = (Real.exp 1) ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 4 ^ 100 := by gcongr
        _ = (2 : ℝ) ^ 200 := by
            have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [this, ← pow_mul]
    have hsplit : (1 / 2 : ℝ) ^ 20000 = (1 / 2 : ℝ) ^ 200 * (1 / 2 : ℝ) ^ 19800 := by
      rw [← pow_add]
    have hcancel : (1 / 2 : ℝ) ^ 200 * (2 : ℝ) ^ 200 = 1 := by
      rw [← mul_pow]; norm_num
    have hrem : (1 / 2 : ℝ) ^ 19800 ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ 19800 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    calc (1 / 2 : ℝ) ^ 20000 * Real.exp 100
        ≤ (1 / 2 : ℝ) ^ 20000 * (2 : ℝ) ^ 200 := by gcongr
      _ = ((1 / 2 : ℝ) ^ 200 * (2 : ℝ) ^ 200) * (1 / 2 : ℝ) ^ 19800 := by
          rw [hsplit, mul_right_comm]
      _ = (1 / 2 : ℝ) ^ 19800 := by rw [hcancel, one_mul]
      _ ≤ 1 / 4 := hrem
  have hgeom4 : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    have hgen : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hgen J]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J by positivity]
  have hVinv : ∀ j ∈ Finset.range J, 1 / Vblk j ≤ Real.exp 100 := by
    intro j hj
    have hVp : 0 < Vblk j := lt_of_lt_of_le (Real.exp_pos _) (hblk j hj).1
    rw [div_le_iff₀ hVp]
    have : Real.exp 100 * Real.exp (-100) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [(hblk j hj).1, Real.exp_pos 100]
  have hpow_split : ∀ j : ℕ, (1 / 2 : ℝ) ^ (2 * (L + 10000 + j)) =
      α ^ 2 * c20k * (1 / 4 : ℝ) ^ j := by
    intro j
    dsimp only [c20k]
    have hL1 : α = (1 / 2 : ℝ) ^ L := by dsimp [α]; norm_num
    have h1 : (1 / 2 : ℝ) ^ (2 * L) = ((1 / 2 : ℝ) ^ L) ^ 2 := by rw [mul_comm, pow_mul]
    have h2 : (1 / 2 : ℝ) ^ (2 * j) = (1 / 4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [hL1, show 2 * (L + 10000 + j) = 2 * L + 20000 + 2 * j by omega,
      pow_add, pow_add, h1, h2]
  have hα_le1 : α ^ 2 ≤ 1 := by
    have : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ α by positivity]
  have hprod_ratio : ∏ j ∈ Finset.range J, (EU j / Vblk j) ≤ 2 := by
    have hterm : ∀ j ∈ Finset.range J,
        EU j / Vblk j ≤ Real.exp ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) := by
      intro j hj
      obtain ⟨hVge, _, _, hEDle, hsub⟩ := hblk j hj
      have hVp : 0 < Vblk j := lt_of_lt_of_le (Real.exp_pos _) hVge
      have h1 : EU j / Vblk j ≤ 1 + ED j / Vblk j := by
        rw [div_le_iff₀ hVp]; field_simp [hVp.ne']; linarith
      have h2 : ED j / Vblk j ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
        calc ED j / Vblk j = ED j * (1 / Vblk j) := by ring
          _ ≤ (1 / 2 : ℝ) ^ (2 * (L + 10000 + j)) * Real.exp 100 :=
              mul_le_mul hEDle (hVinv j hj) (by positivity) (by positivity)
          _ = α ^ 2 * (c20k * Real.exp 100) * (1 / 4 : ℝ) ^ j := by
              rw [hpow_split j, mul_right_comm (α ^ 2 * c20k), mul_assoc (α ^ 2) c20k]
          _ ≤ 1 * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
              have hnn : 0 ≤ c20k * Real.exp 100 := by positivity
              have hnn4 : 0 ≤ (1 / 4 : ℝ) ^ j := by positivity
              have hmul : α ^ 2 * (c20k * Real.exp 100) ≤ 1 * (1 / 4 : ℝ) :=
                mul_le_mul hα_le1 hhalf_tiny hnn zero_le_one
              exact mul_le_mul_of_nonneg_right hmul hnn4
          _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by ring
      exact (h1.trans (by linarith)).trans (Real.add_one_le_exp _)
    calc ∏ j ∈ Finset.range J, (EU j / Vblk j)
        ≤ ∏ j ∈ Finset.range J, Real.exp ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) :=
          Finset.prod_le_prod₀ (fun j hj => by
            have hVp : 0 < Vblk j := lt_of_lt_of_le (Real.exp_pos _) (hblk j hj).1
            exact div_nonneg (hVp.le.trans (hblk j hj).2.1) hVp.le) hterm
      _ = Real.exp (∑ j ∈ Finset.range J, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 2) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]; linarith
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hprod_ge : Vtot ≤ ∏ j ∈ Finset.range J, EU j :=
    Finset.prod_le_prod₀ (fun j hj => (Real.exp_pos _).le.trans (hblk j hj).1)
      (fun j hj => (hblk j hj).2.1)
  have hsub_le : ∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i ≤
      α ^ 2 * Vtot := by
    have hterm_le : ∀ j ∈ Finset.range J,
        ED j * ∏ i ∈ (Finset.range J).erase j, EU i ≤
          (1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot := by
      intro j hj
      obtain ⟨hVge, hVle, hEDnn, hEDle, _⟩ := hblk j hj
      have hVp : 0 < Vblk j := lt_of_lt_of_le (Real.exp_pos _) hVge
      have hprod_erase : ∏ i ∈ (Finset.range J).erase j, EU i ≤ 2 * (Vtot / Vblk j) := by
        have h1 : ∏ i ∈ (Finset.range J).erase j, EU i =
            (∏ i ∈ (Finset.range J).erase j, Vblk i) *
              ∏ i ∈ (Finset.range J).erase j, (EU i / Vblk i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hVi : Vblk i ≠ 0 :=
            (lt_of_lt_of_le (Real.exp_pos _) (hblk i (Finset.mem_of_mem_erase hi)).1).ne'
          field_simp [hVi]
        have h2 : ∏ i ∈ (Finset.range J).erase j, Vblk i = Vtot / Vblk j := by
          dsimp only [Vtot]; rw [← Finset.mul_prod_erase (Finset.range J) Vblk hj]
          field_simp [hVp.ne']
        have h3 : ∏ i ∈ (Finset.range J).erase j, (EU i / Vblk i) ≤
            ∏ i ∈ Finset.range J, (EU i / Vblk i) := by
          rw [← Finset.mul_prod_erase (Finset.range J) (fun i => EU i / Vblk i) hj]
          have hge1 : 1 ≤ EU j / Vblk j := (one_le_div hVp).mpr hVle
          have hnn : 0 ≤ ∏ i ∈ (Finset.range J).erase j, (EU i / Vblk i) :=
            Finset.prod_nonneg fun i hi => by
              have hVi : 0 < Vblk i :=
                lt_of_lt_of_le (Real.exp_pos _) (hblk i (Finset.mem_of_mem_erase hi)).1
              exact div_nonneg (hVi.le.trans (hblk i (Finset.mem_of_mem_erase hi)).2.1) hVi.le
          nlinarith
        rw [h1, h2]
        have hm := mul_le_mul_of_nonneg_left (h3.trans hprod_ratio) (div_nonneg hVtot_pos.le hVp.le)
        linarith
      calc ED j * ∏ i ∈ (Finset.range J).erase j, EU i
          ≤ ED j * (2 * (Vtot / Vblk j)) := mul_le_mul_of_nonneg_left hprod_erase hEDnn
        _ = 2 * (ED j * (1 / Vblk j)) * Vtot := by ring
        _ ≤ 2 * ((1 / 2 : ℝ) ^ (2 * (L + 10000 + j)) * Real.exp 100) * Vtot := by
            have hm := mul_le_mul hEDle (hVinv j hj) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm (by norm_num)) hVtot_pos.le
        _ = (2 * (c20k * Real.exp 100)) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot := by
            rw [hpow_split j]
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ ≤ (1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot := by
            have hnn : 0 ≤ α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot := by positivity
            have h2t : 2 * (c20k * Real.exp 100) ≤ 1 / 2 :=
              (mul_le_mul_of_nonneg_left hhalf_tiny (by norm_num)).trans (by norm_num)
            calc (2 * (c20k * Real.exp 100)) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot
                = (2 * (c20k * Real.exp 100)) * (α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot) := by
                  simp only [mul_assoc]
              _ ≤ (1 / 2 : ℝ) * (α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot) :=
                  mul_le_mul_of_nonneg_right h2t hnn
              _ = (1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot := by simp only [mul_assoc]
    calc ∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i
        ≤ ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ j * Vtot) :=
          Finset.sum_le_sum hterm_le
      _ = ((1 / 2 : ℝ) * α ^ 2 * Vtot) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((1 / 2 : ℝ) * α ^ 2 * Vtot) * (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hgeom4 (by positivity)
      _ ≤ α ^ 2 * Vtot := by nlinarith [show 0 ≤ α ^ 2 * Vtot by positivity]
  linarith

/-- First moment of `S_z` (Section 3.1): for every integer `L ≥ 20` and `α = 2^(-L)`,
`∑_{n ∈ I} S_z(n) ≥ (1 - α^2 - ε) * X * V(z)` for all sufficiently large `X`. -/
lemma first_moment_Sz (L : ℕ) (hL : 20 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let z : ℝ := (X : ℝ) ^ α
      (1 - α ^ 2 - ε) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Sz z n := by
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  set T : ℕ := L + 10000
  have h4T_le : (4 * (T : ℝ) + 4) * α ≤ 1 / 4 := by
    have hpow : 16 * (L + 10001) ≤ 2 ^ L := by
      have hind : ∀ n : ℕ, 16 * ((n + 20) + 10001) ≤ 2 ^ (n + 20) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          have h2p : 2 ^ (n + 1 + 20) = 2 * 2 ^ (n + 20) := by
            rw [show n + 1 + 20 = (n + 20) + 1 by omega, pow_succ']
          linarith
      have := hind (L - 20)
      rwa [show L - 20 + 20 = L by omega] at this
    have hpowR : (16 * (L + 10001) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow
    have hα_eq : α = ((2 : ℝ) ^ L)⁻¹ := by simp [α, inv_pow]
    rw [hα_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
    have hT_cast : (T : ℝ) = (L : ℝ) + 10000 := by exact_mod_cast rfl
    linarith
  have ht_z : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have ht_log_div : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 2 : ℝ))
      atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa using h2.pow 2
    refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  filter_upwards [(tendsto_atTop.mp ht_z) 4,
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_log_div)
      (ε * Real.exp (-100) / 100) (by positivity)),
    eventually_ge_atTop 16] with X hz4 hlogX2 hX16
  classical
  intro I α' z
  change (1 - α ^ 2 - ε) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Sz z n
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hz_pos : 0 < z := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set J : ℕ := Nat.clog 2 (Nat.ceil (Real.log z / Real.log 2)) + 1
  let P : ℕ → Finset ℕ := fun j =>
    (Nat.primesLE ⌊z ^ ((1 / 2 : ℝ) ^ j)⌋₊).filter
      (fun p : ℕ => z ^ ((1 / 2 : ℝ) ^ (j + 1)) < (p : ℝ))
  obtain ⟨hP_prime, hP_disj, hP_union, hP_sum50⟩ := dyadic_blocks_partition hz4
  let deg : ℕ → ℕ := fun j => T + j
  let FU : ℕ → Finset (Finset ℕ) := fun j => (P j).powerset.filter (fun S => S.card ≤ 2 * deg j)
  let FD : ℕ → Finset (Finset ℕ) := fun j => (P j).powersetCard (2 * deg j)
  let wU : ℕ → Finset ℕ → ℝ := fun _ S => (-1 : ℝ) ^ S.card
  let Ublk : ℕ → ℤ → ℝ := fun j n => ∑ S ∈ FU j, wU j S * ∏ p ∈ S, Ap p n
  let Dblk : ℕ → ℤ → ℝ := fun j n => ∑ S ∈ FD j, (1 : ℝ) * ∏ p ∈ S, Ap p n
  let EU : ℕ → ℝ := fun j => ∑ S ∈ FU j, wU j S * ∏ p ∈ S, (1 / (p : ℝ))
  let ED : ℕ → ℝ := fun j => ∑ S ∈ FD j, (1 : ℝ) * ∏ p ∈ S, (1 / (p : ℝ))
  let Vblk : ℕ → ℝ := fun j => ∏ p ∈ P j, (1 - 1 / (p : ℝ))
  have hpt : ∀ n : ℤ,
      ∏ j ∈ Finset.range J, Ublk j n -
        ∑ j ∈ Finset.range J, Dblk j n * ∏ i ∈ (Finset.range J).erase j, Ublk i n ≤
      Sz z n := by
    intro n
    have hSz_eq : Sz z n = ∏ j ∈ Finset.range J, ∏ p ∈ P j, (1 - Ap p n) := by
      unfold Sz; rw [← hP_union, Finset.prod_biUnion hP_disj]
    rw [hSz_eq]
    have htele := prod_ge_bonf_telescope (Finset.range J)
      (fun j => Ublk j n - Dblk j n) (fun j => ∏ p ∈ P j, (1 - Ap p n)) (fun j => Ublk j n)
      (fun j _ => by
        obtain ⟨hS, hU, hD⟩ := bonf_block_eval (P j) (deg j) n
        have hD' : Dblk j n =
            (((P j).filter (fun p => Ap p n = 1)).card.choose (2 * deg j) : ℝ) := by
          dsimp only [Dblk, FD]; simp_rw [one_mul]; exact hD
        rw [hS, hD']
        have hU' : Ublk j n = bonfPoly (2 * deg j) ((P j).filter (fun p => Ap p n = 1)).card := hU
        rw [hU']
        have hodd := bonfPoly_odd_le (deg j - 1) ((P j).filter (fun p => Ap p n = 1)).card
        have h2d : 2 * (deg j - 1) + 1 + 1 = 2 * deg j := by dsimp [deg, T]; omega
        have hdiff := bonfPoly_sub_pred (2 * (deg j - 1) + 1)
          ((P j).filter (fun p => Ap p n = 1)).card
        rw [h2d] at hdiff
        have hsign : (-1 : ℝ) ^ (2 * deg j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        rw [hsign, one_mul] at hdiff; linarith)
      (fun j _ => by
        obtain ⟨hS, hU, _⟩ := bonf_block_eval (P j) (deg j) n
        rw [hS]; exact (bonfPoly_even_ge (deg j) _).trans_eq hU.symm)
      (fun j _ => by
        obtain ⟨hS, _, _⟩ := bonf_block_eval (P j) (deg j) n
        rw [hS]; split_ifs <;> norm_num)
    simpa [sub_sub_cancel] using htele
  set Mmax : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hMmax_bound : ∀ F' : ℕ → Finset (Finset ℕ),
      (∀ j ∈ Finset.range J, ∀ S ∈ F' j, S ⊆ P j ∧ S.card ≤ 2 * deg j) →
      ∀ g ∈ (Finset.range J).pi F',
        ∏ j ∈ (Finset.range J).attach, ∏ p ∈ g j.1 j.2, p ≤ Mmax := by
    intro F' hF' g hg
    apply Nat.le_floor
    rw [Nat.cast_prod]
    have hprod_le : ∏ j ∈ (Finset.range J).attach, ((∏ p ∈ g j.1 j.2, p : ℕ) : ℝ) ≤
        ∏ j ∈ (Finset.range J).attach, z ^ ((2 * (deg j.1 : ℝ)) * ((1 / 2 : ℝ) ^ j.1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro j _
      have hg_j := hF' j.1 j.2 _ (Finset.mem_pi.mp hg j.1 j.2)
      rw [Nat.cast_prod]
      calc ∏ p ∈ g j.1 j.2, (p : ℝ)
          ≤ ∏ _p ∈ g j.1 j.2, z ^ ((1 / 2 : ℝ) ^ j.1) := by
            apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            intro p hp
            have hmem := Nat.mem_primesBelow.mp
              (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp (hg_j.1 hp)).1)
            exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
        _ = (z ^ ((1 / 2 : ℝ) ^ j.1)) ^ (g j.1 j.2).card := Finset.prod_const _
        _ = z ^ (((g j.1 j.2).card : ℝ) * ((1 / 2 : ℝ) ^ j.1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le, mul_comm]
        _ ≤ z ^ ((2 * (deg j.1 : ℝ)) * ((1 / 2 : ℝ) ^ j.1)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            gcongr; exact_mod_cast hg_j.2
    have hsum_exp : ∑ j ∈ (Finset.range J).attach, (2 * (deg j.1 : ℝ)) * ((1 / 2 : ℝ) ^ j.1) ≤
        4 * (T : ℝ) + 4 := by
      rw [Finset.sum_attach (Finset.range J) (fun j => (2 * (deg j : ℝ)) * ((1 / 2 : ℝ) ^ j))]
      have hrew : ∑ j ∈ Finset.range J, (2 * (deg j : ℝ)) * ((1 / 2 : ℝ) ^ j) =
          (2 * (T : ℝ)) * (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) +
            2 * (∑ j ∈ Finset.range J, (j : ℝ) * ((1 / 2 : ℝ) ^ j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [deg, Nat.cast_add]; ring
      rw [hrew]
      have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith [sum_half_pow_le_two J, sum_mul_half_pow_le_two J]
    calc ∏ j ∈ (Finset.range J).attach, ((∏ p ∈ g j.1 j.2, p : ℕ) : ℝ)
        ≤ ∏ j ∈ (Finset.range J).attach, z ^ ((2 * (deg j.1 : ℝ)) * ((1 / 2 : ℝ) ^ j.1)) := hprod_le
      _ = z ^ (∑ j ∈ (Finset.range J).attach, (2 * (deg j.1 : ℝ)) * ((1 / 2 : ℝ) ^ j.1)) :=
          (Real.rpow_sum_of_pos hz_pos _ _).symm
      _ ≤ z ^ (4 * (T : ℝ) + 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) hsum_exp
      _ = (X : ℝ) ^ ((4 * (T : ℝ) + 4) * α) := by
          dsimp only [z]; rw [← Real.rpow_mul hXpos.le, mul_comm]
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h4T_le
  have hIeq : I = Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ)) := by
    ext n; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hcrt_main : |∑ n ∈ I, ∏ j ∈ Finset.range J, Ublk j n -
      (X : ℝ) * ∏ j ∈ Finset.range J, EU j| ≤ (Mmax : ℝ) ^ 2 := by
    rw [hIeq]
    exact block_product_crt_transfer ((X : ℤ) + 1) X Mmax (Finset.range J) P hP_prime hP_disj
      FU (fun j _ S hS => Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      wU (fun _ _ S _ => by simp [wU])
      (hMmax_bound FU fun j _ S hS =>
        ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)
  have hcrt_sub : ∀ j0 ∈ Finset.range J,
      |∑ n ∈ I, (Dblk j0 n * ∏ i ∈ (Finset.range J).erase j0, Ublk i n) -
        (X : ℝ) * (ED j0 * ∏ i ∈ (Finset.range J).erase j0, EU i)| ≤ (Mmax : ℝ) ^ 2 := by
    intro j0 hj0
    let F' : ℕ → Finset (Finset ℕ) := fun j => if j = j0 then FD j else FU j
    let w' : ℕ → Finset ℕ → ℝ := fun j S => if j = j0 then (1 : ℝ) else wU j S
    have hprod_eq : ∀ n : ℤ, Dblk j0 n * ∏ i ∈ (Finset.range J).erase j0, Ublk i n =
        ∏ j ∈ Finset.range J, ∑ S ∈ F' j, w' j S * ∏ p ∈ S, Ap p n := by
      intro n; rw [← Finset.mul_prod_erase (Finset.range J) _ hj0]
      congr 1
      · simp [F', w', Dblk]
      · refine Finset.prod_congr rfl fun i hi => by simp [F', w', (Finset.mem_erase.mp hi).1, Ublk]
    have hE_eq : ED j0 * ∏ i ∈ (Finset.range J).erase j0, EU i =
        ∏ j ∈ Finset.range J, ∑ S ∈ F' j, w' j S * ∏ p ∈ S, (1 / (p : ℝ)) := by
      rw [← Finset.mul_prod_erase (Finset.range J) _ hj0]
      congr 1
      · simp [F', w', ED]
      · refine Finset.prod_congr rfl fun i hi => by simp [F', w', (Finset.mem_erase.mp hi).1, EU]
    simp_rw [hprod_eq, hE_eq, hIeq]
    exact block_product_crt_transfer ((X : ℤ) + 1) X Mmax (Finset.range J) P hP_prime hP_disj
      F' (fun j _ S hS => by
        dsimp only [F'] at hS; split_ifs at hS
        · exact (Finset.mem_powersetCard.mp hS).1
        · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      w' (fun j _ S _ => by dsimp only [w']; split_ifs <;> simp [wU])
      (hMmax_bound F' fun j _ S hS => by
        dsimp only [F'] at hS; split_ifs at hS
        · exact ⟨(Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2.le⟩
        · exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)
  have hVz_eq : Vz z = ∏ j ∈ Finset.range J, Vblk j := by
    unfold Vz; rw [← hP_union, Finset.prod_biUnion hP_disj]
  have hmain_ge : (1 - α ^ 2) * Vz z ≤
      ∏ j ∈ Finset.range J, EU j -
        ∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i := by
    rw [hVz_eq]
    exact bonf_blocks_product_ge J L Vblk EU ED fun j hj => by
      have hb := bonf_single_block_bounds (P j) (hP_prime j hj) (hP_sum50 j hj) (deg j)
        (by dsimp [deg, T]; omega)
      simpa [Vblk, EU, ED, FU, FD, wU, deg, T] using hb
  have herr_small : ((J : ℝ) + 1) * (Mmax : ℝ) ^ 2 ≤ ε * (X : ℝ) * Vz z := by
    have hMmax_sq : (Mmax : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (Mmax : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      calc (Mmax : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
        _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    have hlogX_ge : 1 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 1 ≤ (X : ℝ) := by
        have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
        linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) h1
    have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by
      dsimp only [z]; rw [Real.log_rpow hXpos]
      have hα1 : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hJ_le : (J : ℝ) + 1 ≤ 8 * Real.log (X : ℝ) := by
      have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
      have hclog : Nat.clog 2 (Nat.ceil (Real.log z / Real.log 2)) ≤
          Nat.ceil (Real.log z / Real.log 2) :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
      have hceil : (Nat.ceil (Real.log z / Real.log 2) : ℝ) < Real.log z / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hlogz_pos.le hlog2_pos.le)
      have hdiv2 : Real.log z / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith [Real.log_two_gt_d9]
      have hJcast : (J : ℝ) ≤ (Nat.ceil (Real.log z / Real.log 2) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hclog 1
      linarith
    have hVz_ge : Real.exp (-100) / Real.log (X : ℝ) ≤ Vz z := by
      have h1 := prod_primesLE_one_sub_ge (show (2 : ℝ) ≤ z by linarith)
      have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hlogz_pos hlogz_le).trans h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlogX2
    have hXhalf : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (ε * Real.exp (-100) / 100) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mp hlogX2.le
    have hJ_bound : ((J : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ≤
        ε * Real.exp (-100) * (X : ℝ) := by
      calc ((J : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ)
          ≤ (8 * Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) := by gcongr
        _ = 8 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ 8 * ((ε * Real.exp (-100) / 100) * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
            gcongr
        _ = (8 / 100) * ε * Real.exp (-100) *
              ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (8 / 100) * ε * Real.exp (-100) * (X : ℝ) := by rw [hXhalf]
        _ ≤ ε * Real.exp (-100) * (X : ℝ) := by
            have : 0 ≤ ε * Real.exp (-100) * (X : ℝ) := by positivity
            linarith
    have hstep1 : ((J : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) ≤
        ε * (X : ℝ) * (Real.exp (-100) / Real.log (X : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
    calc ((J : ℝ) + 1) * (Mmax : ℝ) ^ 2
        ≤ ((J : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ ε * (X : ℝ) * (Real.exp (-100) / Real.log (X : ℝ)) := hstep1
      _ ≤ ε * (X : ℝ) * Vz z := by gcongr
  have hsum_main : (X : ℝ) * ∏ j ∈ Finset.range J, EU j - (Mmax : ℝ) ^ 2 ≤
      ∑ n ∈ I, ∏ j ∈ Finset.range J, Ublk j n := by linarith [(abs_le.mp hcrt_main).1]
  have hsum_sub : ∑ j ∈ Finset.range J,
        ∑ n ∈ I, (Dblk j n * ∏ i ∈ (Finset.range J).erase j, Ublk i n) ≤
      (X : ℝ) * (∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i) +
        (J : ℝ) * (Mmax : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range J, ∑ n ∈ I, (Dblk j n * ∏ i ∈ (Finset.range J).erase j, Ublk i n)
        ≤ ∑ j ∈ Finset.range J,
            ((X : ℝ) * (ED j * ∏ i ∈ (Finset.range J).erase j, EU i) + (Mmax : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j hj => by linarith [(abs_le.mp (hcrt_sub j hj)).2]
      _ = (X : ℝ) * (∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i) +
            (J : ℝ) * (Mmax : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
  calc (1 - α ^ 2 - ε) * (X : ℝ) * Vz z
      = (X : ℝ) * ((1 - α ^ 2) * Vz z) - ε * (X : ℝ) * Vz z := by ring
    _ ≤ (X : ℝ) * (∏ j ∈ Finset.range J, EU j -
          ∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i) -
          ((J : ℝ) + 1) * (Mmax : ℝ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hmain_ge hXpos.le
        linarith
    _ = ((X : ℝ) * ∏ j ∈ Finset.range J, EU j - (Mmax : ℝ) ^ 2) -
          ((X : ℝ) * (∑ j ∈ Finset.range J, ED j * ∏ i ∈ (Finset.range J).erase j, EU i) +
            (J : ℝ) * (Mmax : ℝ) ^ 2) := by ring
    _ ≤ (∑ n ∈ I, ∏ j ∈ Finset.range J, Ublk j n) -
          ∑ j ∈ Finset.range J, ∑ n ∈ I, (Dblk j n * ∏ i ∈ (Finset.range J).erase j, Ublk i n) := by
        linarith
    _ = ∑ n ∈ I, (∏ j ∈ Finset.range J, Ublk j n -
          ∑ j ∈ Finset.range J, Dblk j n * ∏ i ∈ (Finset.range J).erase j, Ublk i n) := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
    _ ≤ ∑ n ∈ I, Sz z n := Finset.sum_le_sum fun n _ => hpt n

/-- Averaging `S_z` over translates `0 ≤ j < H` changes the sum over `I` by at most `H`. -/
lemma sum_Bavg_ge_sum_Sz_sub (z : ℝ) (X H : ℕ) (hH : 1 ≤ H) :
    ∑ n ∈ Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ)), Sz z n - (H : ℝ) ≤
      ∑ n ∈ Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ)), Bavg z H n := by
  set I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hshift : ∀ j ∈ Finset.range H,
      ∑ n ∈ I, Sz z n - (H : ℝ) ≤ ∑ n ∈ I, Sz z (n + (j : ℤ)) := by
    intro j hj
    have hj_lt : j < H := Finset.mem_range.mp hj
    have hrew : ∑ n ∈ I, Sz z (n + (j : ℤ)) =
        ∑ m ∈ Finset.Icc ((X : ℤ) + 1 + (j : ℤ)) (2 * (X : ℤ) + (j : ℤ)), Sz z m := by
      refine Finset.sum_bij (fun n _ => n + (j : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; simp only [I, Finset.mem_Icc] at hn ⊢; omega
      · intro n1 _ n2 _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        refine ⟨m - (j : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrew]
    let I' := Finset.Icc ((X : ℤ) + 1 + (j : ℤ)) (2 * (X : ℤ) + (j : ℤ))
    have hsplit : ∑ n ∈ I, Sz z n = ∑ n ∈ I \ I', Sz z n + ∑ n ∈ I ∩ I', Sz z n := by
      have hs := Finset.sum_sdiff (s₁ := I ∩ I') (s₂ := I) Finset.inter_subset_left (f := Sz z)
      have heq : I \ (I ∩ I') = I \ I' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [heq] at hs; exact hs.symm
    have hle1 : ∑ n ∈ I ∩ I', Sz z n ≤ ∑ m ∈ I', Sz z m :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun m _ _ => Sz_nonneg z m)
    have hdiff_sub : I \ I' ⊆ Finset.Ico ((X : ℤ) + 1) ((X : ℤ) + 1 + (j : ℤ)) := by
      intro n hn
      simp only [I, I', Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
      omega
    have hle2 : ∑ n ∈ I \ I', Sz z n ≤ (H : ℝ) := by
      calc ∑ n ∈ I \ I', Sz z n
          ≤ ∑ _n ∈ I \ I', (1 : ℝ) := Finset.sum_le_sum fun n _ => Sz_le_one z n
        _ = ((I \ I').card : ℝ) := by simp
        _ ≤ ((Finset.Ico ((X : ℤ) + 1) ((X : ℤ) + 1 + (j : ℤ))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hdiff_sub
        _ = (j : ℝ) := by
            have : (Finset.Ico ((X : ℤ) + 1) ((X : ℤ) + 1 + (j : ℤ))).card = j := by
              rw [Int.card_Ico]; omega
            exact_mod_cast this
        _ ≤ (H : ℝ) := by exact_mod_cast hj_lt.le
    linarith
  calc ∑ n ∈ I, Sz z n - (H : ℝ)
      = (1 / (H : ℝ)) * ∑ _j ∈ Finset.range H, (∑ n ∈ I, Sz z n - (H : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hHpos.ne']
    _ ≤ (1 / (H : ℝ)) * ∑ j ∈ Finset.range H, ∑ n ∈ I, Sz z (n + (j : ℤ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) (by positivity)
    _ = ∑ n ∈ I, Bavg z H n := by
        rw [Finset.sum_comm, Finset.mul_sum]; rfl

/-- First moment of `B(n)` (Proposition 3.1, part 1). -/
lemma first_moment_B (L : ℕ) (hL : 20 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let z : ℝ := (X : ℝ) ^ α
      let H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
      (1 - α ^ 2 - ε) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Bavg z H n := by
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    have : ((2 : ℝ)⁻¹) ^ L ≤ ((2 : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    dsimp [α]; linarith
  have hη_pos : 0 < α * (1 - α ^ 2) := mul_pos hα_pos (by nlinarith)
  have hη_lt : α * (1 - α ^ 2) < 1 / 2 := by nlinarith
  have ht_H : Tendsto (fun X : ℕ => (X : ℝ) ^ (α * (1 - α ^ 2))) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have ht_z : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have ht_ratio : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [first_moment_Sz L hL (show 0 < ε / 2 by positivity),
    (tendsto_atTop.mp ht_H) 2, (tendsto_atTop.mp ht_z) 2,
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_ratio)
      ((ε / 2) * Real.exp (-100)) (by positivity)),
    eventually_ge_atTop 4] with X hSz hH2 hz2 hrat hX4
  intro I α' z H
  change (1 - α ^ 2 - ε) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Bavg z H n
  change (1 - α ^ 2 - ε / 2) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Sz z n at hSz
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hBge := sum_Bavg_ge_sum_Sz_sub z X H hH1
  have hH_le : (H : ℝ) ≤ (ε / 2) * (X : ℝ) * Vz z := by
    have hH_rpow : (H : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc (H : ℝ) ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) := Nat.floor_le (by positivity)
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hη_lt.le
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hVz_ge : Real.exp (-100) / Real.log (X : ℝ) ≤ Vz z := by
      have h1 := prod_primesLE_one_sub_ge hz2
      have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by
        dsimp only [z]; rw [Real.log_rpow hXpos]
        have : α ≤ 1 := by linarith
        nlinarith [Real.log_nonneg hX1]
      have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hlogz_pos hlogz_le).trans h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrat
    have h1 : Real.log (X : ℝ) ≤ (ε / 2) * Real.exp (-100) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mp hrat.le
    have hXhalf : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (ε / 2) * (X : ℝ) * (Real.exp (-100) / Real.log (X : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlogX_pos]
      calc (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ)
          ≤ (X : ℝ) ^ (1 / 2 : ℝ) * ((ε / 2) * Real.exp (-100) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
        _ = (ε / 2) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-100) := by ring
        _ = (ε / 2) * (X : ℝ) * Real.exp (-100) := by rw [hXhalf]
    exact (hH_rpow.trans h2).trans (by gcongr)
  linarith

/- ### Part 3: Uniform two-position Selberg sieve (Section 3.2) -/

/-- Forbidden residues modulo `p^2` for the two-position event `Ap p n = 0 ∧ Ap p (n + k) = 0`. -/
def apUnion (p : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter fun r =>
    r < p ∨ ((r : ℤ) + k) % ((p : ℤ) ^ 2) < (p : ℤ)

/-- Overlap count `a_p(k) = #{r ∈ [0, p) : (r + k) mod p^2 < p}`. -/
def apInter (p : ℕ) (k : ℤ) : ℕ :=
  ((Finset.range p).filter fun (r : ℕ) => ((r : ℤ) + k) % ((p : ℤ) ^ 2) < (p : ℤ)).card

/-- Two-position local density `g_k(p) = |apUnion p k| / p^2`. -/
def gk (p : ℕ) (k : ℤ) : ℝ :=
  ((apUnion p k).card : ℝ) / ((p : ℝ) ^ 2)

/-- Two-position local product `V_k(z) = ∏_{p ≤ z} (1 - g_k(p))`. -/
def Vk (z : ℝ) (k : ℤ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - gk p k)

lemma apInter_le (p : ℕ) (k : ℤ) : apInter p k ≤ p := by
  unfold apInter
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma apUnion_card_add_inter {p : ℕ} (hp : p.Prime) (k : ℤ) :
    (apUnion p k).card + apInter p k = 2 * p := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hp_lt_sq : p < p ^ 2 := by nlinarith
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  set A := Finset.range p
  set B := (Finset.range (p ^ 2)).filter fun (r : ℕ) => ((r : ℤ) + k) % ((p : ℤ) ^ 2) < (p : ℤ)
  have hU : apUnion p k = A ∪ B := by
    ext r
    simp only [apUnion, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hr, h1 | h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hr, h2⟩
    · rintro (h1 | ⟨hr, h2⟩)
      · exact ⟨lt_trans h1 hp_lt_sq, Or.inl h1⟩
      · exact ⟨hr, Or.inr h2⟩
  have hI : A ∩ B = (Finset.range p).filter fun (r : ℕ) =>
      ((r : ℤ) + k) % ((p : ℤ) ^ 2) < (p : ℤ) := by
    ext r
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_trans h1 hp_lt_sq, h2⟩⟩
  have hBcard : B.card = p := by
    have hbij : B.card = (Finset.range p).card := by
      refine Finset.card_bij (fun r _ => (((r : ℤ) + k) % ((p : ℤ) ^ 2)).toNat) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_range]
        have hnn : 0 ≤ ((r : ℤ) + k) % ((p : ℤ) ^ 2) := Int.emod_nonneg _ hp2_pos.ne'
        have hcast : ((((r : ℤ) + k) % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by
          rw [Int.toNat_of_nonneg hnn]; exact hr.2
        exact_mod_cast hcast
      · intro r1 hr1 r2 hr2 heq
        rw [Finset.mem_filter, Finset.mem_range] at hr1 hr2
        have hnn1 : 0 ≤ ((r1 : ℤ) + k) % ((p : ℤ) ^ 2) := Int.emod_nonneg _ hp2_pos.ne'
        have hnn2 : 0 ≤ ((r2 : ℤ) + k) % ((p : ℤ) ^ 2) := Int.emod_nonneg _ hp2_pos.ne'
        have hmod : ((r1 : ℤ) + k) % ((p : ℤ) ^ 2) = ((r2 : ℤ) + k) % ((p : ℤ) ^ 2) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) heq
          rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at this
        have hdiff : ((p : ℤ) ^ 2) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
          have hd : ((p : ℤ) ^ 2) ∣ (((r1 : ℤ) + k) - ((r2 : ℤ) + k)) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod |> Int.dvd_of_emod_eq_zero
          simpa using hd
        rcases hdiff with ⟨q, hq⟩
        have hlt1 : (r1 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hr1.1
        have hlt2 : (r2 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hr2.1
        have hq0 : q = 0 := by nlinarith
        have : (r1 : ℤ) = (r2 : ℤ) := by nlinarith
        exact_mod_cast this
      · intro s hs
        rw [Finset.mem_range] at hs
        set r := (((s : ℤ) - k) % ((p : ℤ) ^ 2)).toNat
        have hnn : 0 ≤ ((s : ℤ) - k) % ((p : ℤ) ^ 2) := Int.emod_nonneg _ hp2_pos.ne'
        have hr_cast : (r : ℤ) = ((s : ℤ) - k) % ((p : ℤ) ^ 2) := Int.toNat_of_nonneg hnn
        have hr_lt : r < p ^ 2 := by
          have : (r : ℤ) < (p : ℤ) ^ 2 := by rw [hr_cast]; exact Int.emod_lt_of_pos _ hp2_pos
          exact_mod_cast this
        have hsum_mod : ((r : ℤ) + k) % ((p : ℤ) ^ 2) = (s : ℤ) := by
          rw [hr_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hsub : (s : ℤ) - k + k = (s : ℤ) := by ring
          rw [hsub]
          exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt_trans hs hp_lt_sq)
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, ?_⟩
        · rw [hsum_mod]; exact_mod_cast hs
        · rw [hsum_mod, Int.toNat_natCast]
    simpa using hbij
  have hcu := Finset.card_union_add_card_inter A B
  rw [← hU, hI, Finset.card_range, hBcard] at hcu
  unfold apInter
  omega

lemma gk_bounds {p : ℕ} (hp : p.Prime) (k : ℤ) :
    1 / (p : ℝ) ≤ gk p k ∧ gk p k ≤ 2 / (p : ℝ) ∧ gk p k ≤ 1 := by
  have hsum := apUnion_card_add_inter hp k
  have hle := apInter_le p k
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard_lo : p ≤ (apUnion p k).card := by omega
  have hcard_hi : (apUnion p k).card ≤ 2 * p := by omega
  have hcard_sq : (apUnion p k).card ≤ p ^ 2 :=
    (Finset.card_filter_le _ _).trans (by simp)
  unfold gk
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hp_pos (pow_pos hp_pos 2)]
    have h1 : (p : ℝ) ≤ ((apUnion p k).card : ℝ) := by exact_mod_cast hcard_lo
    nlinarith
  · rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]
    have h1 : ((apUnion p k).card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hcard_hi
    nlinarith
  · rw [div_le_one (pow_pos hp_pos 2)]
    exact_mod_cast hcard_sq

lemma Vk_nonneg (z : ℝ) (k : ℤ) : 0 ≤ Vk z k := by
  unfold Vk
  apply Finset.prod_nonneg
  intro p hp
  have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
  linarith [(gk_bounds hp_prime k).2.2]

lemma Sz_mul_Sz_eq_ite (z : ℝ) (k n : ℤ) :
    Sz z n * Sz z (n + k) =
      if ∀ p ∈ Nat.primesLE ⌊z⌋₊, (n % ((p : ℤ) ^ 2)).toNat ∉ apUnion p k then 1 else 0 := by
  classical
  set P := Nat.primesLE ⌊z⌋₊
  have hprod : Sz z n * Sz z (n + k) = ∏ p ∈ P, ((1 - Ap p n) * (1 - Ap p (n + k))) := by
    unfold Sz; rw [← Finset.prod_mul_distrib]
  rw [hprod]
  have hfac : ∀ p ∈ P, (1 - Ap p n) * (1 - Ap p (n + k)) =
      if (n % ((p : ℤ) ^ 2)).toNat ∉ apUnion p k then (1 : ℝ) else 0 := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast pow_pos hp_prime.pos 2
    have hnn : 0 ≤ n % ((p : ℤ) ^ 2) := Int.emod_nonneg n hp2_pos.ne'
    have hlt : n % ((p : ℤ) ^ 2) < (p : ℤ) ^ 2 := Int.emod_lt_of_pos n hp2_pos
    have htoNat : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) = n % ((p : ℤ) ^ 2) := Int.toNat_of_nonneg hnn
    have hlt_nat : (n % ((p : ℤ) ^ 2)).toNat < p ^ 2 := by exact_mod_cast (htoNat.symm ▸ hlt)
    have hmod_add : (((n % ((p : ℤ) ^ 2)).toNat : ℤ) + k) % ((p : ℤ) ^ 2) =
        (n + k) % ((p : ℤ) ^ 2) := by
      rw [htoNat, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hmem : (n % ((p : ℤ) ^ 2)).toNat ∈ apUnion p k ↔
        n % ((p : ℤ) ^ 2) < (p : ℤ) ∨ (n + k) % ((p : ℤ) ^ 2) < (p : ℤ) := by
      simp only [apUnion, Finset.mem_filter, Finset.mem_range, hlt_nat, true_and, hmod_add]
      constructor
      · rintro (h1 | h2)
        · left; have : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by exact_mod_cast h1
          rwa [htoNat] at this
        · exact Or.inr h2
      · rintro (h1 | h2)
        · left; have : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by rwa [htoNat]
          exact_mod_cast this
        · exact Or.inr h2
    unfold Ap
    by_cases h1 : n % ((p : ℤ) ^ 2) < (p : ℤ) <;> by_cases h2 : (n + k) % ((p : ℤ) ^ 2) < (p : ℤ)
    · simp [h1, h2, hmem]
    · simp [h1, h2, hmem]
    · simp [h1, h2, hmem]
    · simp [h1, h2, hmem]
  rw [Finset.prod_congr rfl hfac]
  by_cases hall : ∀ p ∈ P, (n % ((p : ℤ) ^ 2)).toNat ∉ apUnion p k
  · rw [if_pos hall]
    exact Finset.prod_eq_one fun p hp => if_pos (hall p hp)
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨p, hp, hmem⟩
    exact Finset.prod_eq_zero hp (if_neg (not_not.mpr hmem))

/-- Distinct subsets of primes have distinct products. -/
lemma prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (P.powerset : Set (Finset ℕ)) := by
  intro S1 hS1 S2 hS2 heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
  have hsub : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → (∏ p ∈ A, p) = (∏ p ∈ B, p) → A ⊆ B := by
    intro A B hAP hBP hprod q hqA
    have hq_prime : q.Prime := hP q (hAP hqA)
    have hdvd : q ∣ ∏ p ∈ B, p := hprod ▸ Finset.dvd_prod_of_mem _ hqA
    rcases (hq_prime.prime.dvd_finsetProd_iff (fun p => p)).mp hdvd with ⟨p, hpB, hqp⟩
    have hp_prime : p.Prime := hP p (hBP hpB)
    rcases (Nat.dvd_prime hp_prime).mp hqp with hq1 | rfl
    · exact absurd hq1 hq_prime.ne_one
    · exact hpB
  exact Finset.Subset.antisymm (hsub S1 S2 hS1 hS2 heq) (hsub S2 S1 hS2 hS1 heq.symm)

lemma card_powerset_prod_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (R : ℕ) :
    (P.powerset.filter (fun S => ∏ p ∈ S, p ≤ R)).card ≤ R := by
  set D := P.powerset.filter (fun S => ∏ p ∈ S, p ≤ R)
  have hmaps : ∀ S ∈ D, (∏ p ∈ S, p) ∈ Finset.Icc 1 R := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.prod_pos fun p hp => (hP p (hS.1 hp)).pos, hS.2⟩
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (D : Set (Finset ℕ)) :=
    (prod_primes_injOn hP).mono (by intro S hS; exact (Finset.mem_filter.mp hS).1)
  calc D.card ≤ (Finset.Icc 1 R).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = R := by simp

lemma sum_neg_one_pow_card_powerset (A : Finset ℕ) :
    ∑ W ∈ A.powerset, (-1 : ℝ) ^ W.card = if A = ∅ then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A haA ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ W ∈ A.powerset.image (insert a), (-1 : ℝ) ^ W.card =
          -∑ W ∈ A.powerset, (-1 : ℝ) ^ W.card := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun W hW => ?_
          have haW : a ∉ W := fun h => haA (Finset.mem_powerset.mp hW h)
          rw [Finset.card_insert_of_notMem haW, pow_succ]; ring
        · intro W1 hW1 W2 hW2 heq
          have ha1 : a ∉ W1 := fun h => haA (Finset.mem_powerset.mp hW1 h)
          have ha2 : a ∉ W2 := fun h => haA (Finset.mem_powerset.mp hW2 h)
          have := congrArg (fun s => Finset.erase s a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, if_neg (Finset.insert_ne_empty a A)]; ring
    · rw [Finset.disjoint_left]
      intro W hW hWim
      rw [Finset.mem_image] at hWim
      rcases hWim with ⟨B, _, rfl⟩
      exact haA (Finset.mem_powerset.mp hW (Finset.mem_insert_self a B))

/-- Subset-based Selberg sieve weights: existence of `λ_S` with `λ_∅ = 1`, `|λ_S| ≤ 1`,
and quadratic form `∑ λ_{S₁} λ_{S₂} g(S₁ ∪ S₂) = 1 / G`. -/
lemma selberg_weights_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (R : ℕ) (hR : 1 ≤ R) :
    let D := P.powerset.filter fun S => ∏ p ∈ S, p ≤ R
    let G := ∑ S ∈ D, ∏ p ∈ S, (g p / (1 - g p))
    0 < G ∧ ∃ lam : Finset ℕ → ℝ,
      lam ∅ = 1 ∧ (∀ S ∈ D, |lam S| ≤ 1) ∧
      ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 * (∏ p ∈ S1 ∪ S2, g p) = 1 / G := by
  classical
  intro D G
  let gS : Finset ℕ → ℝ := fun S => ∏ p ∈ S, g p
  let qS : Finset ℕ → ℝ := fun S => ∏ p ∈ S, (g p / (1 - g p))
  have hqS_pos : ∀ S ⊆ P, 0 < qS S := fun S hSP =>
    Finset.prod_pos fun p hp => div_pos (hg p (hSP hp)).1 (by linarith [(hg p (hSP hp)).2])
  have hgS_pos : ∀ S ⊆ P, 0 < gS S := fun S hSP =>
    Finset.prod_pos fun p hp => (hg p (hSP hp)).1
  have hempty_D : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset P, by simpa using hR⟩
  have hG_pos : 0 < G := by
    have h1 : qS ∅ ≤ G := Finset.single_le_sum (f := qS)
      (fun S hS => (hqS_pos S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).le) hempty_D
    have h0 : qS ∅ = 1 := by simp [qS]
    linarith
  have hD_down : ∀ {S U : Finset ℕ}, S ⊆ U → U ∈ D → S ∈ D := by
    intro S U hSU hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
    refine ⟨hSU.trans hU.1, ?_⟩
    exact (Finset.prod_le_prod_of_subset_of_one_le hSU fun p hp _ => hP p (hU.1 hp)).trans hU.2
  let lam : Finset ℕ → ℝ := fun S =>
    ((-1 : ℝ) ^ S.card / (G * gS S)) * ∑ U ∈ D.filter (fun U => S ⊆ U), qS U
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · have hf : D.filter (fun U => (∅ : Finset ℕ) ⊆ U) = D := by
      ext U; simp
    simp only [lam, Finset.card_empty, pow_zero, gS, Finset.prod_empty, mul_one, hf]
    field_simp [hG_pos.ne']
    rfl
  · intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hgS_p : 0 < gS S := hgS_pos S hSP
    have hsum_nn : 0 ≤ ∑ U ∈ D.filter (fun U => S ⊆ U), qS U :=
      Finset.sum_nonneg fun U hU =>
        (hqS_pos U (Finset.mem_powerset.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hU).1).1)).le
    have habs : |lam S| = (1 / G) * ((1 / gS S) * ∑ U ∈ D.filter (fun U => S ⊆ U), qS U) := by
      simp only [lam, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (mul_pos hG_pos hgS_p), abs_of_nonneg hsum_nn]
      ring
    rw [habs, one_div, inv_mul_le_iff₀ hG_pos, mul_one]
    set TD := (P \ S).powerset.filter fun T => ∏ p ∈ S ∪ T, p ≤ R
    have hreindex : ∑ U ∈ D.filter (fun U => S ⊆ U), qS U = qS S * ∑ T ∈ TD, qS T := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun T _ => S ∪ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨⟨Finset.union_subset hSP (hT.1.trans Finset.sdiff_subset), hT.2⟩,
          Finset.subset_union_left⟩
      · intro T1 hT1 T2 hT2 heq
        have hd1 : Disjoint S T1 :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1)
        have hd2 : Disjoint S T2 :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1)
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union] at hx
        exact ⟨fun h =>
            (hx.mp (Or.inr h)).resolve_left (fun hs => Finset.disjoint_left.mp hd1 hs h),
          fun h => (hx.mpr (Or.inr h)).resolve_left (fun hs => Finset.disjoint_left.mp hd2 hs h)⟩
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hU
        refine ⟨U \ S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff hU.1.1 le_rfl), ?_⟩, Finset.union_sdiff_of_subset hU.2⟩
        rw [Finset.union_sdiff_of_subset hU.2]; exact hU.1.2
      · intro T hT
        have hd : Disjoint S T :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
        exact (Finset.prod_union hd).symm
    have hq_div_g : (1 / gS S) * qS S = ∑ E ∈ S.powerset, qS E := by
      have h1 : (1 / gS S) * qS S = ∏ p ∈ S, (g p / (1 - g p) + 1) := by
        rw [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hgp : g p ≠ 0 := (hg p (hSP hp)).1.ne'
        have h1gp : 1 - g p ≠ 0 := by linarith [(hg p (hSP hp)).2]
        field_simp [hgp, h1gp]; ring
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun E _ => by simp [qS]
    rw [hreindex, ← mul_assoc, hq_div_g, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ x ∈ S.powerset ×ˢ TD, x.1 ∪ x.2 ∈ D := by
      rintro ⟨E, T⟩ hx
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset] at hx
      have hsub : E ∪ T ⊆ S ∪ T := Finset.union_subset_union_left hx.1
      have hST : S ∪ T ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hSP (hx.2.1.trans Finset.sdiff_subset)), hx.2.2⟩
      exact hD_down hsub hST
    have hinj : Set.InjOn (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
        ((S.powerset ×ˢ TD : Finset _) : Set _) := by
      rintro ⟨E1, T1⟩ h1 ⟨E2, T2⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_filter,
        Finset.mem_powerset] at h1 h2
      have hE : E1 = E2 := by
        ext p
        have hp := Finset.ext_iff.mp heq p
        simp only [Finset.mem_union] at hp
        constructor
        · intro hp1
          rcases hp.mp (Or.inl hp1) with h | h
          · exact h
          · exact absurd (h1.1 hp1) (Finset.mem_sdiff.mp (h2.2.1 h)).2
        · intro hp2
          rcases hp.mpr (Or.inl hp2) with h | h
          · exact h
          · exact absurd (h2.1 hp2) (Finset.mem_sdiff.mp (h1.2.1 h)).2
      have hT : T1 = T2 := by
        ext p
        have hp := Finset.ext_iff.mp heq p
        simp only [Finset.mem_union] at hp
        constructor
        · intro hp1
          rcases hp.mp (Or.inr hp1) with h | h
          · exact absurd (h2.1 h) (Finset.mem_sdiff.mp (h1.2.1 hp1)).2
          · exact h
        · intro hp2
          rcases hp.mpr (Or.inr hp2) with h | h
          · exact absurd (h1.1 h) (Finset.mem_sdiff.mp (h2.2.1 hp2)).2
          · exact h
      exact Prod.ext hE hT
    have hprod_eq : ∀ x ∈ S.powerset ×ˢ TD, qS x.1 * qS x.2 = qS (x.1 ∪ x.2) := by
      rintro ⟨E, T⟩ hx
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset] at hx
      have hd : Disjoint E T := (Finset.disjoint_sdiff.mono_left hx.1).mono_right hx.2.1
      exact (Finset.prod_union hd).symm
    rw [Finset.sum_congr rfl hprod_eq]
    calc ∑ x ∈ S.powerset ×ˢ TD, qS (x.1 ∪ x.2)
        = ∑ U ∈ (S.powerset ×ˢ TD).image (fun x => x.1 ∪ x.2), qS U :=
          (Finset.sum_image (by intro x hx y hy; exact hinj hx hy)).symm
      _ ≤ ∑ U ∈ D, qS U := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro U hU
            rcases Finset.mem_image.mp hU with ⟨x, hx, rfl⟩
            exact hmaps x hx
          · intro U hU _
            exact (hqS_pos U (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)).le
  · have hdiag : ∀ E ∈ D, ∑ S ∈ D.filter (fun S => E ⊆ S), lam S * gS S =
        ((-1 : ℝ) ^ E.card * qS E) / G := by
      intro E hE
      have hterm : ∀ S ∈ D.filter (fun S => E ⊆ S),
          lam S * gS S = (1 / G) * ((-1 : ℝ) ^ S.card * ∑ U ∈ D.filter (fun U => S ⊆ U), qS U) := by
        intro S hS
        have hSP : S ⊆ P :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hgne : gS S ≠ 0 := (hgS_pos S hSP).ne'
        simp only [lam]
        field_simp [hG_pos.ne', hgne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hswap : ∑ S ∈ D.filter (fun S => E ⊆ S),
            ((-1 : ℝ) ^ S.card * ∑ U ∈ D.filter (fun U => S ⊆ U), qS U) =
          ∑ U ∈ D.filter (fun U => E ⊆ U),
            qS U * ∑ S ∈ D.filter (fun S => E ⊆ S ∧ S ⊆ U), (-1 : ℝ) ^ S.card := by
        have h1 : ∀ S ∈ D.filter (fun S => E ⊆ S),
            (-1 : ℝ) ^ S.card * ∑ U ∈ D.filter (fun U => S ⊆ U), qS U =
              ∑ U ∈ D.filter (fun U => E ⊆ U), if S ⊆ U then (-1 : ℝ) ^ S.card * qS U else 0 := by
          intro S hS
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext U; simp only [Finset.mem_filter]
          have hES : E ⊆ S := (Finset.mem_filter.mp hS).2
          exact ⟨fun ⟨hUD, hSU⟩ => ⟨⟨hUD, hES.trans hSU⟩, hSU⟩, fun ⟨⟨hUD, _⟩, hSU⟩ => ⟨hUD, hSU⟩⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => by ring)
        ext S; simp only [Finset.mem_filter]; tauto
      rw [hswap]
      have hinner : ∀ U ∈ D.filter (fun U => E ⊆ U),
          qS U * ∑ S ∈ D.filter (fun S => E ⊆ S ∧ S ⊆ U), (-1 : ℝ) ^ S.card =
            if U = E then (-1 : ℝ) ^ E.card * qS E else 0 := by
        intro U hU
        rw [Finset.mem_filter] at hU
        have hbij : ∑ S ∈ D.filter (fun S => E ⊆ S ∧ S ⊆ U), (-1 : ℝ) ^ S.card =
            (-1 : ℝ) ^ E.card * ∑ W ∈ (U \ E).powerset, (-1 : ℝ) ^ W.card := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun W _ => E ∪ W) ?_ ?_ ?_ ?_
          · intro W hW
            have hWsub : W ⊆ U \ E := Finset.mem_powerset.mp hW
            have hEUW : E ∪ W ⊆ U := Finset.union_subset hU.2 (hWsub.trans Finset.sdiff_subset)
            exact Finset.mem_filter.mpr ⟨hD_down hEUW hU.1, Finset.subset_union_left, hEUW⟩
          · intro W1 hW1 W2 hW2 heq
            have hd1 : Disjoint E W1 :=
              Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW1)
            have hd2 : Disjoint E W2 :=
              Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW2)
            ext x
            have hx := Finset.ext_iff.mp heq x
            simp only [Finset.mem_union] at hx
            exact ⟨fun h =>
                (hx.mp (Or.inr h)).resolve_left (fun he => Finset.disjoint_left.mp hd1 he h),
              fun h =>
                (hx.mpr (Or.inr h)).resolve_left (fun he => Finset.disjoint_left.mp hd2 he h)⟩
          · intro S hS
            rw [Finset.mem_filter] at hS
            refine ⟨S \ E, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.2.2 le_rfl),
              Finset.union_sdiff_of_subset hS.2.1⟩
          · intro W hW
            have hd : Disjoint E W :=
              Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)
            rw [Finset.card_union_of_disjoint hd, pow_add]
        rw [hbij, sum_neg_one_pow_card_powerset]
        have heq_iff : U \ E = ∅ ↔ U = E := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          exact ⟨fun h => Finset.Subset.antisymm h hU.2, fun h => h ▸ le_rfl⟩
        by_cases hUE : U = E
        · rw [if_pos (heq_iff.mpr hUE), if_pos hUE, hUE]; ring
        · rw [if_neg (mt heq_iff.mp hUE), if_neg hUE]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hE_mem : E ∈ D.filter (fun U => E ⊆ U) := Finset.mem_filter.mpr ⟨hE, le_rfl⟩
      rw [if_pos hE_mem]; ring
    have hsplit_union : ∀ S1 ∈ D, ∀ S2 ∈ D,
        gS (S1 ∪ S2) = gS S1 * gS S2 * ∑ E ∈ (S1 ∩ S2).powerset, (qS E)⁻¹ := by
      intro S1 hS1 S2 hS2
      have hS1P : S1 ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
      have hIntP : S1 ∩ S2 ⊆ P := Finset.inter_subset_left.trans hS1P
      have hmul : gS (S1 ∪ S2) * gS (S1 ∩ S2) = gS S1 * gS S2 := Finset.prod_union_inter
      have hinv : (gS (S1 ∩ S2))⁻¹ = ∑ E ∈ (S1 ∩ S2).powerset, (qS E)⁻¹ := by
        have h1 : (gS (S1 ∩ S2))⁻¹ = ∏ p ∈ S1 ∩ S2, ((g p / (1 - g p))⁻¹ + 1) := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hgp : g p ≠ 0 := (hg p (hIntP hp)).1.ne'
          have h1gp : 1 - g p ≠ 0 := by linarith [(hg p (hIntP hp)).2]
          field_simp [hgp, h1gp]; ring
        rw [h1, Finset.prod_add]
        refine Finset.sum_congr rfl fun E _ => by simp [qS]
      have hpos : gS (S1 ∩ S2) ≠ 0 := (hgS_pos (S1 ∩ S2) hIntP).ne'
      rw [← hinv, ← hmul]; field_simp [hpos]
    calc ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 * gS (S1 ∪ S2)
        = ∑ S1 ∈ D, ∑ S2 ∈ D,
            ∑ E ∈ D, if E ⊆ S1 ∧ E ⊆ S2 then (qS E)⁻¹ * (lam S1 * gS S1) * (lam S2 * gS S2)
              else 0 := by
          refine Finset.sum_congr rfl fun S1 hS1 => Finset.sum_congr rfl fun S2 hS2 => ?_
          rw [hsplit_union S1 hS1 S2 hS2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun E _ => by ring)
          ext E
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hD_down h1 hS1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      _ = ∑ E ∈ D, (qS E)⁻¹ *
            ((∑ S1 ∈ D.filter (fun S => E ⊆ S), lam S1 * gS S1) *
              (∑ S2 ∈ D.filter (fun S => E ⊆ S), lam S2 * gS S2)) := by
          have hcomm : ∀ S1 : Finset ℕ,
              ∑ S2 ∈ D, ∑ E ∈ D,
                (if E ⊆ S1 ∧ E ⊆ S2 then (qS E)⁻¹ * (lam S1 * gS S1) * (lam S2 * gS S2)
                  else 0) =
              ∑ E ∈ D, ∑ S2 ∈ D,
                (if E ⊆ S1 ∧ E ⊆ S2 then (qS E)⁻¹ * (lam S1 * gS S1) * (lam S2 * gS S2)
                  else 0) := fun _ => Finset.sum_comm
          rw [Finset.sum_congr rfl fun S1 _ => hcomm S1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          have h1 : ∀ S1 ∈ D,
              ∑ S2 ∈ D, (if E ⊆ S1 ∧ E ⊆ S2 then (qS E)⁻¹ * (lam S1 * gS S1) * (lam S2 * gS S2)
                else 0) =
              if E ⊆ S1 then (qS E)⁻¹ * ∑ S2 ∈ D.filter (fun S => E ⊆ S),
                (lam S1 * gS S1) * (lam S2 * gS S2) else 0 := by
            intro S1 _
            by_cases h1 : E ⊆ S1
            · rw [if_pos h1, Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => by ring)
              ext S2; simp [h1]
            · rw [if_neg h1]
              exact Finset.sum_eq_zero fun S2 _ => if_neg (fun h => h1 h.1)
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      _ = ∑ E ∈ D, qS E / G ^ 2 := by
          refine Finset.sum_congr rfl fun E hE => ?_
          rw [hdiag E hE]
          have hEP : E ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
          have hqne : qS E ≠ 0 := (hqS_pos E hEP).ne'
          have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc (qS E)⁻¹ * (((-1 : ℝ) ^ E.card * qS E / G) * ((-1 : ℝ) ^ E.card * qS E / G))
              = (((-1 : ℝ) ^ E.card) ^ 2) * (qS E / G ^ 2) := by
                field_simp [hqne, hG_pos.ne']
            _ = qS E / G ^ 2 := by rw [hsq, one_mul]
      _ = 1 / G := by
          rw [← Finset.sum_div]
          field_simp [hG_pos.ne']
          rfl

/-- Lower bound on `G_R * V` via Markov's inequality on `(∑_{p ∈ S} log p)^2`. -/
lemma selberg_GR_lower_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1 ∧ g p ≤ 2 / (p : ℝ))
    (R : ℕ) (hR : 2 ≤ R) :
    1 - (∑ S ∈ P.powerset.filter (fun S => ∏ p ∈ S, p ≤ R), ∏ p ∈ S, (g p / (1 - g p))) *
        (∏ p ∈ P, (1 - g p)) ≤
      (2 * ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
        4 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ^ 2) / (Real.log (R : ℝ)) ^ 2 := by
  classical
  set D := P.powerset.filter fun S => ∏ p ∈ S, p ≤ R
  set V := ∏ p ∈ P, (1 - g p)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hq_prod : ∀ S ∈ P.powerset,
      (∏ p ∈ S, (g p / (1 - g p))) * V = prodWeight P g S := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hVsplit : V = (∏ p ∈ S, (1 - g p)) * (∏ p ∈ P \ S, (1 - g p)) := by
      dsimp only [V]; rw [mul_comm, Finset.prod_sdiff hSP]
    rw [hVsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
    unfold prodWeight
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : 1 - g p ≠ 0 := by linarith [(hg p (hSP hp)).2.1]
    field_simp [hne]
  have hGV_eq : (∑ S ∈ D, ∏ p ∈ S, (g p / (1 - g p))) * V = ∑ S ∈ D, prodWeight P g S := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S hS => hq_prod S (Finset.mem_filter.mp hS).1
  have hcomp : 1 - ∑ S ∈ D, prodWeight P g S =
      ∑ S ∈ P.powerset.filter (fun S => R < ∏ p ∈ S, p), prodWeight P g S := by
    have hsum1 := sum_prodWeight P g
    have hsplit : ∑ S ∈ P.powerset, prodWeight P g S =
        ∑ S ∈ D, prodWeight P g S +
          ∑ S ∈ P.powerset.filter (fun S => R < ∏ p ∈ S, p), prodWeight P g S := by
      have h := Finset.sum_filter_add_sum_filter_not P.powerset (fun S => ∏ p ∈ S, p ≤ R)
        (prodWeight P g)
      simpa only [D, not_le] using h.symm
    linarith
  have hpw_nn : ∀ S ∈ P.powerset, 0 ≤ prodWeight P g S := fun S hS =>
    prodWeight_nonneg (fun p hp => ⟨(hg p hp).1.le, (hg p hp).2.1.le⟩) (Finset.mem_powerset.mp hS)
  have hmarkov : (Real.log (R : ℝ)) ^ 2 *
      ∑ S ∈ P.powerset.filter (fun S => R < ∏ p ∈ S, p), prodWeight P g S ≤
      ∑ S ∈ P.powerset, (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 * prodWeight P g S := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ P.powerset.filter (fun S => R < ∏ p ∈ S, p),
            (Real.log (R : ℝ)) ^ 2 * prodWeight P g S
        ≤ ∑ S ∈ P.powerset.filter (fun S => R < ∏ p ∈ S, p),
            (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 * prodWeight P g S := by
          apply Finset.sum_le_sum; intro S hS
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          have hlog_le : Real.log (R : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
            have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
              exact_mod_cast Finset.prod_pos fun p hp => (hP p (hS.1 hp)).pos
            have hR_lt : (R : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hS.2
            have h1 := Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) hR_lt.le
            have hlogp : Real.log (∏ p ∈ S, (p : ℝ)) = ∑ p ∈ S, Real.log (p : ℝ) :=
              Real.log_prod fun p hp => (show (p : ℝ) ≠ 0 by
                exact_mod_cast (hP p (hS.1 hp)).ne_zero)
            rw [Nat.cast_prod, hlogp] at h1
            exact h1
          have hsq : (Real.log (R : ℝ)) ^ 2 ≤ (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 := by
            nlinarith [hlogR_pos]
          exact mul_le_mul_of_nonneg_right hsq (hpw_nn S (Finset.mem_powerset.mpr hS.1))
      _ ≤ ∑ S ∈ P.powerset, (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 * prodWeight P g S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ =>
            mul_nonneg (sq_nonneg _) (hpw_nn S hS)
  have hexpand : ∑ S ∈ P.powerset, (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 * prodWeight P g S ≤
      ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * g p + (∑ p ∈ P, Real.log (p : ℝ) * g p) ^ 2 := by
    have hsq_split : ∀ S : Finset ℕ, (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 =
        ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 +
          ∑ p ∈ S, ∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) := by
      intro S
      rw [sq, Finset.sum_mul_sum]
      have h1 : ∀ p ∈ S, ∑ q ∈ S, Real.log (p : ℝ) * Real.log (q : ℝ) =
          (Real.log (p : ℝ)) ^ 2 + ∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) := by
        intro p hp
        rw [← Finset.add_sum_erase S (fun q => Real.log (p : ℝ) * Real.log (q : ℝ)) hp, sq]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hdiag_sum : ∑ S ∈ P.powerset, (∑ p ∈ S, (Real.log (p : ℝ)) ^ 2) * prodWeight P g S =
        ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * g p := by
      calc ∑ S ∈ P.powerset, (∑ p ∈ S, (Real.log (p : ℝ)) ^ 2) * prodWeight P g S
          = ∑ S ∈ P.powerset, ∑ p ∈ P,
              if p ∈ S then (Real.log (p : ℝ)) ^ 2 * prodWeight P g S else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext p; simp only [Finset.mem_filter]
            exact ⟨fun hp => ⟨Finset.mem_powerset.mp hS hp, hp⟩, fun h => h.2⟩
        _ = ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 *
              ∑ S ∈ P.powerset.filter (fun S => {p} ⊆ S), prodWeight P g S := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext S; simp
        _ = ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * g p := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [sum_prodWeight_subset g (Finset.singleton_subset_iff.mpr hp), Finset.prod_singleton]
    have hoff_sum : ∑ S ∈ P.powerset,
          (∑ p ∈ S, ∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ)) * prodWeight P g S =
        ∑ p ∈ P, ∑ q ∈ P.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) * (g p * g q) := by
      calc ∑ S ∈ P.powerset,
            (∑ p ∈ S, ∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ)) * prodWeight P g S
          = ∑ S ∈ P.powerset, ∑ p ∈ P, ∑ q ∈ P.erase p,
              if p ∈ S ∧ q ∈ S then Real.log (p : ℝ) * Real.log (q : ℝ) * prodWeight P g S
                else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hSP : S ⊆ P := Finset.mem_powerset.mp hS
            rw [Finset.sum_mul]
            have h1 : ∀ p ∈ P,
                (∑ q ∈ P.erase p, if p ∈ S ∧ q ∈ S then
                  Real.log (p : ℝ) * Real.log (q : ℝ) * prodWeight P g S else 0) =
                if p ∈ S then (∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ)) *
                  prodWeight P g S else 0 := by
              intro p _
              by_cases hpS : p ∈ S
              · rw [if_pos hpS, Finset.sum_mul, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext q; simp only [Finset.mem_filter, Finset.mem_erase, hpS, true_and]
                exact ⟨fun ⟨⟨hne, _⟩, hqS⟩ => ⟨hne, hqS⟩, fun ⟨hne, hqS⟩ => ⟨⟨hne, hSP hqS⟩, hqS⟩⟩
              · rw [if_neg hpS]
                exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hpS h.1)
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext p; simp only [Finset.mem_filter]
            exact ⟨fun hp => ⟨hSP hp, hp⟩, fun h => h.2⟩
        _ = ∑ p ∈ P, ∑ q ∈ P.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
              ∑ S ∈ P.powerset.filter (fun S => ({p, q} : Finset ℕ) ⊆ S), prodWeight P g S := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext S; simp [Finset.insert_subset_iff]
        _ = ∑ p ∈ P, ∑ q ∈ P.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) * (g p * g q) := by
            refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
            have hne : q ≠ p := (Finset.mem_erase.mp hq).1
            have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
            have hsub : ({p, q} : Finset ℕ) ⊆ P :=
              Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hqP)
            rw [sum_prodWeight_subset g hsub, Finset.prod_pair hne.symm]
    have hoff_le : ∑ p ∈ P, ∑ q ∈ P.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) * (g p * g q) ≤
        (∑ p ∈ P, Real.log (p : ℝ) * g p) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_le_sum; intro p hp
      calc ∑ q ∈ P.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) * (g p * g q)
          = ∑ q ∈ P.erase p, (Real.log (p : ℝ) * g p) * (Real.log (q : ℝ) * g q) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ q ∈ P, (Real.log (p : ℝ) * g p) * (Real.log (q : ℝ) * g q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) fun q hq _ =>
              mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
                (hg p hp).1.le)
                (mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP q hq).one_le)) (hg q hq).1.le)
    have hsplit_all : ∑ S ∈ P.powerset, (∑ p ∈ S, Real.log (p : ℝ)) ^ 2 * prodWeight P g S =
        (∑ S ∈ P.powerset, (∑ p ∈ S, (Real.log (p : ℝ)) ^ 2) * prodWeight P g S) +
          (∑ S ∈ P.powerset, (∑ p ∈ S, ∑ q ∈ S.erase p, Real.log (p : ℝ) * Real.log (q : ℝ)) *
            prodWeight P g S) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by rw [hsq_split S, add_mul]
    rw [hsplit_all, hdiag_sum, hoff_sum]
    linarith
  have hg_ub1 : ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * g p ≤
      2 * ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    have h := (hg p hp).2.2
    have hnn : 0 ≤ (Real.log (p : ℝ)) ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left h hnn
    linarith [show (Real.log (p : ℝ)) ^ 2 * (2 / (p : ℝ)) =
      2 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) by ring]
  have hg_ub2 : (∑ p ∈ P, Real.log (p : ℝ) * g p) ^ 2 ≤
      4 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ^ 2 := by
    have h1 : ∑ p ∈ P, Real.log (p : ℝ) * g p ≤ 2 * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      have hnn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
      have hm := mul_le_mul_of_nonneg_left (hg p hp).2.2 hnn
      linarith [show Real.log (p : ℝ) * (2 / (p : ℝ)) = 2 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
    have hnn1 : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) * g p :=
      Finset.sum_nonneg fun p hp =>
        mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (hg p hp).1.le
    nlinarith
  rw [hGV_eq, hcomp, le_div_iff₀ (pow_pos hlogR_pos 2)]
  nlinarith

/-- Raw Selberg sieve upper bound for two positions with sieve level `R`. -/
lemma selberg_two_pos_raw (z : ℝ) (a k : ℤ) (X R : ℕ) (hR : 1 ≤ R)
    (hgk : ∀ p ∈ Nat.primesLE ⌊z⌋₊, 0 < gk p k ∧ gk p k < 1) :
    let P := Nat.primesLE ⌊z⌋₊
    let D := P.powerset.filter fun S => ∏ p ∈ S, p ≤ R
    let G := ∑ S ∈ D, ∏ p ∈ S, (gk p k / (1 - gk p k))
    0 < G ∧
      ∑ n ∈ Finset.Ico a (a + (X : ℤ)), Sz z n * Sz z (n + k) ≤ (X : ℝ) / G + (R : ℝ) ^ 6 := by
  classical
  intro P D G
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
  obtain ⟨hG_pos, lam, hlam0, hlam_abs, hquad⟩ :=
    selberg_weights_bound P (fun p hp => (hP_prime p hp).one_le) (fun p => gk p k) hgk R hR
  refine ⟨hG_pos, ?_⟩
  let F : Finset ℕ → ℤ → ℝ := fun S n =>
    if ∀ p ∈ S, (n % ((p : ℤ) ^ 2)).toNat ∈ apUnion p k then 1 else 0
  have hpt : ∀ n : ℤ, Sz z n * Sz z (n + k) ≤ (∑ S ∈ D, lam S * F S n) ^ 2 := by
    intro n
    rw [Sz_mul_Sz_eq_ite]
    split_ifs with hall
    · have hsum1 : ∑ S ∈ D, lam S * F S n = 1 := by
        have hempty_D : ∅ ∈ D := Finset.mem_filter.mpr
          ⟨Finset.empty_mem_powerset P, by simpa using hR⟩
        rw [Finset.sum_eq_single ∅]
        · simp [F, hlam0]
        · intro S hS hSne
          rcases Finset.nonempty_iff_ne_empty.mpr hSne with ⟨p, hpS⟩
          have hpP : p ∈ P := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hpS
          have hF0 : F S n = 0 := if_neg (fun h => hall p hpP (h p hpS))
          rw [hF0, mul_zero]
        · intro h; exact absurd hempty_D h
      rw [hsum1]; norm_num
    · exact sq_nonneg _
  have hF_mul : ∀ S1 S2 : Finset ℕ, ∀ n : ℤ, F S1 n * F S2 n = F (S1 ∪ S2) n := by
    intro S1 S2 n
    simp only [F, Finset.mem_union]
    by_cases h1 : ∀ p ∈ S1, (n % ((p : ℤ) ^ 2)).toNat ∈ apUnion p k <;>
      by_cases h2 : ∀ p ∈ S2, (n % ((p : ℤ) ^ 2)).toNat ∈ apUnion p k
    · rw [if_pos h1, if_pos h2, mul_one, if_pos]
      rintro p (hp | hp); exact h1 p hp; exact h2 p hp
    · rw [if_pos h1, if_neg h2, mul_zero, if_neg]
      intro h; exact h2 fun p hp => h p (Or.inr hp)
    · rw [if_neg h1, if_pos h2, zero_mul, if_neg]
      intro h; exact h1 fun p hp => h p (Or.inl hp)
    · rw [if_neg h1, if_neg h2, mul_zero, if_neg]
      intro h; exact h1 fun p hp => h p (Or.inl hp)
  have hsum_sq : ∑ n ∈ Finset.Ico a (a + (X : ℤ)), (∑ S ∈ D, lam S * F S n) ^ 2 =
      ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 *
        ∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n := by
    have hexp : ∀ n : ℤ, (∑ S ∈ D, lam S * F S n) ^ 2 =
        ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 * F (S1 ∪ S2) n := by
      intro n
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
      rw [← hF_mul S1 S2 n]; ring
    rw [Finset.sum_congr rfl fun n _ => hexp n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S2 _ => by rw [← Finset.mul_sum]
  have hcrt_err : ∀ S1 ∈ D, ∀ S2 ∈ D,
      |∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n -
        (X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k| ≤ (R : ℝ) ^ 4 := by
    intro S1 hS1 S2 hS2
    have hS1P : S1 ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
    have hS2P : S2 ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1
    have hUP : S1 ∪ S2 ⊆ P := Finset.union_subset hS1P hS2P
    have hsum_F : ∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n =
        (((Finset.Ico a (a + (X : ℤ))).filter
          fun n => ∀ p ∈ S1 ∪ S2, (n % ((p : ℤ) ^ 2)).toNat ∈ apUnion p k).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => by simp only [F]; split_ifs <;> norm_num
    rw [hsum_F]
    have hcrt := crt_residue_sets_count a X (S1 ∪ S2) (fun p hp => hP_prime p (hUP hp))
      (fun p => apUnion p k) (fun p _ r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    have herr_le : ∏ p ∈ S1 ∪ S2, ((apUnion p k).card : ℝ) ≤ (R : ℝ) ^ 4 := by
      have h1 : ∏ p ∈ S1 ∪ S2, ((apUnion p k).card : ℝ) ≤ ∏ p ∈ S1 ∪ S2, ((p : ℝ) ^ 2) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro p _
        have hc : (apUnion p k).card ≤ p ^ 2 := (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast hc
      have h2 : ∏ p ∈ S1 ∪ S2, ((p : ℝ) ^ 2) ≤
          (∏ p ∈ S1, (p : ℝ) ^ 2) * (∏ p ∈ S2, (p : ℝ) ^ 2) := by
        rw [← Finset.prod_union_inter]
        have hge1 : 1 ≤ ∏ p ∈ S1 ∩ S2, ((p : ℝ) ^ 2) :=
          Finset.one_le_prod₀ fun p hp => by
            have h1p : (1 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (hP_prime p (hS1P (Finset.mem_inter.mp hp).1)).one_le
            nlinarith
        have hnn : 0 ≤ ∏ p ∈ S1 ∪ S2, ((p : ℝ) ^ 2) := Finset.prod_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have h3 : ∏ p ∈ S1, ((p : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := by
        rw [Finset.prod_pow, ← Nat.cast_prod]
        have hle : ((∏ p ∈ S1, p : ℕ) : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hS1).2
        nlinarith [show (0 : ℝ) ≤ ((∏ p ∈ S1, p : ℕ) : ℝ) by positivity]
      have h4 : ∏ p ∈ S2, ((p : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := by
        rw [Finset.prod_pow, ← Nat.cast_prod]
        have hle : ((∏ p ∈ S2, p : ℕ) : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hS2).2
        nlinarith [show (0 : ℝ) ≤ ((∏ p ∈ S2, p : ℕ) : ℝ) by positivity]
      have hnn2 : 0 ≤ ∏ p ∈ S2, ((p : ℝ) ^ 2) := Finset.prod_nonneg fun _ _ => sq_nonneg _
      calc ∏ p ∈ S1 ∪ S2, ((apUnion p k).card : ℝ)
          ≤ (∏ p ∈ S1, (p : ℝ) ^ 2) * (∏ p ∈ S2, (p : ℝ) ^ 2) := h1.trans h2
        _ ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 2 := mul_le_mul h3 h4 hnn2 (sq_nonneg _)
        _ = (R : ℝ) ^ 4 := by ring
    exact hcrt.trans herr_le
  have h1 : ∑ n ∈ Finset.Ico a (a + (X : ℤ)), Sz z n * Sz z (n + k) ≤
      ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 *
        ∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n :=
    (Finset.sum_le_sum fun n _ => hpt n).trans hsum_sq.le
  have hdiff : |∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 *
        (∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n) -
        (X : ℝ) / G| ≤ (R : ℝ) ^ 6 := by
    have hXquad : (X : ℝ) / G =
        ∑ S1 ∈ D, ∑ S2 ∈ D, lam S1 * lam S2 * ((X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k) := by
      rw [div_eq_mul_one_div, ← hquad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S2 _ => by ring
    rw [hXquad, ← Finset.sum_sub_distrib]
    calc |∑ S1 ∈ D, (∑ S2 ∈ D, lam S1 * lam S2 *
            (∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n) -
            ∑ S2 ∈ D, lam S1 * lam S2 * ((X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k))|
        ≤ ∑ S1 ∈ D, |∑ S2 ∈ D, lam S1 * lam S2 *
            (∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n -
              (X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S1 _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact le_of_eq (congrArg abs (Finset.sum_congr rfl fun S2 _ => by ring))
      _ ≤ ∑ S1 ∈ D, ∑ S2 ∈ D, |lam S1 * lam S2 *
            (∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n -
              (X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k)| :=
          Finset.sum_le_sum fun S1 _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S1 ∈ D, ∑ _S2 ∈ D, (R : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun S1 hS1 => Finset.sum_le_sum fun S2 hS2 => ?_
          rw [abs_mul, abs_mul]
          have hll : |lam S1| * |lam S2| ≤ 1 := by
            have := mul_le_mul (hlam_abs S1 hS1) (hlam_abs S2 hS2) (abs_nonneg _) zero_le_one
            simpa using this
          calc |lam S1| * |lam S2| * |∑ n ∈ Finset.Ico a (a + (X : ℤ)), F (S1 ∪ S2) n -
                  (X : ℝ) * ∏ p ∈ S1 ∪ S2, gk p k|
              ≤ 1 * (R : ℝ) ^ 4 := mul_le_mul hll (hcrt_err S1 hS1 S2 hS2) (abs_nonneg _)
                zero_le_one
            _ = (R : ℝ) ^ 4 := one_mul _
      _ = (D.card : ℝ) ^ 2 * (R : ℝ) ^ 4 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (R : ℝ) ^ 6 := by
          have hDc : (D.card : ℝ) ≤ (R : ℝ) := by
            exact_mod_cast card_powerset_prod_le hP_prime R
          have hsq : (D.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ (D.card : ℝ) by positivity]
          calc (D.card : ℝ) ^ 2 * (R : ℝ) ^ 4
              ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hsq (by positivity)
            _ = (R : ℝ) ^ 6 := by ring
  linarith [(abs_le.mp hdiff).2]

/-- Uniform two-position Selberg sieve upper bound (Lemma 3.2). -/
lemma two_position_selberg (L : ℕ) (hL : 20 ≤ L) :
    ∀ᶠ X : ℕ in atTop,
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let z : ℝ := (X : ℝ) ^ α
      ∀ (a k : ℤ),
        ∑ n ∈ Finset.Ico a (a + (X : ℤ)), Sz z n * Sz z (n + k) ≤
          (1 + 20000 * α ^ 2) * (X : ℝ) * Vk z k + (X : ℝ) ^ (3 / 5 : ℝ) := by
  classical
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  have hα_small : 8000 * α ^ 2 ≤ 1 / 2 := by
    have h2 : α ≤ ((2 : ℝ)⁻¹) ^ 20 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have h20 : ((2 : ℝ)⁻¹) ^ 20 ≤ (1 / 1000 : ℝ) := by norm_num
    nlinarith [hα_pos]
  have ht_z : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have ht_R : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht_z) (Real.exp 11),
    (tendsto_atTop.mp ht_R) 16, eventually_ge_atTop (2 ^ 20)] with X hz_big hR_big hX_big
  intro α' z a k
  change ∑ n ∈ Finset.Ico a (a + (X : ℤ)), Sz z n * Sz z (n + k) ≤
    (1 + 20000 * α ^ 2) * (X : ℝ) * Vk z k + (X : ℝ) ^ (3 / 5 : ℝ)
  set P := Nat.primesLE ⌊z⌋₊
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  by_cases hdeg : ∃ p ∈ P, gk p k = 1
  · rcases hdeg with ⟨p0, hp0P, hgk1⟩
    have hp0_prime := hP_prime p0 hp0P
    have hcard_eq : (apUnion p0 k).card = p0 ^ 2 := by
      unfold gk at hgk1
      have hp02 : ((p0 : ℝ) ^ 2) ≠ 0 := by exact_mod_cast (pow_pos hp0_prime.pos 2).ne'
      have h1 : ((apUnion p0 k).card : ℝ) = (p0 : ℝ) ^ 2 := (div_eq_one_iff_eq hp02).mp hgk1
      exact_mod_cast h1
    have hfull : apUnion p0 k = Finset.range (p0 ^ 2) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hcard_eq, Finset.card_range])
    have hzero : ∀ n : ℤ, Sz z n * Sz z (n + k) = 0 := by
      intro n
      rw [Sz_mul_Sz_eq_ite, if_neg]
      push Not
      refine ⟨p0, hp0P, ?_⟩
      rw [hfull, Finset.mem_range]
      have hp02 : (0 : ℤ) < (p0 : ℤ) ^ 2 := by exact_mod_cast pow_pos hp0_prime.pos 2
      have hnn := Int.emod_nonneg n hp02.ne'
      have hlt := Int.emod_lt_of_pos n hp02
      have : ((n % ((p0 : ℤ) ^ 2)).toNat : ℤ) < (p0 : ℤ) ^ 2 := by rwa [Int.toNat_of_nonneg hnn]
      exact_mod_cast this
    rw [Finset.sum_eq_zero fun n _ => hzero n]
    have hVk_nn : 0 ≤ Vk z k := Vk_nonneg z k
    positivity
  · push Not at hdeg
    have hgk : ∀ p ∈ P, 0 < gk p k ∧ gk p k < 1 ∧ gk p k ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp_prime := hP_prime p hp
      obtain ⟨hlo, hhi, hle1⟩ := gk_bounds hp_prime k
      have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) :=
        div_pos zero_lt_one (by exact_mod_cast hp_prime.pos)
      exact ⟨lt_of_lt_of_le hinv_pos hlo, lt_of_le_of_ne hle1 (hdeg p hp), hhi⟩
    set R : ℕ := ⌊(X : ℝ) ^ (1 / 10 : ℝ)⌋₊
    have hR2 : 2 ≤ R := Nat.le_floor (by norm_num; linarith)
    have hR1 : 1 ≤ R := by omega
    obtain ⟨hG_pos, hraw⟩ := selberg_two_pos_raw z a k X R hR1
      (fun p hp => ⟨(hgk p hp).1, (hgk p hp).2.1⟩)
    set D := P.powerset.filter fun S => ∏ p ∈ S, p ≤ R
    set G := ∑ S ∈ D, ∏ p ∈ S, (gk p k / (1 - gk p k))
    have hR6_le : (R : ℝ) ^ 6 ≤ (X : ℝ) ^ (3 / 5 : ℝ) := by
      have hRle : (R : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
      calc (R : ℝ) ^ 6 ≤ ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 6
        _ = (X : ℝ) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 10 : ℝ)) 6,
              ← Real.rpow_mul hXpos.le]
            norm_num
    have hGV_lb : 1 - 8000 * α ^ 2 ≤ G * Vk z k := by
      have hGR := selberg_GR_lower_bound P hP_prime (fun p => gk p k) hgk R hR2
      have hz1 : 1 ≤ z := by
        have : (1 : ℝ) ≤ Real.exp 11 := Real.one_le_exp (by norm_num)
        linarith
      have hlogz_ge : 11 ≤ Real.log z := by
        have := Real.log_le_log (Real.exp_pos 11) hz_big
        rwa [Real.log_exp] at this
      have hlogz_eq : Real.log z = α * Real.log (X : ℝ) := by
        dsimp only [z]; exact Real.log_rpow hXpos α
      have hlogX_pos : 0 < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hm1 : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log z := by
        have h := (abs_le.mp (mertens_first hz1)).2
        linarith
      have hm2 : ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 2 * (Real.log z) ^ 2 := by
        have h := sum_primesLE_log_sq_div_le hz1
        nlinarith [show 0 ≤ Real.log z by linarith]
      have hlogR_ge : (1 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (R : ℝ) := by
        have hR_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) ≤ (R : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 10 : ℝ))
          linarith
        have hlog20 : Real.log 2 ≤ (1 / 20 : ℝ) * Real.log (X : ℝ) := by
          have h2X : (2 : ℝ) ^ 20 ≤ (X : ℝ) := by exact_mod_cast hX_big
          have h := Real.log_le_log (by positivity) h2X
          rw [Real.log_pow] at h; push_cast at h; linarith
        have h1 := Real.log_le_log (by positivity) hR_half
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hXpos _).ne',
          Real.log_rpow hXpos, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
        linarith
      have hnum : 2 * ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
          4 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤ 20 * (Real.log z) ^ 2 := by
        have hnn : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun p hp => div_nonneg
            (Real.log_nonneg (by exact_mod_cast (hP_prime p hp).one_le))
            (by exact_mod_cast (hP_prime p hp).pos.le)
        nlinarith
      have hden : ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ 2 ≤ (Real.log (R : ℝ)) ^ 2 := by
        have hpos1 : 0 ≤ (1 / 20 : ℝ) * Real.log (X : ℝ) := by linarith
        exact pow_le_pow_left₀ hpos1 hlogR_ge 2
      have hdiv_le : (2 * ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
            4 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ^ 2) / (Real.log (R : ℝ)) ^ 2 ≤
          8000 * α ^ 2 := by
        have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
        rw [div_le_iff₀ (pow_pos hlogR_pos 2)]
        have h1 : 20 * (Real.log z) ^ 2 = 8000 * α ^ 2 * ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          rw [hlogz_eq]; ring
        have h2 := mul_le_mul_of_nonneg_left hden (show 0 ≤ 8000 * α ^ 2 by positivity)
        linarith
      have : 1 - G * Vk z k ≤ 8000 * α ^ 2 := hGR.trans hdiv_le
      linarith
    have hinvG : 1 / G ≤ (1 + 20000 * α ^ 2) * Vk z k := by
      rw [div_le_iff₀ hG_pos]
      have hprod1 : 1 ≤ (1 + 20000 * α ^ 2) * (1 - 8000 * α ^ 2) := by
        nlinarith [show 0 ≤ α ^ 2 by positivity]
      have hmul := mul_le_mul_of_nonneg_left hGV_lb (show 0 ≤ 1 + 20000 * α ^ 2 by positivity)
      linarith [show (1 + 20000 * α ^ 2) * (G * Vk z k) = (1 + 20000 * α ^ 2) * Vk z k * G by ring]
    have hXG : (X : ℝ) / G ≤ (1 + 20000 * α ^ 2) * (X : ℝ) * Vk z k := by
      have hm := mul_le_mul_of_nonneg_left hinvG hXpos.le
      linarith [show (X : ℝ) * (1 / G) = (X : ℝ) / G by ring,
        show (X : ℝ) * ((1 + 20000 * α ^ 2) * Vk z k) =
          (1 + 20000 * α ^ 2) * (X : ℝ) * Vk z k by ring]
    linarith


end

end Erdos676.Helpers
