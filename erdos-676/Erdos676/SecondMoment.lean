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

public import Erdos676.SieveFirstMoment

/-!
# Local Mean Averaging, Second Moment, and Infinitely Many Exceptions for Erdős Problem 676

Parts 4 and 5 of the disproof of Erdős Problem 676 (Section 3.3 and Section 4 of
Howe–Huffman–Kohlmeyer–Kruer), yielding `Erdos676.erdos_676_proof`.
-/

@[expose] public section

namespace Erdos676.Helpers

open Finset Filter Real

noncomputable section

/- ### Part 4: Local mean averaging and second moment of `B(n)` (Section 3.3) -/

/-- Local ratio `R_p(k) = (1 - g_k(p)) / (1 - 1/p)^2`. -/
def Rp (p : ℕ) (k : ℤ) : ℝ :=
  (1 - gk p k) / (1 - 1 / (p : ℝ)) ^ 2

/-- Positive excess `v_p(k) = max (R_p(k) - 1) 0`. -/
def vp (p : ℕ) (k : ℤ) : ℝ :=
  max (Rp p k - 1) 0

lemma Rp_eq {p : ℕ} (hp : p.Prime) (k : ℤ) :
    Rp p k = 1 + ((apInter p k : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ((apUnion p k).card : ℝ) + (apInter p k : ℝ) = 2 * (p : ℝ) := by
    exact_mod_cast apUnion_card_add_inter hp k
  unfold Rp gk
  have hcard : ((apUnion p k).card : ℝ) = 2 * (p : ℝ) - (apInter p k : ℝ) := by linarith
  rw [hcard]
  field_simp [hp_ne, hp1_ne]
  ring

lemma Rp_bounds {p : ℕ} (hp : p.Prime) (k : ℤ) :
    0 ≤ Rp p k ∧ Rp p k ≤ (p : ℝ) / ((p : ℝ) - 1) ∧ Rp p k ≤ 1 + vp p k ∧
    0 ≤ vp p k ∧ vp p k ≤ (apInter p k : ℝ) / ((p : ℝ) - 1) ^ 2 ∧
    1 + vp p k ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hRp := Rp_eq hp k
  have hle_p : (apInter p k : ℝ) ≤ (p : ℝ) := by exact_mod_cast apInter_le p k
  have hRp_nn : 0 ≤ Rp p k :=
    div_nonneg (by linarith [(gk_bounds hp k).2.2]) (sq_nonneg _)
  have hRp_ub : Rp p k ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hRp]
    have h1 : ((apInter p k : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 + ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']; ring
    linarith
  have hvp_nn : 0 ≤ vp p k := le_max_right _ _
  have hRp_le_vp : Rp p k ≤ 1 + vp p k := by
    unfold vp; linarith [le_max_left (Rp p k - 1) 0]
  have hvp_ub : vp p k ≤ (apInter p k : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    unfold vp
    apply max_le
    · rw [hRp]
      have h1 : 1 + ((apInter p k : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 - 1 =
          ((apInter p k : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1vp_ub : 1 + vp p k ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    unfold vp
    rcases le_total (Rp p k - 1) 0 with h | h
    · rw [max_eq_right h, add_zero]
      rw [le_div_iff₀ hp1_pos]; linarith
    · rw [max_eq_left h]; linarith
  exact ⟨hRp_nn, hRp_ub, hRp_le_vp, hvp_nn, hvp_ub, h1vp_ub⟩

lemma apInter_periodic (p : ℕ) (k : ℤ) : apInter p (k + (p : ℤ) ^ 2) = apInter p k := by
  unfold apInter
  congr 1
  ext r
  simp only [Finset.mem_filter]
  have hmod : ((r : ℤ) + (k + (p : ℤ) ^ 2)) % ((p : ℤ) ^ 2) = ((r : ℤ) + k) % ((p : ℤ) ^ 2) := by
    rw [← add_assoc, Int.add_emod_right]
  rw [hmod]

lemma Rp_periodic {p : ℕ} (hp : p.Prime) (k : ℤ) :
    Rp p (k + (p : ℤ) ^ 2) = Rp p k := by
  rw [Rp_eq hp, Rp_eq hp, apInter_periodic]

lemma vp_periodic {p : ℕ} (hp : p.Prime) (k : ℤ) :
    vp p (k + (p : ℤ) ^ 2) = vp p k := by
  unfold vp; rw [Rp_periodic hp]

lemma sum_range_apInter {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.range (p ^ 2), (apInter p (k : ℤ) : ℝ) = (p : ℝ) ^ 2 := by
  classical
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast pow_pos hp.pos 2
  have hp_lt_sq : p < p ^ 2 := by have := hp.two_le; nlinarith
  have hnat : ∑ k ∈ Finset.range (p ^ 2), apInter p (k : ℤ) = p ^ 2 := by
    calc ∑ k ∈ Finset.range (p ^ 2), apInter p (k : ℤ)
        = ∑ k ∈ Finset.range (p ^ 2), ∑ r ∈ Finset.range p,
            if ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold apInter; rw [Finset.card_filter]
      _ = ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range (p ^ 2),
            if ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) then 1 else 0 := Finset.sum_comm
      _ = ∑ _r ∈ Finset.range p, p := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hbij : ∑ k ∈ Finset.range (p ^ 2),
                (if ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) then 1 else 0) =
              ∑ s ∈ Finset.range (p ^ 2), (if s < p then 1 else 0) := by
            refine Finset.sum_bij (fun k _ => (r + k) % (p ^ 2)) ?_ ?_ ?_ ?_
            · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos 2))
            · intro k1 hk1 k2 hk2 heq
              rw [Finset.mem_range] at hk1 hk2
              have hmod : ((r : ℤ) + (k1 : ℤ)) % ((p : ℤ) ^ 2) =
                  ((r : ℤ) + (k2 : ℤ)) % ((p : ℤ) ^ 2) := by exact_mod_cast heq
              have hdvd : ((p : ℤ) ^ 2) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
                have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
                simpa using h
              rcases hdvd with ⟨q, hq⟩
              have hlt1 : (k1 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hk1
              have hlt2 : (k2 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hk2
              have hq0 : q = 0 := by nlinarith
              exact_mod_cast (show (k1 : ℤ) = (k2 : ℤ) by nlinarith)
            · intro s hs
              rw [Finset.mem_range] at hs
              set k := (((s : ℤ) - (r : ℤ)) % ((p : ℤ) ^ 2)).toNat
              have hnn : 0 ≤ ((s : ℤ) - (r : ℤ)) % ((p : ℤ) ^ 2) := Int.emod_nonneg _ hp2_pos.ne'
              have hk_cast : (k : ℤ) = ((s : ℤ) - (r : ℤ)) % ((p : ℤ) ^ 2) :=
                Int.toNat_of_nonneg hnn
              have hk_lt : k < p ^ 2 := by
                have : (k : ℤ) < (p : ℤ) ^ 2 := by rw [hk_cast]; exact Int.emod_lt_of_pos _ hp2_pos
                exact_mod_cast this
              refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
              have hmod : ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) = (s : ℤ) := by
                rw [hk_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
                have : (r : ℤ) + ((s : ℤ) - (r : ℤ)) = (s : ℤ) := by ring
                rw [this]; exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)
              exact_mod_cast hmod
            · intro k _
              have hcast : (((r + k) % (p ^ 2) : ℕ) : ℤ) =
                  ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) := by push_cast; rfl
              by_cases h : (r + k) % (p ^ 2) < p
              · have hz : ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) := by
                  rw [← hcast]; exact_mod_cast h
                rw [if_pos hz, if_pos h]
              · have hz : ¬ ((r : ℤ) + (k : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) := by
                  rw [← hcast]; exact_mod_cast h
                rw [if_neg hz, if_neg h]
          rw [hbij, ← Finset.card_filter]
          have hfilt : (Finset.range (p ^ 2)).filter (fun s => s < p) = Finset.range p := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h => h.2, fun h => ⟨lt_trans h hp_lt_sq, h⟩⟩
          rw [hfilt, Finset.card_range]
      _ = p ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
  exact_mod_cast hnat

lemma sum_range_Rp {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.range (p ^ 2), Rp p (k : ℤ) = (p : ℝ) ^ 2 := by
  have h1 : ∀ k ∈ Finset.range (p ^ 2),
      Rp p (k : ℤ) = 1 + ((apInter p (k : ℤ) : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := fun k _ =>
    Rp_eq hp (k : ℤ)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_range_apInter hp]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]
  ring

lemma sum_range_vp_le {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.range (p ^ 2), vp p (k : ℤ) ≤ (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
  calc ∑ k ∈ Finset.range (p ^ 2), vp p (k : ℤ)
      ≤ ∑ k ∈ Finset.range (p ^ 2), (apInter p (k : ℤ) : ℝ) / ((p : ℝ) - 1) ^ 2 :=
        Finset.sum_le_sum fun k _ => (Rp_bounds hp (k : ℤ)).2.2.2.2.1
    _ = (∑ k ∈ Finset.range (p ^ 2), (apInter p (k : ℤ) : ℝ)) / ((p : ℝ) - 1) ^ 2 := by
        rw [Finset.sum_div]
    _ = (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by rw [sum_range_apInter hp]

lemma periodic_int_add_mul {M : ℕ} {f : ℤ → ℝ}
    (hper : ∀ x, f (x + (M : ℤ)) = f x) (x : ℤ) (q : ℤ) :
    f (x + q * (M : ℤ)) = f x := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have : x + ((k : ℤ) + 1) * (M : ℤ) = (x + (k : ℤ) * (M : ℤ)) + (M : ℤ) := by ring
    rw [this, hper, ih]
  | pred k ih =>
    have h1 : (x + (-(k : ℤ) - 1) * (M : ℤ)) + (M : ℤ) = x + (-(k : ℤ)) * (M : ℤ) := by ring
    rw [← hper (x + (-(k : ℤ) - 1) * (M : ℤ)), h1, ih]

lemma periodic_eq_mod {M : ℕ} (hM : 1 ≤ M) {f : ℤ → ℝ}
    (hper : ∀ x, f (x + (M : ℤ)) = f x) (x : ℤ) :
    f x = f ((x % (M : ℤ)).toNat : ℤ) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hnn : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x hMpos.ne'
  have hcast : ((x % (M : ℤ)).toNat : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg hnn
  rw [hcast]
  have hdiv : x = x % (M : ℤ) + (x / (M : ℤ)) * (M : ℤ) := by
    have := Int.emod_add_mul_ediv x (M : ℤ)
    linarith
  conv_lhs => rw [hdiv]
  exact periodic_int_add_mul hper _ _

/-- Periodic averaging bound on the triangular weight `w_H(j - i)`:
for any nonnegative `M`-periodic `f`, the double average over `0 ≤ i, j < H` is at most
`(1 + M / H)` times the exact period mean. -/
lemma periodic_avg_le {M H : ℕ} (hM : 1 ≤ M) (hH : 1 ≤ H) {f : ℤ → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hper : ∀ x, f (x + (M : ℤ)) = f x) :
    (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, f ((j : ℤ) - (i : ℤ)) ≤
      (1 + (M : ℝ) / (H : ℝ)) * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, f (r : ℤ)) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hshift_period : ∀ a : ℤ,
      ∑ r ∈ Finset.range M, f (a + (r : ℤ)) = ∑ r ∈ Finset.range M, f (r : ℤ) := by
    intro a
    refine Finset.sum_bij (fun r _ => ((a + (r : ℤ)) % (M : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_range]
      have h1 : 0 ≤ (a + (r : ℤ)) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
      have h2 : (a + (r : ℤ)) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hMpos
      have : (((a + (r : ℤ)) % (M : ℤ)).toNat : ℤ) < (M : ℤ) := by rwa [Int.toNat_of_nonneg h1]
      exact_mod_cast this
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_range] at hr1 hr2
      have h1 : 0 ≤ (a + (r1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
      have h2 : 0 ≤ (a + (r2 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
      have hmod : (a + (r1 : ℤ)) % (M : ℤ) = (a + (r2 : ℤ)) % (M : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) heq
        rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
      have hdvd : (M : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
        have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
        simpa using h
      rcases hdvd with ⟨q, hq⟩
      have hlt1 : (r1 : ℤ) < (M : ℤ) := by exact_mod_cast hr1
      have hlt2 : (r2 : ℤ) < (M : ℤ) := by exact_mod_cast hr2
      have hq0 : q = 0 := by nlinarith
      exact_mod_cast (show (r1 : ℤ) = (r2 : ℤ) by nlinarith)
    · intro s hs
      rw [Finset.mem_range] at hs
      set r := (((s : ℤ) - a) % (M : ℤ)).toNat
      have h1 : 0 ≤ ((s : ℤ) - a) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
      have hr_cast : (r : ℤ) = ((s : ℤ) - a) % (M : ℤ) := Int.toNat_of_nonneg h1
      have hr_lt : r < M := by
        have : (r : ℤ) < (M : ℤ) := by rw [hr_cast]; exact Int.emod_lt_of_pos _ hMpos
        exact_mod_cast this
      refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      have hmod : (a + (r : ℤ)) % (M : ℤ) = (s : ℤ) := by
        rw [hr_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have : a + ((s : ℤ) - a) = (s : ℤ) := by ring
        rw [this]; exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)
      rw [hmod, Int.toNat_natCast]
    · intro r _; exact periodic_eq_mod hM hper (a + (r : ℤ))
  set Q : ℕ := H / M + 1
  have hHQM : H ≤ Q * M := by
    have hdm := Nat.div_add_mod H M
    have hlt := Nat.mod_lt H (show 0 < M by omega)
    dsimp only [Q]; nlinarith
  have hQ_le : (Q : ℝ) ≤ (H : ℝ) / (M : ℝ) + 1 := by
    dsimp only [Q]; push_cast
    have : ((H / M : ℕ) : ℝ) ≤ (H : ℝ) / (M : ℝ) := by
      exact_mod_cast Nat.cast_div_le (m := H) (n := M)
    linarith
  have hrow : ∀ i ∈ Finset.range H,
      ∑ j ∈ Finset.range H, f ((j : ℤ) - (i : ℤ)) ≤
        (Q : ℝ) * ∑ r ∈ Finset.range M, f (r : ℤ) := by
    intro i _
    have hsub : Finset.range H ⊆ Finset.range (Q * M) := Finset.range_mono hHQM
    calc ∑ j ∈ Finset.range H, f ((j : ℤ) - (i : ℤ))
        ≤ ∑ j ∈ Finset.range (Q * M), f ((j : ℤ) - (i : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
      _ = ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range M,
            f ((-(i : ℤ) + (q : ℤ) * (M : ℤ)) + (r : ℤ)) := by
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun qr _ => qr.1 * M + qr.2) ?_ ?_ ?_ ?_
          · rintro ⟨q, r⟩ hqr
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
            rw [Finset.mem_range]; nlinarith
          · rintro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 heq
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
            have hr : r1 = r2 := by
              have := congrArg (· % M) heq
              simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1.2,
                Nat.mod_eq_of_lt h2.2] using this
            have hq : q1 = q2 := by nlinarith
            exact Prod.ext hq hr
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨(j / M, j % M), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt j (by omega))⟩, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
            · rw [mul_comm]; exact Nat.div_add_mod j M
          · rintro ⟨q, r⟩ _
            congr 1; push_cast; ring
      _ = ∑ _q ∈ Finset.range Q, ∑ r ∈ Finset.range M, f (r : ℤ) :=
          Finset.sum_congr rfl fun q _ => hshift_period (-(i : ℤ) + (q : ℤ) * (M : ℤ))
      _ = (Q : ℝ) * ∑ r ∈ Finset.range M, f (r : ℤ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range M, f (r : ℤ) := Finset.sum_nonneg fun _ _ => hnn _
  calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, f ((j : ℤ) - (i : ℤ))
      ≤ (1 / (H : ℝ) ^ 2) * ∑ _i ∈ Finset.range H, ((Q : ℝ) * ∑ r ∈ Finset.range M, f (r : ℤ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by positivity)
    _ = ((Q : ℝ) / (H : ℝ)) * ∑ r ∈ Finset.range M, f (r : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hHR_pos.ne']
    _ ≤ (((H : ℝ) / (M : ℝ) + 1) / (H : ℝ)) * ∑ r ∈ Finset.range M, f (r : ℤ) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ_le hHR_pos.le) hsum_nn
    _ = (1 + (M : ℝ) / (H : ℝ)) * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, f (r : ℤ)) := by
        field_simp [hHR_pos.ne', hMR_pos.ne']

/-- CRT factorization of period sums for products of `p^2`-periodic functions
over distinct primes. -/
lemma crt_prod_period_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℤ → ℝ) (hper : ∀ p ∈ S, ∀ x, f p (x + (p : ℤ) ^ 2) = f p x) :
    ∑ r ∈ Finset.range (∏ p ∈ S, p ^ 2), ∏ p ∈ S, f p (r : ℤ) =
      ∏ p ∈ S, ∑ r ∈ Finset.range (p ^ 2), f p (r : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hper' : ∀ q ∈ S, ∀ x, f q (x + (q : ℤ) ^ 2) = f q x := fun q hq =>
      hper q (Finset.mem_insert_of_mem hq)
    set M := ∏ q ∈ S, q ^ 2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hS' q hq).pos 2
    have hcop : Nat.Coprime (p ^ 2) M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((Nat.coprime_primes hp_prime (hS' q hq)).mpr hne).pow 2 2
    let crtFn : ℕ × ℕ → ℕ := fun rs => (Nat.chineseRemainder hcop rs.1 rs.2).val % (p ^ 2 * M)
    have hcrt1 : ∀ r s, r < p ^ 2 → crtFn (r, s) % (p ^ 2) = r := by
      intro r s hr
      dsimp only [crtFn]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
      have h := (Nat.chineseRemainder hcop r s).2.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
      exact h
    have hcrt2 : ∀ r s, s < M → crtFn (r, s) % M = s := by
      intro r s hs
      dsimp only [crtFn]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
      have h := (Nat.chineseRemainder hcop r s).2.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at h
      exact h
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, ← ih hS' hper', Finset.sum_mul_sum,
      ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun rs _ => crtFn rs) ?_ ?_ ?_ ?_
    · intro rs _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp2_pos hM_pos))
    · rintro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
      have hr : r1 = r2 := by rw [← hcrt1 r1 s1 h1.1, ← hcrt1 r2 s2 h2.1, heq]
      have hs : s1 = s2 := by rw [← hcrt2 r1 s1 h1.2, ← hcrt2 r2 s2 h2.2, heq]
      exact Prod.ext hr hs
    · intro x hx
      rw [Finset.mem_range] at hx
      refine ⟨(x % (p ^ 2), x % M), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt x hp2_pos),
          Finset.mem_range.mpr (Nat.mod_lt x hM_pos)⟩, ?_⟩
      set y := crtFn (x % (p ^ 2), x % M)
      have hy_lt : y < p ^ 2 * M := Nat.mod_lt _ (Nat.mul_pos hp2_pos hM_pos)
      have h1 : y ≡ x [MOD p ^ 2] := hcrt1 _ _ (Nat.mod_lt x hp2_pos)
      have h2 : y ≡ x [MOD M] := hcrt2 _ _ (Nat.mod_lt x hM_pos)
      have h12 : y ≡ x [MOD p ^ 2 * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx] at h12
    · rintro ⟨r, s⟩ hrs
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs
      rw [Finset.prod_insert hpS]
      congr 1
      · have h1 := hcrt1 r s hrs.1
        have hp_per := hper p (Finset.mem_insert_self p S)
        have hmod : ((crtFn (r, s) : ℤ) % ((p ^ 2 : ℕ) : ℤ)).toNat = r := by
          have : (crtFn (r, s) : ℤ) % ((p ^ 2 : ℕ) : ℤ) = ((crtFn (r, s) % (p ^ 2) : ℕ) : ℤ) := by
            exact (Int.natCast_emod _ _).symm
          rw [this, Int.toNat_natCast, h1]
        have hpeq := periodic_eq_mod (M := p ^ 2) hp2_pos
          (by intro x; simpa using hp_per x) (crtFn (r, s) : ℤ)
        rw [hpeq, hmod]
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hq_pos : 0 < q ^ 2 := pow_pos (hS' q hq).pos 2
        have hdvd : q ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hq
        have hmod_q : crtFn (r, s) % (q ^ 2) = s % (q ^ 2) := by
          rw [← Nat.mod_mod_of_dvd (crtFn (r, s)) hdvd, hcrt2 r s hrs.2]
        have hq_per : ∀ x, f q (x + ((q ^ 2 : ℕ) : ℤ)) = f q x := by
          intro x; simpa using hper' q hq x
        have h1 := periodic_eq_mod (M := q ^ 2) hq_pos hq_per (crtFn (r, s) : ℤ)
        have h2 := periodic_eq_mod (M := q ^ 2) hq_pos hq_per (s : ℤ)
        rw [h1, h2]
        congr 2
        have hc1 : ((crtFn (r, s) : ℤ) % ((q ^ 2 : ℕ) : ℤ)).toNat = crtFn (r, s) % (q ^ 2) := by
          rw [← Int.natCast_emod, Int.toNat_natCast]
        have hc2 : ((s : ℤ) % ((q ^ 2 : ℕ) : ℤ)).toNat = s % (q ^ 2) := by
          rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [hc1, hc2, hmod_q]

/-- Telescoping bound: if `0 ≤ a p ≤ b p` on `S`, then
`∏ (1 + a p) - 1 ≤ (∏ (1 + b p)) * ∑ a p`. -/
lemma prod_one_add_sub_one_le {S : Finset ℕ} {a b : ℕ → ℝ}
    (hab : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ b p) :
    ∏ p ∈ S, (1 + a p) - 1 ≤ (∏ p ∈ S, (1 + b p)) * ∑ p ∈ S, a p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hS : ∀ q ∈ S, 0 ≤ a q ∧ a q ≤ b q := fun q hq => hab q (Finset.mem_insert_of_mem hq)
    have hp := hab p (Finset.mem_insert_self p S)
    have hih := ih hS
    have hprod_le : ∏ q ∈ S, (1 + a q) ≤ ∏ q ∈ S, (1 + b q) :=
      Finset.prod_le_prod₀ (fun q hq => by linarith [(hS q hq).1])
        (fun q hq => by linarith [(hS q hq).2])
    have hprod_nn : 0 ≤ ∏ q ∈ S, (1 + b q) :=
      Finset.prod_nonneg fun q hq => by linarith [(hS q hq).1, (hS q hq).2]
    have hsum_nn : 0 ≤ ∑ q ∈ S, a q := Finset.sum_nonneg fun q hq => (hS q hq).1
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Finset.sum_insert hpS]
    have h1 : (1 + a p) * ∏ q ∈ S, (1 + a q) - 1 =
        a p * ∏ q ∈ S, (1 + a q) + (∏ q ∈ S, (1 + a q) - 1) := by ring
    have h2 : a p * ∏ q ∈ S, (1 + a q) ≤ a p * ∏ q ∈ S, (1 + b q) :=
      mul_le_mul_of_nonneg_left hprod_le hp.1
    have h3 : (∏ q ∈ S, (1 + b q)) * (a p + ∑ q ∈ S, a q) ≤
        (1 + b p) * (∏ q ∈ S, (1 + b q)) * (a p + ∑ q ∈ S, a q) := by
      have hnn : 0 ≤ (∏ q ∈ S, (1 + b q)) * (a p + ∑ q ∈ S, a q) :=
        mul_nonneg hprod_nn (add_nonneg hp.1 hsum_nn)
      have hb : 0 ≤ b p := hp.1.trans hp.2
      nlinarith
    linarith

lemma sum_primes_inv_pred_sq_le {a b : ℝ} (ha : 4 ≤ a) (_hab : a ≤ b) :
    ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      8 / a := by
  have ha_fl : 4 ≤ ⌊a⌋₊ := Nat.le_floor (by norm_cast)
  have hsub : (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p) ⊆ Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp hmem.1⟩
  have hterm : ∀ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p),
      (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    intro p hp
    have hmem := Nat.mem_primesBelow.mp
      (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmem.2.two_le
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hp1_pos 2) (pow_pos hp_pos 2)]
    nlinarith
  have hsum := sum_Icc_inv_sq_le (M := ⌊a⌋₊ + 1) (N := ⌊b⌋₊) (by omega)
  have hfl_ge : a / 2 ≤ (⌊a⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one a
    linarith
  calc ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), (1 : ℝ) / ((p : ℝ) - 1) ^ 2
      ≤ ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), 4 * ((1 : ℝ) / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * ∑ k ∈ Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 4 * (1 / (((⌊a⌋₊ + 1 : ℕ) : ℝ) - 1)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 4 / (⌊a⌋₊ : ℝ) := by push_cast; ring
    _ ≤ 8 / a := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

/-- Deterministic 4-range decomposition for the local mean of `V_k(z) / V(z)^2`. -/
lemma local_mean_Vk_decomp {z Y Y0 Y1 : ℝ} {H : ℕ}
    (hY : 4 ≤ Y) (hYY0 : Y ≤ Y0) (hY0Y1 : Y0 ≤ Y1) (hY1z : Y1 ≤ z) (hH : 1 ≤ H)
    (hMq : ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 * Y0 ^ 2 ≤ (H : ℝ)) :
    let P := Nat.primesLE ⌊z⌋₊
    let P1 := Nat.primesLE ⌊Y⌋₊
    let P2 := P.filter fun p => ⌊Y⌋₊ < p ∧ p ≤ ⌊Y0⌋₊
    let P3 := P.filter fun p => ⌊Y0⌋₊ < p ∧ p ≤ ⌊Y1⌋₊
    let P4 := P.filter fun p => ⌊Y1⌋₊ < p
    let C1 := ∏ p ∈ P1, ((p : ℝ) / ((p : ℝ) - 1))
    let C2 := ∏ p ∈ P2, ((p : ℝ) / ((p : ℝ) - 1))
    let C3 := ∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1))
    let C4 := ∏ p ∈ P4, ((p : ℝ) / ((p : ℝ) - 1))
    let M : ℕ := ∏ p ∈ P1, p ^ 2
    (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, Vk z ((j : ℤ) - (i : ℤ)) ≤
      (Vz z) ^ 2 * C4 *
        ((1 + (M : ℝ) / (H : ℝ)) +
          C2 * (16 / Y) +
          C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ))) := by
  classical
  intro P P1 P2 P3 P4 C1 C2 C3 C4 M
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2
  have hP1_sub : P1 ⊆ P := by
    intro p hp
    have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le hmem.1 (Nat.succ_le_succ
      (Nat.floor_mono (hYY0.trans (hY0Y1.trans hY1z)))), hmem.2⟩
  have hP1_prime : ∀ p ∈ P1, p.Prime := fun p hp => hP_prime p (hP1_sub hp)
  have hfl1 : ⌊Y⌋₊ ≤ ⌊Y0⌋₊ := Nat.floor_mono hYY0
  have hfl2 : ⌊Y0⌋₊ ≤ ⌊Y1⌋₊ := Nat.floor_mono hY0Y1
  have hfl3 : ⌊Y1⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono hY1z
  have hpart : ∀ k : ℤ, ∏ p ∈ P, Rp p k =
      (∏ p ∈ P1, Rp p k) * (∏ p ∈ P2, Rp p k) * (∏ p ∈ P3, Rp p k) * (∏ p ∈ P4, Rp p k) := by
    intro k
    have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from h1)
      have hf := (Finset.mem_filter.mp h2).2.1
      omega
    have hd12_3 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun p h12 h3 => by
      have hf3 := (Finset.mem_filter.mp h3).2.1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from h1); omega
      · have hf2 := (Finset.mem_filter.mp h2).2.2; omega
    have hd123_4 : Disjoint ((P1 ∪ P2) ∪ P3) P4 := Finset.disjoint_left.mpr fun p h123 h4 => by
      have hf4 := (Finset.mem_filter.mp h4).2
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from h1); omega
        · have hf2 := (Finset.mem_filter.mp h2).2.2; omega
      · have hf3 := (Finset.mem_filter.mp h3).2.2; omega
    have hunion : ((P1 ∪ P2) ∪ P3) ∪ P4 = P := by
      ext p
      simp only [Finset.mem_union, P1, P2, P3, P4, Finset.mem_filter]
      constructor
      · rintro (((h1 | h2) | h3) | h4)
        · exact hP1_sub h1
        · exact h2.1
        · exact h3.1
        · exact h4.1
      · intro hp
        have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)
        by_cases h1 : p ≤ ⌊Y⌋₊
        · exact Or.inl (Or.inl (Or.inl (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr h1, hm.2⟩)))
        · by_cases h2 : p ≤ ⌊Y0⌋₊
          · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega, h2⟩))
          · by_cases h3 : p ≤ ⌊Y1⌋₊
            · exact Or.inl (Or.inr ⟨hp, by omega, h3⟩)
            · exact Or.inr ⟨hp, by omega⟩
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hd123_4, Finset.prod_union hd12_3, Finset.prod_union hd12]
  have hVk_eq : ∀ k : ℤ, Vk z k = (Vz z) ^ 2 * ∏ p ∈ P, Rp p k := by
    intro k
    have hVz2 : (Vz z) ^ 2 = ∏ p ∈ P, (1 - 1 / (p : ℝ)) ^ 2 := by
      unfold Vz; rw [Finset.prod_pow]
    rw [hVz2, ← Finset.prod_mul_distrib]
    unfold Vk Rp
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).two_le
    have hne : (1 - 1 / (p : ℝ)) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact (pow_pos this 2).ne'
    exact (mul_div_cancel₀ (1 - gk p k) hne).symm
  let Lf : ℤ → ℝ := fun k => ∏ p ∈ P1, Rp p k
  have hLf_nn : ∀ k, 0 ≤ Lf k := fun k =>
    Finset.prod_nonneg fun p hp => (Rp_bounds (hP1_prime p hp) k).1
  have hLf_le : ∀ k, Lf k ≤ C1 := fun k =>
    Finset.prod_le_prod₀ (fun p hp => (Rp_bounds (hP1_prime p hp) k).1)
      (fun p hp => (Rp_bounds (hP1_prime p hp) k).2.1)
  have hC1_nn : 0 ≤ C1 := Finset.prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP1_prime p hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hC2_nn : 0 ≤ C2 := Finset.prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hC3_nn : 0 ≤ C3 := Finset.prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hC4_nn : 0 ≤ C4 := Finset.prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hpt : ∀ k : ℤ, ∏ p ∈ P, Rp p k ≤
      C4 * (Lf k + C2 * ∑ q ∈ P2, Lf k * vp q k + C1 * C2 * C3 * ∑ q ∈ P3, vp q k) := by
    intro k
    rw [hpart k]
    have hP2_nn : 0 ≤ ∏ p ∈ P2, Rp p k :=
      Finset.prod_nonneg fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1
    have hP3_nn : 0 ≤ ∏ p ∈ P3, Rp p k :=
      Finset.prod_nonneg fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1
    have hP2_ub : ∏ p ∈ P2, Rp p k ≤ C2 :=
      Finset.prod_le_prod₀ (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1)
        (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).2.1)
    have hP4_ub : ∏ p ∈ P4, Rp p k ≤ C4 :=
      Finset.prod_le_prod₀ (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1)
        (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).2.1)
    have hP2_sub : ∏ p ∈ P2, Rp p k ≤ 1 + C2 * ∑ q ∈ P2, vp q k := by
      have h1 : ∏ p ∈ P2, Rp p k ≤ ∏ p ∈ P2, (1 + vp p k) :=
        Finset.prod_le_prod₀ (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1)
          (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).2.2.1)
      have h2 := prod_one_add_sub_one_le (S := P2) (a := fun p => vp p k)
        (b := fun p => 1 / ((p : ℝ) - 1)) fun p hp => by
          have hp_pr := hP_prime p (Finset.mem_filter.mp hp).1
          have hb := Rp_bounds hp_pr k
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            linarith
          refine ⟨hb.2.2.2.1, ?_⟩
          have hrew : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
            field_simp [hp1_pos.ne']; ring
          linarith [hb.2.2.2.2.2]
      have hC2_eq : ∏ p ∈ P2, (1 + 1 / ((p : ℝ) - 1)) = C2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).two_le
          linarith
        field_simp [hp1_ne]; ring
      rw [hC2_eq] at h2; linarith
    have hP3_sub : ∏ p ∈ P3, Rp p k ≤ 1 + C3 * ∑ q ∈ P3, vp q k := by
      have h1 : ∏ p ∈ P3, Rp p k ≤ ∏ p ∈ P3, (1 + vp p k) :=
        Finset.prod_le_prod₀ (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1)
          (fun p hp => (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).2.2.1)
      have h2 := prod_one_add_sub_one_le (S := P3) (a := fun p => vp p k)
        (b := fun p => 1 / ((p : ℝ) - 1)) fun p hp => by
          have hp_pr := hP_prime p (Finset.mem_filter.mp hp).1
          have hb := Rp_bounds hp_pr k
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            linarith
          refine ⟨hb.2.2.2.1, ?_⟩
          have hrew : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
            field_simp [hp1_pos.ne']; ring
          linarith [hb.2.2.2.2.2]
      have hC3_eq : ∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 1)) = C3 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).two_le
          linarith
        field_simp [hp1_ne]; ring
      rw [hC3_eq] at h2; linarith
    have h123 : Lf k * (∏ p ∈ P2, Rp p k) * (∏ p ∈ P3, Rp p k) ≤
        Lf k + C2 * ∑ q ∈ P2, Lf k * vp q k + C1 * C2 * C3 * ∑ q ∈ P3, vp q k := by
      have h1 : Lf k * (∏ p ∈ P2, Rp p k) * (∏ p ∈ P3, Rp p k) ≤
          Lf k * (∏ p ∈ P2, Rp p k) * (1 + C3 * ∑ q ∈ P3, vp q k) :=
        mul_le_mul_of_nonneg_left hP3_sub (mul_nonneg (hLf_nn k) hP2_nn)
      have h2 : Lf k * (∏ p ∈ P2, Rp p k) * (C3 * ∑ q ∈ P3, vp q k) ≤
          C1 * C2 * (C3 * ∑ q ∈ P3, vp q k) := by
        have hLC : Lf k * (∏ p ∈ P2, Rp p k) ≤ C1 * C2 :=
          mul_le_mul (hLf_le k) hP2_ub hP2_nn hC1_nn
        have h3nn : 0 ≤ C3 * ∑ q ∈ P3, vp q k := mul_nonneg hC3_nn
          (Finset.sum_nonneg fun q hq =>
            (Rp_bounds (hP_prime q (Finset.mem_filter.mp hq).1) k).2.2.2.1)
        exact mul_le_mul_of_nonneg_right hLC h3nn
      have h3 : Lf k * (∏ p ∈ P2, Rp p k) ≤ Lf k * (1 + C2 * ∑ q ∈ P2, vp q k) :=
        mul_le_mul_of_nonneg_left hP2_sub (hLf_nn k)
      have h4 : Lf k * (C2 * ∑ q ∈ P2, vp q k) = C2 * ∑ q ∈ P2, Lf k * vp q k := by
        calc Lf k * (C2 * ∑ q ∈ P2, vp q k) = C2 * (Lf k * ∑ q ∈ P2, vp q k) := by ring
          _ = C2 * ∑ q ∈ P2, Lf k * vp q k := by rw [Finset.mul_sum]
      linarith
    have hnn123 : 0 ≤ Lf k * (∏ p ∈ P2, Rp p k) * (∏ p ∈ P3, Rp p k) :=
      mul_nonneg (mul_nonneg (hLf_nn k) hP2_nn) hP3_nn
    calc Lf k * (∏ p ∈ P2, Rp p k) * (∏ p ∈ P3, Rp p k) * (∏ p ∈ P4, Rp p k)
        ≤ (Lf k + C2 * ∑ q ∈ P2, Lf k * vp q k + C1 * C2 * C3 * ∑ q ∈ P3, vp q k) * C4 :=
          mul_le_mul h123 hP4_ub (Finset.prod_nonneg fun p hp =>
            (Rp_bounds (hP_prime p (Finset.mem_filter.mp hp).1) k).1)
            (hnn123.trans h123)
      _ = C4 * (Lf k + C2 * ∑ q ∈ P2, Lf k * vp q k + C1 * C2 * C3 * ∑ q ∈ P3, vp q k) :=
          mul_comm _ _
  have hM_pos : 1 ≤ M := Finset.prod_pos fun p hp => pow_pos (hP1_prime p hp).pos 2
  have hM_eq_prim : (M : ℝ) = ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 := by
    have h1 : M = (primorial ⌊Y⌋₊) ^ 2 := by
      dsimp only [M, P1]; rw [Finset.prod_pow]; rfl
    exact_mod_cast h1
  have hLf_per : ∀ x, Lf (x + (M : ℤ)) = Lf x := by
    intro x
    refine Finset.prod_congr rfl fun p hp => ?_
    have hdvd : p ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hp
    rcases hdvd with ⟨q, hq⟩
    have hcast : (M : ℤ) = (q : ℤ) * ((p : ℤ) ^ 2) := by
      have : (M : ℤ) = ((p ^ 2 * q : ℕ) : ℤ) := by rw [← hq]
      push_cast at this; linarith
    rw [hcast]
    exact periodic_int_add_mul (Rp_periodic (hP1_prime p hp)) x (q : ℤ)
  have hAvg_Lf : (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      Lf ((j : ℤ) - (i : ℤ)) ≤ 1 + (M : ℝ) / (H : ℝ) := by
    have havg := periodic_avg_le hM_pos hH hLf_nn hLf_per
    have hmean : ∑ r ∈ Finset.range M, Lf (r : ℤ) = (M : ℝ) := by
      have hcrt := crt_prod_period_sum P1 hP1_prime Rp (fun p hp => Rp_periodic (hP1_prime p hp))
      have hprod : ∏ p ∈ P1, ∑ r ∈ Finset.range (p ^ 2), Rp p (r : ℤ) = (M : ℝ) := by
        rw [Finset.prod_congr rfl fun p hp => sum_range_Rp (hP1_prime p hp)]
        dsimp only [M]; simp [Nat.cast_prod, Nat.cast_pow]
      exact hcrt.trans hprod
    rw [hmean] at havg
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have : (1 / (M : ℝ)) * (M : ℝ) = 1 := by field_simp [hMne]
    rwa [this, mul_one] at havg
  have hAvg_P2 : ∑ q ∈ P2, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) ≤ 16 / Y := by
    have hq_avg : ∀ q ∈ P2, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) ≤ 2 / ((q : ℝ) - 1) ^ 2 := by
      intro q hq
      have hqP := (Finset.mem_filter.mp hq).1
      have hq_pr := hP_prime q hqP
      have hq_not_P1 : q ∉ P1 := fun h => by
        have hm := Nat.mem_primesBelow.mp (show q ∈ Nat.primesBelow _ from h)
        have hf := (Finset.mem_filter.mp hq).2.1
        omega
      let fS : ℕ → ℤ → ℝ := fun p x => if p = q then vp q x else Rp p x
      have hfS_eq : ∀ x, ∏ p ∈ insert q P1, fS p x = Lf x * vp q x := by
        intro x
        rw [Finset.prod_insert hq_not_P1]
        have h1 : fS q x = vp q x := if_pos rfl
        have h2 : ∏ p ∈ P1, fS p x = Lf x :=
          Finset.prod_congr rfl fun p hp =>
            if_neg (fun h => hq_not_P1 (by rwa [← h]))
        rw [h1, h2, mul_comm]
      have hM_q_pos : 1 ≤ q ^ 2 * M := Nat.mul_pos (pow_pos hq_pr.pos 2) hM_pos
      have hf_per : ∀ x, Lf (x + ((q ^ 2 * M : ℕ) : ℤ)) * vp q (x + ((q ^ 2 * M : ℕ) : ℤ)) =
          Lf x * vp q x := by
        intro x
        have h1 : Lf (x + ((q ^ 2 * M : ℕ) : ℤ)) = Lf x := by
          have : x + ((q ^ 2 * M : ℕ) : ℤ) = x + ((q ^ 2 : ℕ) : ℤ) * (M : ℤ) := by push_cast; ring
          rw [this]; exact periodic_int_add_mul hLf_per x _
        have h2 : vp q (x + ((q ^ 2 * M : ℕ) : ℤ)) = vp q x := by
          have : x + ((q ^ 2 * M : ℕ) : ℤ) = x + (M : ℤ) * ((q : ℤ) ^ 2) := by push_cast; ring
          rw [this]; exact periodic_int_add_mul (vp_periodic hq_pr) x _
        rw [h1, h2]
      have havg := periodic_avg_le hM_q_pos hH
        (fun x => mul_nonneg (hLf_nn x) (Rp_bounds hq_pr x).2.2.2.1) hf_per
      have hsum_le : ∑ r ∈ Finset.range (q ^ 2 * M), Lf (r : ℤ) * vp q (r : ℤ) ≤
          ((q ^ 2 * M : ℕ) : ℝ) / ((q : ℝ) - 1) ^ 2 := by
        have hS_pr : ∀ p ∈ insert q P1, p.Prime := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · exact hq_pr
          · exact hP1_prime p hp1
        have hS_per : ∀ p ∈ insert q P1, ∀ x, fS p (x + (p : ℤ) ^ 2) = fS p x := fun p hp x => by
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · simp only [fS, if_pos rfl]; exact vp_periodic hq_pr x
          · have hne : p ≠ q := fun h => hq_not_P1 (h ▸ hp1)
            simp only [fS, if_neg hne]; exact Rp_periodic (hP1_prime p hp1) x
        have hcrt := crt_prod_period_sum (insert q P1) hS_pr fS hS_per
        rw [Finset.prod_insert hq_not_P1, Finset.prod_insert hq_not_P1] at hcrt
        have hrhs1 : ∑ r ∈ Finset.range (q ^ 2), fS q (r : ℤ) =
            ∑ r ∈ Finset.range (q ^ 2), vp q (r : ℤ) :=
          Finset.sum_congr rfl fun _ _ => if_pos rfl
        have hrhs2 : ∏ p ∈ P1, ∑ r ∈ Finset.range (p ^ 2), fS p (r : ℤ) =
            ∏ p ∈ P1, ∑ r ∈ Finset.range (p ^ 2), Rp p (r : ℤ) :=
          Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun _ _ =>
            if_neg (fun h => hq_not_P1 (by rwa [← h]))
        have h1 : ∑ r ∈ Finset.range (q ^ 2 * M), Lf (r : ℤ) * vp q (r : ℤ) =
            (∑ r ∈ Finset.range (q ^ 2), vp q (r : ℤ)) *
              ∏ p ∈ P1, ∑ r ∈ Finset.range (p ^ 2), Rp p (r : ℤ) := by
          rw [← hrhs1, ← hrhs2, ← hcrt]
          refine Finset.sum_congr rfl fun r _ => (hfS_eq (r : ℤ)).symm
        have hP1_prod : ∏ p ∈ P1, ∑ r ∈ Finset.range (p ^ 2), Rp p (r : ℤ) = (M : ℝ) := by
          rw [Finset.prod_congr rfl fun p hp => sum_range_Rp (hP1_prime p hp)]
          dsimp only [M]; simp [Nat.cast_prod, Nat.cast_pow]
        rw [h1, hP1_prod]
        have hvp_s := sum_range_vp_le hq_pr
        calc (∑ r ∈ Finset.range (q ^ 2), vp q (r : ℤ)) * (M : ℝ)
            ≤ ((q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 2) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right hvp_s (Nat.cast_nonneg M)
          _ = ((q ^ 2 * M : ℕ) : ℝ) / ((q : ℝ) - 1) ^ 2 := by push_cast; ring
      have hMq_le_H : ((q ^ 2 * M : ℕ) : ℝ) ≤ (H : ℝ) := by
        have hq_le_Y0 : (q : ℝ) ≤ Y0 :=
          (Nat.cast_le.mpr (Finset.mem_filter.mp hq).2.2).trans (Nat.floor_le (by linarith))
        have hq2_le : (q : ℝ) ^ 2 ≤ Y0 ^ 2 := by nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
        have h1 : ((q ^ 2 * M : ℕ) : ℝ) = (M : ℝ) * (q : ℝ) ^ 2 := by push_cast; ring
        rw [h1, hM_eq_prim]
        exact (mul_le_mul_of_nonneg_left hq2_le (sq_nonneg _)).trans hMq
      have hM_q_ne : ((q ^ 2 * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q ^ 2 * M ≠ 0 by omega)
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      have hmean_le : (1 / ((q ^ 2 * M : ℕ) : ℝ)) *
          ∑ r ∈ Finset.range (q ^ 2 * M), Lf (r : ℤ) * vp q (r : ℤ) ≤ 1 / ((q : ℝ) - 1) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsum_le
          (show (0 : ℝ) ≤ 1 / ((q ^ 2 * M : ℕ) : ℝ) by positivity)
        have h2 : (1 / ((q ^ 2 * M : ℕ) : ℝ)) * (((q ^ 2 * M : ℕ) : ℝ) / ((q : ℝ) - 1) ^ 2) =
            1 / ((q : ℝ) - 1) ^ 2 := by field_simp [hM_q_ne]
        linarith
      have hfac_le : 1 + ((q ^ 2 * M : ℕ) : ℝ) / (H : ℝ) ≤ 2 := by
        have : ((q ^ 2 * M : ℕ) : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr hMq_le_H
        linarith
      calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ))
          ≤ (1 + ((q ^ 2 * M : ℕ) : ℝ) / (H : ℝ)) *
              ((1 / ((q ^ 2 * M : ℕ) : ℝ)) *
                ∑ r ∈ Finset.range (q ^ 2 * M), Lf (r : ℤ) * vp q (r : ℤ)) := havg
        _ ≤ 2 * (1 / ((q : ℝ) - 1) ^ 2) :=
            mul_le_mul hfac_le hmean_le (mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
              mul_nonneg (hLf_nn _) (Rp_bounds hq_pr _).2.2.2.1)) (by norm_num)
        _ = 2 / ((q : ℝ) - 1) ^ 2 := by ring
    have hP2_sub : P2 ⊆ (Nat.primesLE ⌊Y0⌋₊).filter (fun p => ⌊Y⌋₊ < p) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
      exact ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr hp.2.2, hm.2⟩, hp.2.1⟩
    calc ∑ q ∈ P2, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ))
        ≤ ∑ q ∈ P2, 2 / ((q : ℝ) - 1) ^ 2 := Finset.sum_le_sum hq_avg
      _ = 2 * ∑ q ∈ P2, (1 : ℝ) / ((q : ℝ) - 1) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * ∑ q ∈ (Nat.primesLE ⌊Y0⌋₊).filter (fun p => ⌊Y⌋₊ < p), (1 : ℝ) / ((q : ℝ) - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hP2_sub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (8 / Y) := mul_le_mul_of_nonneg_left (sum_primes_inv_pred_sq_le hY hYY0) (by norm_num)
      _ = 16 / Y := by ring
  have hAvg_P3 : ∑ q ∈ P3, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      vp q ((j : ℤ) - (i : ℤ)) ≤ 8 / Y0 + 4 * Y1 / (H : ℝ) := by
    have hq_avg : ∀ q ∈ P3, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        vp q ((j : ℤ) - (i : ℤ)) ≤ 1 / ((q : ℝ) - 1) ^ 2 + 4 / (H : ℝ) := by
      intro q hq
      have hq_pr := hP_prime q (Finset.mem_filter.mp hq).1
      have havg := periodic_avg_le (pow_pos hq_pr.pos 2) hH
        (fun x => (Rp_bounds hq_pr x).2.2.2.1) (by intro x; simpa using vp_periodic hq_pr x)
      have hsum_le := sum_range_vp_le hq_pr
      have hq2_pos : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hq_pr.pos 2
      have hmean_le : (1 / ((q ^ 2 : ℕ) : ℝ)) * ∑ r ∈ Finset.range (q ^ 2), vp q (r : ℤ) ≤
          1 / ((q : ℝ) - 1) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsum_le
          (show (0 : ℝ) ≤ 1 / ((q ^ 2 : ℕ) : ℝ) by positivity)
        have h2 : (1 / ((q ^ 2 : ℕ) : ℝ)) * ((q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 2) =
            1 / ((q : ℝ) - 1) ^ 2 := by
          push_cast; field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq_pr.ne_zero]
        linarith
      have hq2_div : ((q ^ 2 : ℕ) : ℝ) / ((q : ℝ) - 1) ^ 2 ≤ 4 := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        push_cast; rw [div_le_iff₀ (pow_pos hq1_pos 2)]; nlinarith
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              vp q ((j : ℤ) - (i : ℤ))
          ≤ (1 + ((q ^ 2 : ℕ) : ℝ) / (H : ℝ)) * (1 / ((q : ℝ) - 1) ^ 2) :=
            havg.trans (mul_le_mul_of_nonneg_left hmean_le (by positivity))
        _ = 1 / ((q : ℝ) - 1) ^ 2 + (((q ^ 2 : ℕ) : ℝ) / ((q : ℝ) - 1) ^ 2) / (H : ℝ) := by ring
        _ ≤ 1 / ((q : ℝ) - 1) ^ 2 + 4 / (H : ℝ) := by gcongr
    have hP3_sub : P3 ⊆ (Nat.primesLE ⌊Y1⌋₊).filter (fun p => ⌊Y0⌋₊ < p) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
      exact ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr hp.2.2, hm.2⟩, hp.2.1⟩
    have hP3_card : (P3.card : ℝ) ≤ Y1 := by
      have hsub1 : P3 ⊆ Finset.Icc 1 ⌊Y1⌋₊ := by
        intro p hp
        have hm := Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)
        exact Finset.mem_Icc.mpr ⟨hm.2.one_le, (Finset.mem_filter.mp hp).2.2⟩
      have hc : P3.card ≤ ⌊Y1⌋₊ := (Finset.card_le_card hsub1).trans (by simp)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
    calc ∑ q ∈ P3, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            vp q ((j : ℤ) - (i : ℤ))
        ≤ ∑ q ∈ P3, (1 / ((q : ℝ) - 1) ^ 2 + 4 / (H : ℝ)) := Finset.sum_le_sum hq_avg
      _ = (∑ q ∈ P3, (1 : ℝ) / ((q : ℝ) - 1) ^ 2) + (P3.card : ℝ) * (4 / (H : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 / Y0 + 4 * Y1 / (H : ℝ) := by
          have h1 : ∑ q ∈ P3, (1 : ℝ) / ((q : ℝ) - 1) ^ 2 ≤ 8 / Y0 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hP3_sub fun _ _ _ => by positivity).trans
              (sum_primes_inv_pred_sq_le (hY.trans hYY0) hY0Y1)
          have h2 : (P3.card : ℝ) * (4 / (H : ℝ)) ≤ 4 * Y1 / (H : ℝ) := by
            have := mul_le_mul_of_nonneg_right hP3_card (show (0 : ℝ) ≤ 4 / (H : ℝ) by positivity)
            linarith [show Y1 * (4 / (H : ℝ)) = 4 * Y1 / (H : ℝ) by ring]
          linarith
  have havg_sum : (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      (Lf ((j : ℤ) - (i : ℤ)) + C2 * ∑ q ∈ P2, Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) +
        C1 * C2 * C3 * ∑ q ∈ P3, vp q ((j : ℤ) - (i : ℤ))) ≤
      (1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) + C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)) := by
    have hsplit : (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          (Lf ((j : ℤ) - (i : ℤ)) +
            C2 * ∑ q ∈ P2, Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) +
            C1 * C2 * C3 * ∑ q ∈ P3, vp q ((j : ℤ) - (i : ℤ))) =
        ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, Lf ((j : ℤ) - (i : ℤ))) +
          C2 * (∑ q ∈ P2, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ))) +
          C1 * C2 * C3 * (∑ q ∈ P3, (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            vp q ((j : ℤ) - (i : ℤ))) := by
      simp_rw [Finset.sum_add_distrib]
      have hcomm2 : ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ q ∈ P2,
            Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) =
          ∑ q ∈ P2, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) := by
        simp_rw [Finset.sum_comm (s := Finset.range H) (t := P2)]
      have hcomm3 : ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ q ∈ P3,
            vp q ((j : ℤ) - (i : ℤ)) =
          ∑ q ∈ P3, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            vp q ((j : ℤ) - (i : ℤ)) := by
        simp_rw [Finset.sum_comm (s := Finset.range H) (t := P3)]
      have hterm2_eq : ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            C2 * ∑ q ∈ P2, Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) =
          C2 * ∑ q ∈ P2, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) := by
        rw [← hcomm2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have hterm3_eq : ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            C1 * C2 * C3 * ∑ q ∈ P3, vp q ((j : ℤ) - (i : ℤ)) =
          C1 * C2 * C3 * ∑ q ∈ P3, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            vp q ((j : ℤ) - (i : ℤ)) := by
        rw [← hcomm3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hterm2_eq, hterm3_eq]
      conv_rhs =>
        rw [← Finset.mul_sum (s := P2) (a := (1 / (H : ℝ) ^ 2)),
          ← Finset.mul_sum (s := P3) (a := (1 / (H : ℝ) ^ 2))]
      ring
    rw [hsplit]
    have h2 := mul_le_mul_of_nonneg_left hAvg_P2 hC2_nn
    have h3 := mul_le_mul_of_nonneg_left hAvg_P3 (mul_nonneg (mul_nonneg hC1_nn hC2_nn) hC3_nn)
    linarith
  calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, Vk z ((j : ℤ) - (i : ℤ))
      = (Vz z) ^ 2 * ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ∏ p ∈ P, Rp p ((j : ℤ) - (i : ℤ))) := by
        simp_rw [hVk_eq, ← Finset.mul_sum]; ring
    _ ≤ (Vz z) ^ 2 * ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          C4 * (Lf ((j : ℤ) - (i : ℤ)) +
            C2 * ∑ q ∈ P2, Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) +
            C1 * C2 * C3 * ∑ q ∈ P3, vp q ((j : ℤ) - (i : ℤ)))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt ((j : ℤ) - (i : ℤ))
    _ = (Vz z) ^ 2 * C4 * ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          (Lf ((j : ℤ) - (i : ℤ)) +
            C2 * ∑ q ∈ P2, Lf ((j : ℤ) - (i : ℤ)) * vp q ((j : ℤ) - (i : ℤ)) +
            C1 * C2 * C3 * ∑ q ∈ P3, vp q ((j : ℤ) - (i : ℤ)))) := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ (Vz z) ^ 2 * C4 *
          ((1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) + C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ))) :=
        mul_le_mul_of_nonneg_left havg_sum (mul_nonneg (sq_nonneg _) hC4_nn)

/-- Bound on the large-prime factor `C4` in `local_mean_Vk`. -/
lemma local_mean_C4_bound {X H : ℕ} {α δ z : ℝ}
    (hX4 : 4 ≤ X) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 1000)
    (hδ_pos : 0 < δ) (hδ_le_1 : δ ≤ 1 / 10)
    (hz : z = (X : ℝ) ^ α)
    (hH_le : (H : ℝ) ≤ (X : ℝ) ^ (α * (1 - α ^ 2)))
    (hH_half : (1 / 2 : ℝ) * (X : ℝ) ^ (α * (1 - α ^ 2)) ≤ (H : ℝ))
    (hH_big : Real.exp 1000 ≤ (H : ℝ))
    (hllH_big : max 100 (1000 / δ) ≤ Real.log ((1 / 100 : ℝ) * Real.log (H : ℝ))) :
    let Y1 : ℝ := (H : ℝ) ^ (1 - α ^ 2)
    ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter fun p => ⌊Y1⌋₊ < p,
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 + 4 * α ^ 2 + δ := by
  intro Y1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h1mα2_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hH_ge_10 : (10 : ℝ) ≤ (H : ℝ) := by
    have : (10 : ℝ) ≤ Real.exp 1000 := by
      have h1 := Real.add_one_le_exp (1000 : ℝ); linarith
    linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_ge : 1000 ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1000) hH_big
    rwa [Real.log_exp] at this
  set Y : ℝ := (1 / 100 : ℝ) * Real.log (H : ℝ)
  have hY_ge : 10 ≤ Y := by dsimp only [Y]; linarith
  have hlogY_ge_δ : 1000 / δ ≤ Real.log Y := le_trans (le_max_right _ _) hllH_big
  have hlogY1_eq : Real.log Y1 = (1 - α ^ 2) * Real.log (H : ℝ) :=
    Real.log_rpow hH_pos (1 - α ^ 2)
  have h1m_half : (1 / 2 : ℝ) ≤ 1 - α ^ 2 := by nlinarith
  have hYY1 : Y ≤ Y1 := by
    have hlog_le : Real.log Y ≤ Real.log Y1 := by
      have h1 : Real.log Y ≤ Y := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < Y by linarith)]
      rw [hlogY1_eq]; dsimp only [Y] at h1 ⊢; nlinarith
    exact (Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hH_pos _)).mp hlog_le
  have hY1z : Y1 ≤ z := by
    rw [hz]
    calc Y1 = (H : ℝ) ^ (1 - α ^ 2) := rfl
      _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = (H : ℝ) := Real.rpow_one _
      _ ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) := hH_le
      _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have h1 := prod_Ioc_primes_div_pred_le (by linarith : (2 : ℝ) ≤ Y1) hY1z
  have hlogY1_ge : 500 ≤ Real.log Y1 := by rw [hlogY1_eq]; nlinarith
  have hlogY1_ge_δ : 1000 / δ ≤ Real.log Y1 := by
    have hle : Real.log Y ≤ Real.log Y1 := Real.log_le_log (by linarith) hYY1
    linarith
  have hlogz_div : Real.log z / Real.log Y1 ≤ 1 + 3 * α ^ 2 + δ / 4 := by
    have hlogH_lb : α * (1 - α ^ 2) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (H : ℝ) := by
      have h := Real.log_le_log (by positivity) hH_half
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hXpos _).ne',
        Real.log_rpow hXpos, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlogz_eq : Real.log z = α * Real.log (X : ℝ) := by rw [hz]; exact Real.log_rpow hXpos α
    have hlogz_le : Real.log z ≤ (Real.log (H : ℝ) + Real.log 2) / (1 - α ^ 2) := by
      rw [le_div_iff₀ h1mα2_pos, hlogz_eq]; linarith
    have hlog2_div : Real.log 2 / Real.log (H : ℝ) ≤ δ / 8 := by
      have hlogH_ge_δ : 1000 / δ ≤ Real.log (H : ℝ) := by
        have : Real.log Y1 ≤ Real.log (H : ℝ) := by rw [hlogY1_eq]; nlinarith
        linarith
      rw [div_le_iff₀ (by linarith)]
      have h2 := (div_le_iff₀ hδ_pos).mp hlogH_ge_δ
      linarith [Real.log_two_lt_d9]
    rw [hlogY1_eq, div_le_iff₀ (by positivity)]
    have hinv2 : 1 ≤ (1 + 3 * α ^ 2) * (1 - α ^ 2) ^ 2 := by
      have hsq : α ^ 2 ≤ 1 / 1000 := by nlinarith only [hα_pos, hα_le]
      have hα4 : α ^ 4 ≤ α ^ 2 / 1000 := by nlinarith only [hsq, sq_nonneg α]
      have hα6 : 0 ≤ α ^ 6 := by positivity
      have hpoly : (1 + 3 * α ^ 2) * (1 - α ^ 2) ^ 2 - 1 = α ^ 2 - 5 * α ^ 4 + 3 * α ^ 6 := by ring
      linarith only [hpoly, hα4, hα6, sq_nonneg α]
    have hmul : (Real.log (H : ℝ) + Real.log 2) / (1 - α ^ 2) ≤
        (1 + 3 * α ^ 2 + δ / 4) * ((1 - α ^ 2) * Real.log (H : ℝ)) := by
      rw [div_le_iff₀ h1mα2_pos]
      have hstep1 : Real.log (H : ℝ) ≤
          (1 + 3 * α ^ 2) * ((1 - α ^ 2) ^ 2 * Real.log (H : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hinv2 (show 0 ≤ Real.log (H : ℝ) by linarith)
        have heq : (1 + 3 * α ^ 2) * (1 - α ^ 2) ^ 2 * Real.log (H : ℝ) =
            (1 + 3 * α ^ 2) * ((1 - α ^ 2) ^ 2 * Real.log (H : ℝ)) := by ring
        linarith only [hm, heq]
      have hstep2 : Real.log 2 ≤ (δ / 8) * Real.log (H : ℝ) :=
        (div_le_iff₀ (by linarith)).mp hlog2_div
      have hstep3 : (δ / 8) * Real.log (H : ℝ) ≤
          (δ / 4) * ((1 - α ^ 2) ^ 2 * Real.log (H : ℝ)) := by
        have h1m2 : 1 / 2 ≤ (1 - α ^ 2) ^ 2 := by nlinarith only [hα_pos, hα_le]
        have hdH : 0 ≤ δ * Real.log (H : ℝ) := by positivity
        nlinarith only [h1m2, hdH]
      have hrearr : (1 + 3 * α ^ 2 + δ / 4) * ((1 - α ^ 2) * Real.log (H : ℝ)) * (1 - α ^ 2) =
          (1 + 3 * α ^ 2) * ((1 - α ^ 2) ^ 2 * Real.log (H : ℝ)) +
            (δ / 4) * ((1 - α ^ 2) ^ 2 * Real.log (H : ℝ)) := by ring
      linarith only [hstep1, hstep2, hstep3, hrearr]
    exact hlogz_le.trans hmul
  have hexp_le : Real.exp (35 / Real.log Y1) ≤ 1 + δ / 4 := by
    have ht : 35 / Real.log Y1 ≤ δ / 8 := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ_pos).mp hlogY1_ge_δ
      linarith
    have h2 : 35 / Real.log Y1 ≤ 1 / 2 := by linarith
    have hexp2t : Real.exp (35 / Real.log Y1) ≤ 1 + 2 * (35 / Real.log Y1) := by
      have h := Real.add_one_le_exp (-(35 / Real.log Y1))
      have hinv := Real.exp_neg (35 / Real.log Y1)
      have hpos : 0 < 1 - 35 / Real.log Y1 := by linarith
      have hle : Real.exp (35 / Real.log Y1) ≤ (1 - 35 / Real.log Y1)⁻¹ := by
        rw [← inv_inv (Real.exp _), ← hinv]
        exact inv_anti₀ hpos (by linarith)
      have hlin : (1 - 35 / Real.log Y1)⁻¹ ≤ 1 + 2 * (35 / Real.log Y1) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith only [h2, show 0 ≤ 35 / Real.log Y1 by positivity]
      exact hle.trans hlin
    linarith
  have hprod_le : (1 + 3 * α ^ 2 + δ / 4) * (1 + δ / 4) ≤ 1 + 4 * α ^ 2 + δ := by
    nlinarith [sq_nonneg α, hδ_pos, hδ_le_1]
  exact h1.trans
    ((mul_le_mul hlogz_div hexp_le (Real.exp_pos _).le (by positivity)).trans hprod_le)

/-- Range inequalities and primorial period bound for `local_mean_Vk`. -/
lemma local_mean_range_setup {X H : ℕ} {α δ z : ℝ}
    (hX4 : 4 ≤ X) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 1000) (hδ_pos : 0 < δ)
    (hz : z = (X : ℝ) ^ α)
    (hH_le : (H : ℝ) ≤ (X : ℝ) ^ (α * (1 - α ^ 2)))
    (hH_big : Real.exp 1000 ≤ (H : ℝ))
    (hllH_big : max 100 (1000 / δ) ≤ Real.log ((1 / 100 : ℝ) * Real.log (H : ℝ))) :
    let Y : ℝ := (1 / 100 : ℝ) * Real.log (H : ℝ)
    let Y0 : ℝ := (H : ℝ) ^ (1 / 4 : ℝ)
    let Y1 : ℝ := (H : ℝ) ^ (1 - α ^ 2)
    let M : ℕ := ∏ p ∈ Nat.primesLE ⌊Y⌋₊, p ^ 2
    4 ≤ Y ∧ Y ≤ Y0 ∧ Y0 ≤ Y1 ∧ Y1 ≤ z ∧ 1 ≤ H ∧
    ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 * Y0 ^ 2 ≤ (H : ℝ) ∧
    (M : ℝ) / (H : ℝ) ≤ δ := by
  intro Y Y0 Y1 M
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hH_ge_10 : (10 : ℝ) ≤ (H : ℝ) := by
    have : (10 : ℝ) ≤ Real.exp 1000 := by
      have h1 := Real.add_one_le_exp (1000 : ℝ); linarith
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_ge : 1000 ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1000) hH_big
    rwa [Real.log_exp] at this
  have hY_ge : 10 ≤ Y := by dsimp only [Y]; linarith
  have hY_ge4 : 4 ≤ Y := by linarith
  have hlogY_ge : 100 ≤ Real.log Y := le_trans (le_max_left _ _) hllH_big
  have hlogY_ge_δ : 1000 / δ ≤ Real.log Y := le_trans (le_max_right _ _) hllH_big
  have hlogY0_eq : Real.log Y0 = (1 / 4 : ℝ) * Real.log (H : ℝ) :=
    Real.log_rpow hH_pos (1 / 4)
  have hYY0 : Y ≤ Y0 := by
    have hlog_le : Real.log Y ≤ Real.log Y0 := by
      have h1 : Real.log Y ≤ Y := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < Y by linarith)]
      rw [hlogY0_eq]; dsimp only [Y] at h1 ⊢; linarith
    exact (Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hH_pos _)).mp hlog_le
  have hY0Y1 : Y0 ≤ Y1 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hα_pos, hα_le])
  have hY1z : Y1 ≤ z := by
    rw [hz]
    calc Y1 = (H : ℝ) ^ (1 - α ^ 2) := rfl
      _ ≤ (H : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [sq_nonneg α])
      _ = (H : ℝ) := Real.rpow_one _
      _ ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) := hH_le
      _ ≤ (X : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hα_pos, sq_nonneg α])
  have hprim_sq : ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) ^ (1 / 25 : ℝ) := by
    have h1 := primorial_sq_le_exp (show 0 ≤ Y by linarith)
    have h2 : Real.exp (4 * Y) = (H : ℝ) ^ (1 / 25 : ℝ) := by
      rw [Real.rpow_def_of_pos hH_pos]; congr 1; dsimp only [Y]; ring
    linarith
  have hMq : ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 * Y0 ^ 2 ≤ (H : ℝ) := by
    have hY0sq : Y0 ^ 2 = (H : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [Y0]
      rw [← Real.rpow_natCast ((H : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hH_pos.le]; norm_num
    rw [hY0sq]
    calc ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ (1 / 2 : ℝ)
        ≤ (H : ℝ) ^ (1 / 25 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hprim_sq (by positivity)
      _ = (H : ℝ) ^ (27 / 50 : ℝ) := by rw [← Real.rpow_add hH_pos]; norm_num
      _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (H : ℝ) := Real.rpow_one _
  have hM_div_H : (M : ℝ) / (H : ℝ) ≤ δ := by
    have hM_eq : (M : ℝ) = ((primorial ⌊Y⌋₊ : ℕ) : ℝ) ^ 2 := by
      have : M = (primorial ⌊Y⌋₊) ^ 2 := by dsimp only [M]; rw [Finset.prod_pow]; rfl
      exact_mod_cast this
    rw [hM_eq]
    have h1 : (H : ℝ) ^ (1 / 25 : ℝ) / (H : ℝ) = ((H : ℝ) ^ (24 / 25 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hH_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hH_pos]
      norm_num
    have h2 : (H : ℝ) ^ (1 / 25 : ℝ) / (H : ℝ) ≤ 1 / Real.log Y := by
      have hlogY_le : Real.log Y ≤ (H : ℝ) ^ (24 / 25 : ℝ) := by
        have hY_le_H : Y ≤ (H : ℝ) ^ (24 / 25 : ℝ) := by
          have hlog_le : Real.log (H : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos (1 / 2 : ℝ))
            rw [Real.log_rpow hH_pos] at this; linarith
          have hrp : (H : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (24 / 25 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          dsimp only [Y]; linarith
        linarith [Real.log_le_sub_one_of_pos (show 0 < Y by linarith)]
      rw [h1, one_div]
      exact inv_anti₀ (by linarith) hlogY_le
    have h3 : 1 / Real.log Y ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ_pos).mp hlogY_ge_δ
      linarith
    exact ((div_le_div_of_nonneg_right hprim_sq hH_pos.le).trans h2).trans h3
  exact ⟨hY_ge4, hYY0, hY0Y1, hY1z, hH1, hMq, hM_div_H⟩

/-- Bounds on the lower-range factors `C2*(16/Y)` and `C1*C2*C3*(8/Y0+4*Y1/H)`. -/
lemma local_mean_C_factors {H : ℕ} {α δ z : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 1000) (hδ_pos : 0 < δ)
    (hH_big : Real.exp 1000 ≤ (H : ℝ))
    (hllH_big : max 100 (1000 / δ) ≤ Real.log ((1 / 100 : ℝ) * Real.log (H : ℝ)))
    (hpow_small : (Real.log (H : ℝ)) ^ 2 / (H : ℝ) ^ (α ^ 2) <
      δ / (10 * (16 * (2 * Real.exp (35 / Real.log 2) / Real.log 2) * 8)))
    (hYY0 : (1 / 100 : ℝ) * Real.log (H : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ))
    (hY0Y1 : (H : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ) ^ (1 - α ^ 2)) :
    let Y : ℝ := (1 / 100 : ℝ) * Real.log (H : ℝ)
    let Y0 : ℝ := (H : ℝ) ^ (1 / 4 : ℝ)
    let Y1 : ℝ := (H : ℝ) ^ (1 - α ^ 2)
    let P := Nat.primesLE ⌊z⌋₊
    let P1 := Nat.primesLE ⌊Y⌋₊
    let P2 := P.filter fun p => ⌊Y⌋₊ < p ∧ p ≤ ⌊Y0⌋₊
    let P3 := P.filter fun p => ⌊Y0⌋₊ < p ∧ p ≤ ⌊Y1⌋₊
    let C1 := ∏ p ∈ P1, ((p : ℝ) / ((p : ℝ) - 1))
    let C2 := ∏ p ∈ P2, ((p : ℝ) / ((p : ℝ) - 1))
    let C3 := ∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1))
    C2 * (16 / Y) ≤ δ ∧ C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)) ≤ δ := by
  intro Y Y0 Y1 P P1 P2 P3 C1 C2 C3
  have hH_ge_10 : (10 : ℝ) ≤ (H : ℝ) := by
    linarith [Real.add_one_le_exp (1000 : ℝ)]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_ge : 1000 ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1000) hH_big
    rwa [Real.log_exp] at this
  have hY_ge : 10 ≤ Y := by dsimp only [Y]; linarith
  have hlogY_ge : 100 ≤ Real.log Y := le_trans (le_max_left _ _) hllH_big
  have hlogY_ge_δ : 1000 / δ ≤ Real.log Y := le_trans (le_max_right _ _) hllH_big
  have hlogY0_eq : Real.log Y0 = (1 / 4 : ℝ) * Real.log (H : ℝ) := Real.log_rpow hH_pos (1 / 4)
  have hlogY1_eq : Real.log Y1 = (1 - α ^ 2) * Real.log (H : ℝ) :=
    Real.log_rpow hH_pos (1 - α ^ 2)
  have hprod_sub : ∀ (A B : Finset ℕ), A ⊆ B → (∀ p ∈ B, 2 ≤ p) →
      ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ B, ((p : ℝ) / ((p : ℝ) - 1)) := by
    intro A B hAB hB2
    rw [← Finset.prod_sdiff hAB]
    have h1 : 1 ≤ ∏ p ∈ B \ A, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.one_le_prod₀ fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB2 p (Finset.mem_sdiff.mp hp).1
        rw [one_le_div (by linarith)]; linarith
    have hnn : 0 ≤ ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB2 p (hAB hp)
        exact div_nonneg (by linarith) (by linarith)
    nlinarith only [h1, hnn]
  have hC1_le : C1 ≤ (2 * Real.exp (35 / Real.log 2) / Real.log 2) * Real.log Y := by
    have h2mem : 2 ∈ P1 := Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_iff.mpr (Nat.le_floor (by norm_num; linarith)), Nat.prime_two⟩
    have hsplit : P1 = insert 2 ((Nat.primesLE ⌊Y⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p)) := by
      ext p; simp only [P1, Finset.mem_insert, Finset.mem_filter]
      rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      constructor
      · intro hp
        have h2le := (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2.two_le
        by_cases h : p = 2
        · exact Or.inl h
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact h2mem
        · exact hp
    have hnot : 2 ∉ (Nat.primesLE ⌊Y⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p) := by
      simp [Finset.mem_filter]
    have hprod := prod_Ioc_primes_div_pred_le (a := 2) (b := Y) le_rfl (by linarith)
    dsimp only [C1]
    rw [hsplit, Finset.prod_insert hnot, show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num]
    have hm := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (Real.log Y / Real.log 2 * Real.exp (35 / Real.log 2)) =
      2 * Real.exp (35 / Real.log 2) / Real.log 2 * Real.log Y by ring]
  have hC2_le : C2 ≤ (Real.log (H : ℝ) / (2 * Real.log Y)) := by
    have hsub : P2 ⊆ (Nat.primesLE ⌊Y0⌋₊).filter (fun p => ⌊Y⌋₊ < p) := by
      intro p hp; rw [Finset.mem_filter] at hp ⊢
      have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
      exact ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr hp.2.2, hm.2⟩, hp.2.1⟩
    have h1 : C2 ≤ ∏ p ∈ (Nat.primesLE ⌊Y0⌋₊).filter (fun p => ⌊Y⌋₊ < p),
        ((p : ℝ) / ((p : ℝ) - 1)) :=
      hprod_sub _ _ hsub fun p hp =>
        (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from
          (Finset.mem_filter.mp hp).1)).2.two_le
    have h2 := prod_Ioc_primes_div_pred_le (by linarith : (2 : ℝ) ≤ Y) hYY0
    have hexp2 : Real.exp (35 / Real.log Y) ≤ 2 := by
      have h35 : 35 / Real.log Y ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hsq : (Real.exp (35 / Real.log Y)) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]
        calc Real.exp (2 * (35 / Real.log Y)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (35 / Real.log Y)]
    have h3 : Real.log Y0 / Real.log Y * Real.exp (35 / Real.log Y) ≤
        Real.log (H : ℝ) / (2 * Real.log Y) := by
      rw [hlogY0_eq]
      have hm := mul_le_mul_of_nonneg_left hexp2
        (show 0 ≤ (1 / 4 : ℝ) * Real.log (H : ℝ) / Real.log Y by positivity)
      linarith [show (1 / 4 : ℝ) * Real.log (H : ℝ) / Real.log Y * 2 =
        Real.log (H : ℝ) / (2 * Real.log Y) by ring]
    exact (h1.trans h2).trans h3
  have hC3_le : C3 ≤ 8 := by
    have hsub : P3 ⊆ (Nat.primesLE ⌊Y1⌋₊).filter (fun p => ⌊Y0⌋₊ < p) := by
      intro p hp; rw [Finset.mem_filter] at hp ⊢
      have hm := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
      exact ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr hp.2.2, hm.2⟩, hp.2.1⟩
    have h1 : C3 ≤ ∏ p ∈ (Nat.primesLE ⌊Y1⌋₊).filter (fun p => ⌊Y0⌋₊ < p),
        ((p : ℝ) / ((p : ℝ) - 1)) :=
      hprod_sub _ _ hsub fun p hp =>
        (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from
          (Finset.mem_filter.mp hp).1)).2.two_le
    have h2 := prod_Ioc_primes_div_pred_le (by linarith : (2 : ℝ) ≤ Y0) hY0Y1
    have hlogY0_ge : 250 ≤ Real.log Y0 := by rw [hlogY0_eq]; linarith
    have hratio : Real.log Y1 / Real.log Y0 ≤ 4 := by
      rw [hlogY1_eq, hlogY0_eq, div_le_iff₀ (by linarith)]
      nlinarith only [sq_nonneg α, hlogH_ge]
    have hexp2 : Real.exp (35 / Real.log Y0) ≤ 2 := by
      have h35 : 35 / Real.log Y0 ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hsq : (Real.exp (35 / Real.log Y0)) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]
        calc Real.exp (2 * (35 / Real.log Y0)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (35 / Real.log Y0)]
    have h3 : Real.log Y1 / Real.log Y0 * Real.exp (35 / Real.log Y0) ≤ 8 := by
      have := mul_le_mul hratio hexp2 (Real.exp_pos _).le (by norm_num)
      linarith
    exact (h1.trans h2).trans h3
  have hterm2 : C2 * (16 / Y) ≤ δ := by
    have h1 : (Real.log (H : ℝ) / (2 * Real.log Y)) * (16 / Y) = 800 / Real.log Y := by
      dsimp only [Y]
      field_simp [show Real.log (H : ℝ) ≠ 0 by linarith, show Real.log Y ≠ 0 by linarith]
      ring
    have h2 : 800 / Real.log Y ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ_pos).mp hlogY_ge_δ
      linarith
    exact (mul_le_mul_of_nonneg_right hC2_le (by positivity)).trans (by linarith)
  have hterm3 : C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)) ≤ δ := by
    set K1 : ℝ := 16 * (2 * Real.exp (35 / Real.log 2) / Real.log 2) * 8
    have hK1_pos : 0 < K1 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
    have hC2_nn : 0 ≤ C2 := Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)).2.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hC3_nn : 0 ≤ C3 := Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)).2.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hC123 : C1 * C2 * C3 ≤ (K1 / 16) * (Real.log (H : ℝ)) ^ 2 := by
      have hlogY_le_H : Real.log Y ≤ Real.log (H : ℝ) :=
        Real.log_le_log (by linarith)
          (by dsimp only [Y]; linarith [Real.log_le_sub_one_of_pos hH_pos])
      have hC2_le' : C2 ≤ Real.log (H : ℝ) := by
        refine hC2_le.trans ?_
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hlogH_ge, hlogY_ge]
      have hC1_le' : C1 ≤ (2 * Real.exp (35 / Real.log 2) / Real.log 2) * Real.log (H : ℝ) :=
        hC1_le.trans (mul_le_mul_of_nonneg_left hlogY_le_H (by
          have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity))
      have h12 := mul_le_mul hC1_le' hC2_le' hC2_nn (by
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)
      have h123 := mul_le_mul h12 hC3_le hC3_nn (by
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)
      dsimp only [K1]; linarith
    have hY0_le : 8 / Y0 ≤ 8 / (H : ℝ) ^ (α ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hH_pos _)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hα_pos, hα_le])
    have hY1_eq : 4 * Y1 / (H : ℝ) = 4 / (H : ℝ) ^ (α ^ 2) := by
      dsimp only [Y1]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hH_pos.le,
        mul_assoc, ← Real.rpow_add hH_pos]
      congr 2; ring
    have hsum_le : 8 / Y0 + 4 * Y1 / (H : ℝ) ≤ 12 / (H : ℝ) ^ (α ^ 2) := by
      rw [hY1_eq, show (12 : ℝ) / (H : ℝ) ^ (α ^ 2) =
        8 / (H : ℝ) ^ (α ^ 2) + 4 / (H : ℝ) ^ (α ^ 2) by ring]
      linarith
    calc C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ))
        ≤ ((K1 / 16) * (Real.log (H : ℝ)) ^ 2) * (12 / (H : ℝ) ^ (α ^ 2)) :=
          mul_le_mul hC123 hsum_le (by positivity) (by positivity)
      _ = (3 / 4 : ℝ) * K1 * ((Real.log (H : ℝ)) ^ 2 / (H : ℝ) ^ (α ^ 2)) := by ring
      _ ≤ (3 / 4 : ℝ) * K1 * (δ / (10 * K1)) :=
          mul_le_mul_of_nonneg_left hpow_small.le (by positivity)
      _ = (3 / 40 : ℝ) * δ := by field_simp [hK1_pos.ne']; ring
      _ ≤ δ := by linarith
  exact ⟨hterm2, hterm3⟩

/-- Asymptotic local mean bound for `V_k(z)` averaged over shifts `j - i` (`0 ≤ i, j < H`). -/
lemma local_mean_Vk (L : ℕ) (hL : 20 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let z : ℝ := (X : ℝ) ^ α
      let H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
      (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, Vk z ((j : ℤ) - (i : ℤ)) ≤
        (1 + 4 * α ^ 2 + ε) * (Vz z) ^ 2 := by
  classical
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 1000 := by
    have h1 : α ≤ ((2 : ℝ)⁻¹) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have h2 : ((2 : ℝ)⁻¹) ^ 20 ≤ (1 / 1000 : ℝ) := by norm_num
    linarith
  have hη_pos : 0 < α * (1 - α ^ 2) := mul_pos hα_pos (by nlinarith)
  set δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_ε : δ ≤ ε / 10 := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 / 10 := min_le_right _ _
  have ht_H_rpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (α * (1 - α ^ 2))) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have ht_H : Tendsto (fun X : ℕ => (⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ)) atTop atTop := by
    rw [tendsto_atTop] at ht_H_rpow ⊢
    intro b
    filter_upwards [ht_H_rpow (b + 1)] with X hX
    have := Nat.lt_floor_add_one ((X : ℝ) ^ (α * (1 - α ^ 2)))
    linarith
  have ht_logH : Tendsto (fun X : ℕ => Real.log (⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_H
  have ht_loglogH : Tendsto (fun X : ℕ =>
      Real.log ((1 / 100 : ℝ) * Real.log (⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ((Tendsto.const_mul_atTop (by norm_num) ht_logH))
  have ht_logH_sq_div : Tendsto (fun X : ℕ =>
      (Real.log (⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ)) ^ 2 /
        (⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ) ^ (α ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t ^ (α ^ 2 / 2)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < α ^ 2 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ => (Real.log t / t ^ (α ^ 2 / 2)) ^ 2) atTop (nhds 0) := by
      simpa using h1.pow 2
    refine (h2.comp ht_H).congr' ?_
    filter_upwards [(tendsto_atTop.mp ht_H) 1] with X hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊ : ℝ) ^ (α ^ 2 / 2)) 2,
      ← Real.rpow_mul (by linarith)]
    congr 2; ring
  have hK1_pos : (0 : ℝ) < 16 * (2 * Real.exp (35 / Real.log 2) / Real.log 2) * 8 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  set K1 : ℝ := 16 * (2 * Real.exp (35 / Real.log 2) / Real.log 2) * 8
  filter_upwards [(tendsto_atTop.mp ht_H) (Real.exp 1000),
    (tendsto_atTop.mp ht_loglogH) (max 100 (1000 / δ)),
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_logH_sq_div)
      (δ / (10 * K1)) (by positivity)),
    eventually_ge_atTop 4] with X hH_big hllH_big hpow_small hX4
  intro α' z H
  change (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
    Vk z ((j : ℤ) - (i : ℤ)) ≤ (1 + 4 * α ^ 2 + ε) * (Vz z) ^ 2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpow_small
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) := Nat.floor_le (by positivity)
  have hH_half : (1 / 2 : ℝ) * (X : ℝ) ^ (α * (1 - α ^ 2)) ≤ (H : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (α * (1 - α ^ 2)))
    have h10 : (10 : ℝ) ≤ (H : ℝ) := by
      have : (10 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      linarith
    linarith
  have hsetup := local_mean_range_setup hX4 hα_pos hα_le hδ_pos rfl hH_le hH_big hllH_big
  rcases hsetup with ⟨hY_ge4, hYY0, hY0Y1, hY1z, hH1, hMq, hM_div_H⟩
  have hCfac := local_mean_C_factors (z := z) hα_pos hα_le hδ_pos hH_big hllH_big hpow_small
    hYY0 hY0Y1
  rcases hCfac with ⟨hterm2, hterm3⟩
  have hC4_le :=
    local_mean_C4_bound hX4 hα_pos hα_le hδ_pos hδ_le_1 rfl hH_le hH_half hH_big hllH_big
  have hdecomp := local_mean_Vk_decomp hY_ge4 hYY0 hY0Y1 hY1z hH1 hMq
  set Y : ℝ := (1 / 100 : ℝ) * Real.log (H : ℝ)
  set Y0 : ℝ := (H : ℝ) ^ (1 / 4 : ℝ)
  set Y1 : ℝ := (H : ℝ) ^ (1 - α ^ 2)
  set P := Nat.primesLE ⌊z⌋₊
  set P1 := Nat.primesLE ⌊Y⌋₊
  set P2 := P.filter fun p => ⌊Y⌋₊ < p ∧ p ≤ ⌊Y0⌋₊
  set P3 := P.filter fun p => ⌊Y0⌋₊ < p ∧ p ≤ ⌊Y1⌋₊
  set P4 := P.filter fun p => ⌊Y1⌋₊ < p
  set C1 := ∏ p ∈ P1, ((p : ℝ) / ((p : ℝ) - 1))
  set C2 := ∏ p ∈ P2, ((p : ℝ) / ((p : ℝ) - 1))
  set C3 := ∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1))
  set C4 := ∏ p ∈ P4, ((p : ℝ) / ((p : ℝ) - 1))
  set M : ℕ := ∏ p ∈ P1, p ^ 2
  have hinner : (1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) +
      C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)) ≤ 1 + 3 * δ := by linarith
  have hinner_nn : 0 ≤ (1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) +
      C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)) := by
    have hnn1 : 0 ≤ C1 := Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp)).2.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hnn2 : 0 ≤ C2 := Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)).2.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ C3 := Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp
          (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hp).1)).2.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hY0_nn : 0 ≤ Y0 := by positivity
    have hY1_nn : 0 ≤ Y1 := by positivity
    positivity
  have hprod_fin : C4 * ((1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) +
      C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ))) ≤ 1 + 4 * α ^ 2 + ε := by
    have h1 := mul_le_mul hC4_le hinner hinner_nn (by positivity)
    have h2 : (1 + 4 * α ^ 2 + δ) * (1 + 3 * δ) ≤ 1 + 4 * α ^ 2 + ε := by
      have hα2_le : 4 * α ^ 2 ≤ 1 := by nlinarith
      nlinarith [hδ_pos, hδ_le_ε, hδ_le_1]
    exact h1.trans h2
  calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, Vk z ((j : ℤ) - (i : ℤ))
      ≤ (Vz z) ^ 2 * C4 * ((1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) +
          C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ))) := hdecomp
    _ = (Vz z) ^ 2 * (C4 * ((1 + (M : ℝ) / (H : ℝ)) + C2 * (16 / Y) +
          C1 * C2 * C3 * (8 / Y0 + 4 * Y1 / (H : ℝ)))) := by ring
    _ ≤ (Vz z) ^ 2 * (1 + 4 * α ^ 2 + ε) := mul_le_mul_of_nonneg_left hprod_fin (sq_nonneg _)
    _ = (1 + 4 * α ^ 2 + ε) * (Vz z) ^ 2 := mul_comm _ _

/-- Second moment of `B(n)` (Proposition 3.1, part 2). -/
lemma second_moment_B (L : ℕ) (hL : 20 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let z : ℝ := (X : ℝ) ^ α
      let H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
      ∑ n ∈ I, (Bavg z H n) ^ 2 ≤ (1 + 25000 * α ^ 2 + ε) * (X : ℝ) * (Vz z) ^ 2 := by
  classical
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 1000 := by
    have h1 : α ≤ ((2 : ℝ)⁻¹) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have h2 : ((2 : ℝ)⁻¹) ^ 20 ≤ (1 / 1000 : ℝ) := by norm_num
    linarith
  have hη_pos : 0 < α * (1 - α ^ 2) := mul_pos hα_pos (by nlinarith)
  have ht_H : Tendsto (fun X : ℕ => (X : ℝ) ^ (α * (1 - α ^ 2))) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have ht_z : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have ht_err : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (2 / 5 : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 5 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 5 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa using h1.pow 2
    refine (h2.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 5 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  filter_upwards [two_position_selberg L hL,
    local_mean_Vk L hL (show 0 < ε / 4 by positivity),
    (tendsto_atTop.mp ht_H) 2, (tendsto_atTop.mp ht_z) 2,
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_err)
      ((ε / 4) * Real.exp (-200)) (by positivity)),
    eventually_ge_atTop 4] with X hsel hloc hH2 hz2 herr hX4
  intro I α' z H
  change ∑ n ∈ I, (Bavg z H n) ^ 2 ≤ (1 + 25000 * α ^ 2 + ε) * (X : ℝ) * (Vz z) ^ 2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hexpand : ∑ n ∈ I, (Bavg z H n) ^ 2 =
      (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        ∑ m ∈ Finset.Ico ((X : ℤ) + 1 + (i : ℤ)) ((X : ℤ) + 1 + (i : ℤ) + (X : ℤ)),
          Sz z m * Sz z (m + ((j : ℤ) - (i : ℤ))) := by
    have hpt : ∀ n : ℤ, (Bavg z H n) ^ 2 =
        (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          Sz z (n + (i : ℤ)) * Sz z (n + (j : ℤ)) := by
      intro n
      unfold Bavg
      rw [mul_pow, sq (∑ _ ∈ _, _), Finset.sum_mul_sum]
      ring
    rw [Finset.sum_congr rfl fun n _ => hpt n, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_bij (fun n _ => n + (i : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [I, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
    · intro n1 _ n2 _ h; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨m - (i : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro n _; congr 2; ring
  have hsel_sum : ∑ n ∈ I, (Bavg z H n) ^ 2 ≤
      (1 + 20000 * α ^ 2) * (X : ℝ) *
        ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          Vk z ((j : ℤ) - (i : ℤ))) + (X : ℝ) ^ (3 / 5 : ℝ) := by
    rw [hexpand]
    calc (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ∑ m ∈ Finset.Ico ((X : ℤ) + 1 + (i : ℤ)) ((X : ℤ) + 1 + (i : ℤ) + (X : ℤ)),
              Sz z m * Sz z (m + ((j : ℤ) - (i : ℤ)))
        ≤ (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ((1 + 20000 * α ^ 2) * (X : ℝ) * Vk z ((j : ℤ) - (i : ℤ)) +
              (X : ℝ) ^ (3 / 5 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            hsel ((X : ℤ) + 1 + (i : ℤ)) ((j : ℤ) - (i : ℤ))
      _ = (1 + 20000 * α ^ 2) * (X : ℝ) *
            ((1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              Vk z ((j : ℤ) - (i : ℤ))) + (X : ℝ) ^ (3 / 5 : ℝ) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          field_simp [hHR_pos.ne']
  have herr_le : (X : ℝ) ^ (3 / 5 : ℝ) ≤ (ε / 4) * (X : ℝ) * (Vz z) ^ 2 := by
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hVz_ge : Real.exp (-100) / Real.log (X : ℝ) ≤ Vz z := by
      have h1 := prod_primesLE_one_sub_ge hz2
      have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by
        dsimp only [z]; rw [Real.log_rpow hXpos]
        have : α ≤ 1 := by linarith
        nlinarith [Real.log_nonneg hX1]
      have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hlogz_pos hlogz_le).trans h1
    have hVz2_ge : Real.exp (-200) / (Real.log (X : ℝ)) ^ 2 ≤ (Vz z) ^ 2 := by
      have h1 : (Real.exp (-100) / Real.log (X : ℝ)) ^ 2 ≤ (Vz z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hVz_ge 2
      have h2 : (Real.exp (-100) / Real.log (X : ℝ)) ^ 2 =
          Real.exp (-200) / (Real.log (X : ℝ)) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]; norm_num
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr
    have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (ε / 4) * Real.exp (-200) * (X : ℝ) ^ (2 / 5 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mp herr.le
    have hXsplit : (X : ℝ) ^ (3 / 5 : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (X : ℝ) ^ (3 / 5 : ℝ) ≤
        (ε / 4) * (X : ℝ) * (Real.exp (-200) / (Real.log (X : ℝ)) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogX_pos 2)]
      calc (X : ℝ) ^ (3 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2
          ≤ (X : ℝ) ^ (3 / 5 : ℝ) * ((ε / 4) * Real.exp (-200) * (X : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
        _ = (ε / 4) * ((X : ℝ) ^ (3 / 5 : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ)) * Real.exp (-200) := by ring
        _ = (ε / 4) * (X : ℝ) * Real.exp (-200) := by rw [hXsplit]
    exact h2.trans (mul_le_mul_of_nonneg_left hVz2_ge (by positivity))
  have hmain_mul : (1 + 20000 * α ^ 2) * (1 + 4 * α ^ 2 + ε / 4) + ε / 4 ≤
      1 + 25000 * α ^ 2 + ε := by
    have h20k : 20000 * α ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg α]
  have hloc' : (1 / (H : ℝ) ^ 2) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      Vk z ((j : ℤ) - (i : ℤ)) ≤ (1 + 4 * α ^ 2 + ε / 4) * (Vz z) ^ 2 := hloc
  have h1 := mul_le_mul_of_nonneg_left hloc'
    (show 0 ≤ (1 + 20000 * α ^ 2) * (X : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hmain_mul
    (show 0 ≤ (X : ℝ) * (Vz z) ^ 2 by positivity)
  have hrearr : (1 + 20000 * α ^ 2) * (X : ℝ) * ((1 + 4 * α ^ 2 + ε / 4) * (Vz z) ^ 2) =
      (1 + 20000 * α ^ 2) * (1 + 4 * α ^ 2 + ε / 4) * ((X : ℝ) * (Vz z) ^ 2) := by ring
  linarith

/- ### Part 5: Stability of Large-Prime Avoidance and Infinitely Many Exceptions -/

/-- Lemma 4.1: Most centers `n ∈ U0` have the entire window `[n, n + H)` avoiding all
primes `q ∈ Qall` (`X^α < q ≤ 2 √X`). -/
lemma stable_centers (L : ℕ) (hL : 20 ≤ L) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
      let Qall := (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
        (fun p : ℕ => (X : ℝ) ^ α < (p : ℝ))
      let Ustar := I.filter fun n =>
        n + (H : ℤ) ≤ 2 * (X : ℤ) ∧
        ∀ j ∈ Finset.range H, ∀ q ∈ Qall, Ap q (n + (j : ℤ)) = 0
      ((1 / 2 : ℝ) * (7 / 25 : ℝ) ^ L) * (X : ℝ) ≤ (Ustar.card : ℝ) := by
  classical
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 1000 := by
    have h1 : α ≤ ((2 : ℝ)⁻¹) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have h2 : ((2 : ℝ)⁻¹) ^ 20 ≤ (1 / 1000 : ℝ) := by norm_num
    linarith
  have hη_pos : 0 < α * (1 - α ^ 2) := mul_pos hα_pos (by nlinarith)
  have hα3_pos : 0 < α ^ 3 := pow_pos hα_pos 3
  have ht_H : Tendsto (fun X : ℕ => (X : ℝ) ^ (α * (1 - α ^ 2))) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have ht_z : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have ht_neg : Tendsto (fun X : ℕ => (X : ℝ) ^ (-α ^ 3)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα3_pos).comp tendsto_natCast_atTop_atTop
  set ρ : ℝ := (1 / 2 : ℝ) * (7 / 25 : ℝ) ^ L
  have hρ_pos : 0 < ρ := by positivity
  filter_upwards [large_prime_avoidance L (by omega),
    (tendsto_atTop.mp ht_H) 2, (tendsto_atTop.mp ht_z) 2,
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_neg) (ρ / 5) (by positivity)),
    eventually_ge_atTop 4] with X hU0 hH2 hz2 hneg hX4
  intro I α' H Qall Ustar
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) := Nat.floor_le (by positivity)
  set U0 := I.filter fun n => ∀ q ∈ Qall, Ap q n = 0
  have hU0_card : 2 * ρ * (X : ℝ) ≤ (U0.card : ℝ) := by
    have hsum : (∑ n ∈ I, if ∀ q ∈ Qall, Ap q n = 0 then (1 : ℝ) else 0) = (U0.card : ℝ) := by
      rw [← Finset.sum_filter]; simp [U0]
    rw [← hsum]
    have h2ρ : 2 * ρ = (7 / 25 : ℝ) ^ L := by dsimp only [ρ]; ring
    rw [h2ρ]; exact hU0
  have hsub : Ustar ⊆ U0 := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun q hq => by simpa using hn.2.2 0 (Finset.mem_range.mpr hH1) q hq⟩
  set B_bdry := I.filter fun n => 2 * (X : ℤ) - (H : ℤ) < n
  set B_hit : ℕ → Finset ℤ := fun q =>
    I.filter fun n => (q : ℤ) ^ 2 - (H : ℤ) ≤ n % ((q : ℤ) ^ 2)
  have hdiff_sub : U0 \ Ustar ⊆ B_bdry ∪ Qall.biUnion B_hit := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    have hnI : n ∈ I := (Finset.mem_filter.mp hn.1).1
    have hn0 : ∀ q ∈ Qall, Ap q n = 0 := (Finset.mem_filter.mp hn.1).2
    rw [Finset.mem_union]
    by_cases hbd : n + (H : ℤ) ≤ 2 * (X : ℤ)
    · right
      have hnot_all : ¬ ∀ j ∈ Finset.range H, ∀ q ∈ Qall, Ap q (n + (j : ℤ)) = 0 := by
        intro hall
        exact hn.2 (Finset.mem_filter.mpr ⟨hnI, hbd, hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨j, hj, q, hq, hne⟩
      rw [Finset.mem_biUnion]
      refine ⟨q, hq, Finset.mem_filter.mpr ⟨hnI, ?_⟩⟩
      have hj_lt : j < H := Finset.mem_range.mp hj
      have hq_gt_z : (X : ℝ) ^ α < (q : ℝ) := (Finset.mem_filter.mp hq).2
      have hH_lt_q : (H : ℝ) < (q : ℝ) := by
        have h1 : (X : ℝ) ^ (α * (1 - α ^ 2)) ≤ (X : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
        linarith
      have hq_pos : 0 < q := by
        have : (0 : ℝ) < (q : ℝ) := by linarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
        exact_mod_cast this
      have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
      have hH_lt_q2 : (H : ℤ) < (q : ℤ) ^ 2 := by
        have hHq : H < q := by exact_mod_cast hH_lt_q
        have hqq : q ≤ q ^ 2 := by nlinarith
        exact_mod_cast lt_of_lt_of_le hHq hqq
      have hAp0 : Ap q n = 0 := hn0 q hq
      have hr_ge_q : (q : ℤ) ≤ n % ((q : ℤ) ^ 2) := by
        unfold Ap at hAp0
        by_contra hlt; push Not at hlt; rw [if_pos hlt] at hAp0; norm_num at hAp0
      have hrj_lt_q : (n + (j : ℤ)) % ((q : ℤ) ^ 2) < (q : ℤ) := by
        unfold Ap at hne
        by_contra hge; rw [if_neg hge] at hne; exact hne rfl
      have hr_nn : 0 ≤ n % ((q : ℤ) ^ 2) := Int.emod_nonneg _ hq2_pos.ne'
      by_contra hsmall
      have hsum_lt : n % ((q : ℤ) ^ 2) + (j : ℤ) < (q : ℤ) ^ 2 := by omega
      have hmod_eq : (n + (j : ℤ)) % ((q : ℤ) ^ 2) = n % ((q : ℤ) ^ 2) + (j : ℤ) := by
        rw [Int.add_emod, Int.emod_eq_of_lt (by omega : 0 ≤ (j : ℤ)) (by omega),
          Int.emod_eq_of_lt (by omega) hsum_lt]
      omega
    · left
      exact Finset.mem_filter.mpr ⟨hnI, by omega⟩
  have hB_bdry_card : (B_bdry.card : ℝ) ≤ (H : ℝ) := by
    have hsub_bdry : B_bdry ⊆ Finset.Icc (2 * (X : ℤ) - (H : ℤ) + 1) (2 * (X : ℤ)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]; omega
    have hle := Finset.card_le_card hsub_bdry
    rw [Int.card_Icc] at hle
    have hcard : (2 * (X : ℤ) + 1 - (2 * (X : ℤ) - (H : ℤ) + 1)).toNat = H := by omega
    rw [hcard] at hle
    exact_mod_cast hle
  have hB_hit_card : ∀ q ∈ Qall,
      ((B_hit q).card : ℝ) ≤ (H : ℝ) * ((X : ℝ) / (q : ℝ) ^ 2 + 1) := by
    intro q hq
    have hq_gt_z : (X : ℝ) ^ α < (q : ℝ) := (Finset.mem_filter.mp hq).2
    have hH_lt_q : (H : ℝ) < (q : ℝ) := by
      have h1 : (X : ℝ) ^ (α * (1 - α ^ 2)) ≤ (X : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
      linarith
    have hq_ge1 : 1 ≤ q := by
      have : (1 : ℝ) < (q : ℝ) := by linarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1]
      exact_mod_cast this.le
    have hH_lt_q2 : H < q ^ 2 := by
      have hHq : H < q := by exact_mod_cast hH_lt_q
      have hqq : q ≤ q ^ 2 := by nlinarith
      omega
    have hI_eq : I = Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ)) := by
      ext n; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsub_hit : B_hit q ⊆ (Finset.Ico (q ^ 2 - H) (q ^ 2)).biUnion (fun r =>
        (Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
          (fun n => n % ((q ^ 2 : ℕ) : ℤ) = (r : ℤ))) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_biUnion]
      have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
      have hr_nn : 0 ≤ n % ((q : ℤ) ^ 2) := Int.emod_nonneg _ hq2_pos.ne'
      have hr_lt : n % ((q : ℤ) ^ 2) < (q : ℤ) ^ 2 := Int.emod_lt_of_pos _ hq2_pos
      have hq2_cast : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
      refine ⟨(n % ((q : ℤ) ^ 2)).toNat, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 : ((q ^ 2 - H : ℕ) : ℤ) ≤ ((n % ((q : ℤ) ^ 2)).toNat : ℤ) := by
          rw [Int.ofNat_sub hH_lt_q2.le, hq2_cast, Int.toNat_of_nonneg hr_nn]
          exact hn.2
        exact_mod_cast h1
      · have h1 : ((n % ((q : ℤ) ^ 2)).toNat : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by
          rw [hq2_cast, Int.toNat_of_nonneg hr_nn]; exact hr_lt
        exact_mod_cast h1
      · rw [Finset.mem_filter, ← hI_eq]
        refine ⟨hn.1, ?_⟩
        rw [hq2_cast, Int.toNat_of_nonneg hr_nn]
    have hcard_le : (B_hit q).card ≤ ∑ r ∈ Finset.Ico (q ^ 2 - H) (q ^ 2),
        ((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
          (fun n => n % ((q ^ 2 : ℕ) : ℤ) = (r : ℤ))).card :=
      (Finset.card_le_card hsub_hit).trans Finset.card_biUnion_le
    have hsum_le : ∑ r ∈ Finset.Ico (q ^ 2 - H) (q ^ 2),
        ((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
          (fun n => n % ((q ^ 2 : ℕ) : ℤ) = (r : ℤ))).card ≤ H * (X / q ^ 2 + 1) := by
      calc ∑ r ∈ Finset.Ico (q ^ 2 - H) (q ^ 2),
              ((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
                (fun n => n % ((q ^ 2 : ℕ) : ℤ) = (r : ℤ))).card
          ≤ ∑ _r ∈ Finset.Ico (q ^ 2 - H) (q ^ 2), (X / q ^ 2 + 1) := by
            apply Finset.sum_le_sum; intro r hr
            exact (card_Ico_mod_eq_bounds ((X : ℤ) + 1) X (q ^ 2) r
              (by nlinarith) (Finset.mem_Ico.mp hr).2).2
        _ = (Finset.Ico (q ^ 2 - H) (q ^ 2)).card * (X / q ^ 2 + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = H * (X / q ^ 2 + 1) := by rw [Nat.card_Ico]; congr 1; omega
    have hnat := hcard_le.trans hsum_le
    have hdiv_le : ((X / q ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (q ^ 2)
    have hcast : ((B_hit q).card : ℝ) ≤ (H : ℝ) * (((X / q ^ 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    nlinarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
  have hQall_inv : ∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 2 / (X : ℝ) ^ α := by
    set M0 : ℕ := ⌊(X : ℝ) ^ α⌋₊ + 1
    have hM0_ge2 : 2 ≤ M0 := by
      have : 1 ≤ ⌊(X : ℝ) ^ α⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hsubQ : Qall ⊆ Finset.Icc M0 ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hmem := Nat.mem_primesBelow.mp (show q ∈ Nat.primesBelow _ from hq.1)
      have hq_ge : M0 ≤ q := by
        have hfl : ⌊(X : ℝ) ^ α⌋₊ < q := (Nat.floor_lt (by positivity)).mpr hq.2
        omega
      exact Finset.mem_Icc.mpr ⟨hq_ge, Nat.lt_succ_iff.mp hmem.1⟩
    have h1 : ∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2) ≤
        ∑ q ∈ Finset.Icc M0 ⌊2 * Real.sqrt (X : ℝ)⌋₊, (1 : ℝ) / ((q : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun _ _ _ => by positivity
    have h2 := sum_Icc_inv_sq_le (N := ⌊2 * Real.sqrt (X : ℝ)⌋₊) hM0_ge2
    have hM0_sub : (M0 : ℝ) - 1 = (⌊(X : ℝ) ^ α⌋₊ : ℝ) := by dsimp only [M0]; push_cast; ring
    rw [hM0_sub] at h2
    have hfl_half : (1 / 2 : ℝ) * (X : ℝ) ^ α ≤ (⌊(X : ℝ) ^ α⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ α)
      linarith
    have h3 : 1 / (⌊(X : ℝ) ^ α⌋₊ : ℝ) ≤ 2 / (X : ℝ) ^ α := by
      rw [div_le_div_iff₀ (by linarith [Real.rpow_pos_of_pos hXpos α])
        (Real.rpow_pos_of_pos hXpos α)]
      linarith
    exact (h1.trans h2).trans h3
  have hQall_card : (Qall.card : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hsubQ : Qall ⊆ Finset.Icc 1 ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
      intro q hq
      have hmem := Nat.mem_primesBelow.mp
        (show q ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hq).1)
      exact Finset.mem_Icc.mpr ⟨hmem.2.one_le, Nat.lt_succ_iff.mp hmem.1⟩
    have hle : Qall.card ≤ ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
      have := Finset.card_le_card hsubQ
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have h1 : (Qall.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    rwa [Real.sqrt_eq_rpow] at h1
  have hdiff_le : ((U0 \ Ustar).card : ℝ) ≤ 5 * (X : ℝ) ^ (1 - α ^ 3) := by
    have hcard_union : (U0 \ Ustar).card ≤ B_bdry.card + ∑ q ∈ Qall, (B_hit q).card :=
      ((Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hcast : ((U0 \ Ustar).card : ℝ) ≤
        (B_bdry.card : ℝ) + ∑ q ∈ Qall, ((B_hit q).card : ℝ) := by
      exact_mod_cast hcard_union
    have hsum_hit : ∑ q ∈ Qall, ((B_hit q).card : ℝ) ≤
        (H : ℝ) * (X : ℝ) * (∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2)) + (H : ℝ) * (Qall.card : ℝ) := by
      calc ∑ q ∈ Qall, ((B_hit q).card : ℝ)
          ≤ ∑ q ∈ Qall, (H : ℝ) * ((X : ℝ) / (q : ℝ) ^ 2 + 1) :=
            Finset.sum_le_sum fun q hq => hB_hit_card q hq
        _ = (H : ℝ) * (X : ℝ) * (∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2)) +
              (H : ℝ) * (Qall.card : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum, one_mul, mul_one]
            ring
    have hterm1 : (H : ℝ) * (X : ℝ) * (∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
        2 * (X : ℝ) ^ (1 - α ^ 3) := by
      calc (H : ℝ) * (X : ℝ) * (∑ q ∈ Qall, (1 : ℝ) / ((q : ℝ) ^ 2))
          ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) * (X : ℝ) * (2 / (X : ℝ) ^ α) := by
            have h1 := mul_le_mul_of_nonneg_right hH_le_rpow hXpos.le
            exact mul_le_mul h1 hQall_inv
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * ((X : ℝ) ^ (α * (1 - α ^ 2)) * (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-α)) := by
            rw [Real.rpow_one, Real.rpow_neg hXpos.le, div_eq_mul_inv]; ring
        _ = 2 * (X : ℝ) ^ (1 - α ^ 3) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; ring
    have hterm2 : (H : ℝ) * (Qall.card : ℝ) ≤ 2 * (X : ℝ) ^ (1 - α ^ 3) := by
      calc (H : ℝ) * (Qall.card : ℝ)
          ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hH_le_rpow hQall_card (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (X : ℝ) ^ (α * (1 - α ^ 2) + 1 / 2) := by
            rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add hXpos]
        _ ≤ 2 * (X : ℝ) ^ (1 - α ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
    have hterm0 : (H : ℝ) ≤ (X : ℝ) ^ (1 - α ^ 3) :=
      hH_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith))
    linarith
  have h5_le : 5 * (X : ℝ) ^ (1 - α ^ 3) ≤ ρ * (X : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hneg
    have hsplit : (X : ℝ) ^ (1 - α ^ 3) = (X : ℝ) ^ (-α ^ 3) * (X : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one, mul_comm]
    rw [hsplit]
    nlinarith
  have hcard_eq : (U0.card : ℝ) = (Ustar.card : ℝ) + ((U0 \ Ustar).card : ℝ) := by
    have hnat : U0.card = (U0 \ Ustar).card + Ustar.card :=
      (Finset.card_sdiff_add_card_eq_card hsub).symm
    have hcast : (U0.card : ℝ) = ((U0 \ Ustar).card : ℝ) + (Ustar.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  linarith

/-- Abstract Cauchy–Schwarz extraction: if `f : ℤ → ℝ` has tight first and second moments on `I`
and `Ustar ⊆ I` has density at least `ρ`, then some `n ∈ Ustar` satisfies `0 < f n`. -/
lemma exists_in_Ustar_of_moments {I Ustar : Finset ℤ} {f : ℤ → ℝ} {X : ℕ} {V ρ : ℝ}
    (hsub : Ustar ⊆ I) (hIcard : I.card = X) (hXpos : (0 : ℝ) < (X : ℝ)) (hVpos : 0 < V)
    (hρ_pos : 0 < ρ)
    (h1 : (1 - ρ / 16) * (X : ℝ) * V ≤ ∑ n ∈ I, f n)
    (h2 : ∑ n ∈ I, (f n) ^ 2 ≤ (1 + ρ / 16) * (X : ℝ) * V ^ 2)
    (hU : ρ * (X : ℝ) ≤ (Ustar.card : ℝ)) :
    ∃ n ∈ Ustar, 0 < f n := by
  have hsum_pos : 0 < ∑ n ∈ Ustar, f n := by
    by_contra hle
    push Not at hle
    have hsplit := Finset.sum_sdiff hsub (f := f)
    have hsum_comp : (1 - ρ / 16) * (X : ℝ) * V ≤ ∑ n ∈ I \ Ustar, f n := by linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (I \ Ustar) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_comp : ((I \ Ustar).card : ℝ) ≤ (1 - ρ) * (X : ℝ) := by
      have hnat : (I \ Ustar).card + Ustar.card = X := by
        rw [Finset.card_sdiff_add_card_eq_card hsub, hIcard]
      have hcast : ((I \ Ustar).card : ℝ) + (Ustar.card : ℝ) = (X : ℝ) := by exact_mod_cast hnat
      linarith
    have hsq_comp : ∑ n ∈ I \ Ustar, (f n) ^ 2 ≤ (1 + ρ / 16) * (X : ℝ) * V ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _).trans h2
    have hlhs_sq : ((1 - ρ / 16) * (X : ℝ) * V) ^ 2 ≤ (∑ n ∈ I \ Ustar, f n) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith [mul_pos hXpos hVpos]) hsum_comp 2
    have hrhs_le : ((I \ Ustar).card : ℝ) * ∑ n ∈ I \ Ustar, (f n) ^ 2 ≤
        ((1 - ρ) * (X : ℝ)) * ((1 + ρ / 16) * (X : ℝ) * V ^ 2) :=
      mul_le_mul hcard_comp hsq_comp (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by nlinarith)
    have hchain : ((1 - ρ / 16) * (X : ℝ) * V) ^ 2 ≤
        ((1 - ρ) * (X : ℝ)) * ((1 + ρ / 16) * (X : ℝ) * V ^ 2) :=
      (hlhs_sq.trans hcs).trans hrhs_le
    have hgap : 0 < ((1 - ρ / 16) ^ 2 - (1 - ρ) * (1 + ρ / 16)) * ((X : ℝ) * V) ^ 2 := by
      have hpos1 : 0 < (1 - ρ / 16) ^ 2 - (1 - ρ) * (1 + ρ / 16) := by nlinarith
      exact mul_pos hpos1 (pow_pos (mul_pos hXpos hVpos) 2)
    nlinarith
  by_contra hno
  push Not at hno
  exact absurd (Finset.sum_nonpos hno) (not_le.mpr hsum_pos)

/-- Main existential theorem: for every `N : ℕ`, there exists `m > N` that avoids all prime-square
windows `m % p^2 < p` with `p^2 ≤ m`. -/
lemma exists_exceptional_gt (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ∀ p : ℕ, p.Prime → p ^ 2 ≤ m → p ≤ m % p ^ 2 := by
  classical
  have ht_ratio : Tendsto (fun L : ℕ => (25 / 28 : ℝ) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hL_ev : ∀ᶠ L : ℕ in atTop,
      20 ≤ L ∧ 25000 * (((2 : ℝ)⁻¹) ^ L) ^ 2 ≤ ((1 / 2 : ℝ) * (7 / 25 : ℝ) ^ L) / 32 := by
    filter_upwards [eventually_ge_atTop 20,
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_ratio)
        (1 / (64 * 25000 : ℝ)) (by positivity))] with L hL20 hrat
    refine ⟨hL20, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrat
    have hpow : (((2 : ℝ)⁻¹) ^ L) ^ 2 = (25 / 28 : ℝ) ^ L * (7 / 25 : ℝ) ^ L := by
      rw [← pow_mul, mul_comm L 2, pow_mul, ← mul_pow]
      congr 1; norm_num
    rw [hpow]
    have h7 : (0 : ℝ) < (7 / 25 : ℝ) ^ L := by positivity
    nlinarith
  obtain ⟨L, hL, hL_bound⟩ := hL_ev.exists
  set α : ℝ := ((2 : ℝ)⁻¹) ^ L
  set ρ : ℝ := (1 / 2 : ℝ) * (7 / 25 : ℝ) ^ L
  set ε : ℝ := ρ / 32
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 1000 := by
    have h1 : α ≤ ((2 : ℝ)⁻¹) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have h2 : ((2 : ℝ)⁻¹) ^ 20 ≤ (1 / 1000 : ℝ) := by norm_num
    linarith
  have hρ_pos : 0 < ρ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hη_pos : 0 < α * (1 - α ^ 2) := mul_pos hα_pos (by nlinarith)
  have ht_H : Tendsto (fun X : ℕ => (X : ℝ) ^ (α * (1 - α ^ 2))) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hX_ev : ∀ᶠ X : ℕ in atTop,
      (let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
       let z : ℝ := (X : ℝ) ^ α
       let H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
       let Qall := (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
         (fun p : ℕ => (X : ℝ) ^ α < (p : ℝ))
       let Ustar := I.filter fun n =>
         n + (H : ℤ) ≤ 2 * (X : ℤ) ∧
         ∀ j ∈ Finset.range H, ∀ q ∈ Qall, Ap q (n + (j : ℤ)) = 0
       (1 - α ^ 2 - ε) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Bavg z H n ∧
       ∑ n ∈ I, (Bavg z H n) ^ 2 ≤ (1 + 25000 * α ^ 2 + ε) * (X : ℝ) * (Vz z) ^ 2 ∧
       ρ * (X : ℝ) ≤ (Ustar.card : ℝ) ∧
       2 ≤ (X : ℝ) ^ (α * (1 - α ^ 2)) ∧
       max (N + 1) 4 ≤ X) := by
    filter_upwards [first_moment_B L hL hε_pos, second_moment_B L hL hε_pos,
      stable_centers L hL, (tendsto_atTop.mp ht_H) 2,
      eventually_ge_atTop (max (N + 1) 4)] with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X, h1m, h2m, hUstar_card, hH2, hX_big⟩ := hX_ev.exists
  set I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
  set z : ℝ := (X : ℝ) ^ α
  set H : ℕ := ⌊(X : ℝ) ^ (α * (1 - α ^ 2))⌋₊
  set Qall := (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
    (fun p : ℕ => z < (p : ℝ))
  set Ustar := I.filter fun n =>
    n + (H : ℤ) ≤ 2 * (X : ℤ) ∧
    ∀ j ∈ Finset.range H, ∀ q ∈ Qall, Ap q (n + (j : ℤ)) = 0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hVz_pos : 0 < Vz z := Vz_pos z
  have hα2_le_ε : 25000 * α ^ 2 ≤ ρ / 32 := hL_bound
  have h1_tight : (1 - ρ / 16) * (X : ℝ) * Vz z ≤ ∑ n ∈ I, Bavg z H n := by
    have hcoef : 1 - ρ / 16 ≤ 1 - α ^ 2 - ε := by
      dsimp only [ε]; nlinarith [sq_nonneg α]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hXpos.le) hVz_pos.le).trans h1m
  have h2_tight : ∑ n ∈ I, (Bavg z H n) ^ 2 ≤ (1 + ρ / 16) * (X : ℝ) * (Vz z) ^ 2 := by
    have hcoef : 1 + 25000 * α ^ 2 + ε ≤ 1 + ρ / 16 := by dsimp only [ε]; linarith
    exact h2m.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hXpos.le) (sq_nonneg _))
  have hIcard : I.card = X := by dsimp only [I]; rw [Int.card_Icc]; omega
  obtain ⟨n, hnU, hBn_pos⟩ := exists_in_Ustar_of_moments
    (Finset.filter_subset _ _) hIcard hXpos hVz_pos hρ_pos h1_tight h2_tight hUstar_card
  have hsum_j_pos : 0 < ∑ j ∈ Finset.range H, Sz z (n + (j : ℤ)) := by
    unfold Bavg at hBn_pos
    have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
    have hinv : 0 < (1 / (H : ℝ)) := by positivity
    nlinarith
  have hex_j : ∃ j ∈ Finset.range H, 0 < Sz z (n + (j : ℤ)) := by
    by_contra hno; push Not at hno
    exact absurd (Finset.sum_nonpos hno) (not_le.mpr hsum_j_pos)
  rcases hex_j with ⟨j, hjH, hSz_pos⟩
  have hn_mem := Finset.mem_filter.mp hnU
  have hnI := Finset.mem_Icc.mp hn_mem.1
  have hj_lt : j < H := Finset.mem_range.mp hjH
  have hnj_lo : (X : ℤ) + 1 ≤ n + (j : ℤ) := by omega
  have hnj_hi : n + (j : ℤ) ≤ 2 * (X : ℤ) := by omega
  set m : ℕ := (n + (j : ℤ)).toNat
  have hm_cast : (m : ℤ) = n + (j : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨m, by omega, ?_⟩
  intro p hp hp2
  have hAp0 : Ap p (n + (j : ℤ)) = 0 := by
    by_cases hpz : (p : ℝ) ≤ z
    · have hp_mem : p ∈ Nat.primesLE ⌊z⌋₊ :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hpz), hp⟩
      by_contra hne
      have hAp1 : Ap p (n + (j : ℤ)) = 1 := by
        unfold Ap at hne ⊢
        split_ifs at hne ⊢ with h
        · rfl
        · exact absurd rfl hne
      have hSz0 : Sz z (n + (j : ℤ)) = 0 := by
        unfold Sz
        exact Finset.prod_eq_zero hp_mem (by rw [hAp1, sub_self])
      linarith
    · push Not at hpz
      have hm_le : m ≤ 2 * X := by omega
      have hp_le_sqrt : (p : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
        have hsq : (p : ℝ) ^ 2 ≤ (2 * Real.sqrt (X : ℝ)) ^ 2 := by
          have h1 : (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hp2
          have h2 : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hm_le
          have h3 : (2 * Real.sqrt (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hXpos.le]; norm_num
          linarith
        nlinarith [Real.sqrt_nonneg (X : ℝ)]
      have hp_below : p ∈ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊ :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hp_le_sqrt), hp⟩
      have hpQ : p ∈ Qall := Finset.mem_filter.mpr ⟨hp_below, hpz⟩
      exact hn_mem.2.2 j hjH p hpQ
  unfold Ap at hAp0
  have hnot_lt : ¬ (n + (j : ℤ)) % ((p : ℤ) ^ 2) < (p : ℤ) := by
    intro hlt; rw [if_pos hlt] at hAp0; norm_num at hAp0
  rw [← hm_cast] at hnot_lt
  have hmod_cast : (m : ℤ) % ((p : ℤ) ^ 2) = ((m % p ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_emod m (p ^ 2)).symm
  rw [hmod_cast] at hnot_lt
  exact not_lt.mp (by exact_mod_cast hnot_lt)


end

end Erdos676.Helpers

namespace Erdos676

open Filter

private theorem representation_iff_mod (n : ℕ) :
    (∃ a p b : ℕ, p.Prime ∧ 1 ≤ a ∧ b < p ∧ n = a * p ^ 2 + b) ↔
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ n ∧ n % p ^ 2 < p := by
  constructor
  · rintro ⟨a, p, b, hp, ha, hb, rfl⟩
    refine ⟨p, hp, ?_, ?_⟩
    · nlinarith
    · have hb' : b < p ^ 2 := by
        have := hp.two_le
        nlinarith
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb'] using hb
  · rintro ⟨p, hp, hn, hr⟩
    refine ⟨n / p ^ 2, p, n % p ^ 2, hp, ?_, hr, ?_⟩
    · exact Nat.div_pos hn (pow_pos hp.pos _)
    · simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n (p ^ 2)).symm

/-- Disproof of Erdős Problem 676: infinitely many positive integers have no representation
of the form `a * p^2 + b` with `p` prime, `a ≥ 1`, and `b < p`. -/
theorem erdos_676_proof : ¬ ∀ᶠ n in atTop,
    ∃ a p b : ℕ, p.Prime ∧ 1 ≤ a ∧ b < p ∧ n = a * p ^ 2 + b := by
  rw [Filter.eventually_atTop]
  rintro ⟨N, hN⟩
  obtain ⟨m, hmN, hm_avoid⟩ := Erdos676.Helpers.exists_exceptional_gt N
  have hrep := (representation_iff_mod m).mp (hN m hmN.le)
  rcases hrep with ⟨p, hp, hp2, hlt⟩
  exact absurd hlt (not_lt.mpr (hm_avoid p hp hp2))

end Erdos676
