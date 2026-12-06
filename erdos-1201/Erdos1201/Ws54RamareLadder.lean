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

public import Erdos1201.Defs
public import Erdos1201.Ws54Primes
public import Erdos1201.Ws54MVT
public import Erdos1201.Ws54Parseval
public import Erdos1201.Ws54CofactorSetup

/-!
# WS54 Ramaré Ladder, `T`/`U` Integral Split, and Top-Scale `U` Cardinality Bound

This module implements the Matomäki–Radziwiłł Ramaré decoupling ladder across the prime
scale intervals `(L.P j, L.Q j]` (`j : Fin L.J`), proves the `L²` splitting bound
`integral_T_and_U_split` separating the small-polynomial sets `T_set` from the top-scale
exceptional set `U_set`, and establishes the discrete mean-value cardinality bound
`exceptional_set_U_card_bound` for 1-well-spaced subsets of `U_set`.
-/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/- ### Section 1: Ramaré Slices, Prime Polynomials, and `T`/`U` Sets -/

/-- The logarithmic Ramaré slice index `⌊H_j * log q⌋₊` of `q` at scale `j`. -/
noncomputable def sliceIdx {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (q : ℕ) : ℕ :=
  ⌊(L.H j : ℝ) * Real.log (q : ℝ)⌋₊

/-- The finite range of slice indices covering `(L.P j, L.Q j]`. -/
noncomputable def sliceRange {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : Finset ℕ :=
  Finset.Icc ⌊(L.H j : ℝ) * Real.log (L.P j : ℝ)⌋₊ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊

/-- The lower endpoint `q_v = max(P_j, exp(v / H_j))` of slice `v` at scale `j`. -/
noncomputable def sliceEndpoint {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : ℝ :=
  max (L.P j : ℝ) (Real.exp ((v : ℝ) / (L.H j : ℝ)))

/-- The primes in `(L.P j, L.Q j]` belonging to Ramaré slice `v`. -/
noncomputable def primesInSlice {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Finset ℕ :=
  (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ sliceIdx L j q = v)

/-- The prime Dirichlet polynomial `Q_{j,v}(t) = ∑_{q ∈ primesInSlice L j v} q^{-1 - it}`. -/
noncomputable def Q_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ q ∈ primesInSlice L j v, ((1 / (q : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ))

/-- Smallness condition at scale `j`: every slice polynomial `Q_{j,v}(t)` satisfies
`‖Q_{j,v}(t)‖ ≤ q_v^{-α_j}`. -/
def IsSmallAtScale {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (t : ℝ) : Prop :=
  ∀ v ∈ sliceRange L j, ‖Q_poly L j v t‖ ≤ (sliceEndpoint L j v) ^ (-(L.α j))

/-- The set `T_j ⊆ [T₁, Tmax]` where `j` is the first scale at which `IsSmallAtScale` holds. -/
def T_set {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) (j : Fin L.J) : Set ℝ :=
  {t ∈ Set.Icc T₁ Tmax | IsSmallAtScale L j t ∧ ∀ i : Fin L.J, i < j → ¬ IsSmallAtScale L i t}

/-- The exceptional set `U ⊆ [T₁, Tmax]` where `IsSmallAtScale` fails at every scale `j`. -/
def U_set {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T₁ Tmax | ∀ j : Fin L.J, ¬ IsSmallAtScale L j t}

/- ### Elementary Slice Bounds -/

private lemma log_P_gt_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    1 < Real.log (L.P j : ℝ) := by
  have hP4 : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
  have hexp : Real.exp 1 < (L.P j : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hP4
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma log_Q_gt_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    1 < Real.log (L.Q j : ℝ) := by
  have hPQ : (L.P j : ℝ) < (L.Q j : ℝ) := by exact_mod_cast L.hPQ j
  have hPpos : (0 : ℝ) < (L.P j : ℝ) := by
    have := L.hP_ge j; positivity
  exact (log_P_gt_one L j).trans (Real.log_lt_log hPpos hPQ)

private lemma sliceRange_card_le {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    ((sliceRange L j).card : ℝ) ≤ L.sliceFactor j := by
  have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  have hlogQ_nn : 0 ≤ Real.log (L.Q j : ℝ) := by linarith [log_Q_gt_one L j]
  have hsub : sliceRange L j ⊆ Finset.Icc 0 ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ :=
    Finset.Icc_subset_Icc (Nat.zero_le _) le_rfl
  have hcard_nat : (sliceRange L j).card ≤ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    omega
  have hfl : (⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ : ℝ) ≤ (L.H j : ℝ) * Real.log (L.Q j : ℝ) :=
    Nat.floor_le (by positivity)
  have hcast : ((sliceRange L j).card : ℝ) ≤ (⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard_nat
  unfold ScaleLadder.sliceFactor
  nlinarith

private lemma sliceEndpoint_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) :
    (L.P j : ℝ) ≤ sliceEndpoint L j v ∧ sliceEndpoint L j v ≤ (L.Q j : ℝ) := by
  constructor
  · exact le_max_left _ _
  · refine max_le (by exact_mod_cast (L.hPQ j).le) ?_
    have hv_le : v ≤ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ := (Finset.mem_Icc.mp hv).2
    have hHpos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    have hlogQ_nn : 0 ≤ Real.log (L.Q j : ℝ) := by linarith [log_Q_gt_one L j]
    have hv_real : (v : ℝ) ≤ (L.H j : ℝ) * Real.log (L.Q j : ℝ) :=
      (Nat.cast_le.mpr hv_le).trans (Nat.floor_le (by positivity))
    have hdiv : (v : ℝ) / (L.H j : ℝ) ≤ Real.log (L.Q j : ℝ) := by
      rw [div_le_iff₀ hHpos]
      linarith
    have hQpos : (0 : ℝ) < (L.Q j : ℝ) := by
      exact_mod_cast (show 0 < L.Q j by have := L.hP_ge j; have := L.hPQ j; omega)
    calc
      Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ Real.exp (Real.log (L.Q j : ℝ)) :=
        Real.exp_le_exp.mpr hdiv
      _ = (L.Q j : ℝ) := Real.exp_log hQpos

private lemma sliceIdx_mem_sliceRange {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {q : ℕ} (hq : q ∈ Finset.Ioc (L.P j) (L.Q j)) :
    sliceIdx L j q ∈ sliceRange L j := by
  have hmem := Finset.mem_Ioc.mp hq
  have hPpos : (0 : ℝ) < (L.P j : ℝ) := by
    exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by have := L.hP_ge j; have := hmem.1; omega)
  have hHnn : (0 : ℝ) ≤ (L.H j : ℝ) := Nat.cast_nonneg _
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (Real.log_le_log hPpos (by exact_mod_cast hmem.1.le)) hHnn)
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (Real.log_le_log hqpos (by exact_mod_cast hmem.2)) hHnn)

private lemma primesInSlice_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {v q : ℕ} (hq : q ∈ primesInSlice L j v) :
    q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧
      sliceEndpoint L j v ≤ (q : ℝ) ∧
      (q : ℝ) < sliceEndpoint L j v * Real.exp (1 / (L.H j : ℝ)) := by
  simp only [primesInSlice, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨hPq, hqQ⟩, hprime, hv⟩ := hq
  have hHpos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hprime.pos
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  have hv_le : (v : ℝ) ≤ (L.H j : ℝ) * Real.log (q : ℝ) := by
    rw [← hv]
    exact Nat.floor_le (by positivity)
  have hv_lt : (L.H j : ℝ) * Real.log (q : ℝ) < (v : ℝ) + 1 := by
    rw [← hv]
    exact Nat.lt_floor_add_one _
  have hexp_le : Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ (q : ℝ) := by
    have hdiv : (v : ℝ) / (L.H j : ℝ) ≤ Real.log (q : ℝ) := by
      rw [div_le_iff₀ hHpos]; linarith
    calc
      Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ Real.exp (Real.log (q : ℝ)) := Real.exp_le_exp.mpr hdiv
      _ = (q : ℝ) := Real.exp_log hqpos
  have hq_lt_exp : (q : ℝ) < Real.exp ((v : ℝ) / (L.H j : ℝ)) * Real.exp (1 / (L.H j : ℝ)) := by
    have hdiv : Real.log (q : ℝ) < (v : ℝ) / (L.H j : ℝ) + 1 / (L.H j : ℝ) := by
      rw [← add_div, lt_div_iff₀ hHpos]
      linarith
    calc
      (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqpos).symm
      _ < Real.exp ((v : ℝ) / (L.H j : ℝ) + 1 / (L.H j : ℝ)) := Real.exp_lt_exp.mpr hdiv
      _ = Real.exp ((v : ℝ) / (L.H j : ℝ)) * Real.exp (1 / (L.H j : ℝ)) := Real.exp_add _ _
  refine ⟨hprime, hPq, hqQ, max_le (by exact_mod_cast hPq.le) hexp_le, ?_⟩
  exact hq_lt_exp.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma primesInSlice_biUnion {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    (sliceRange L j).biUnion (primesInSlice L j) =
      (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime := by
  ext q
  simp only [Finset.mem_biUnion, primesInSlice, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hIoc, hprime, _⟩
    exact ⟨hIoc, hprime⟩
  · rintro ⟨hIoc, hprime⟩
    exact ⟨sliceIdx L j q, sliceIdx_mem_sliceRange L j hIoc, hIoc, hprime, rfl⟩

private lemma primesInSlice_pairwiseDisjoint {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) :
    (sliceRange L j : Set ℕ).PairwiseDisjoint (primesInSlice L j) := by
  intro v₁ _ v₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q h1 h2
  simp only [primesInSlice, Finset.mem_filter] at h1 h2
  exact hne (h1.2.2.symm.trans h2.2.2)

private lemma sum_inv_primesInSlice_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) :
    ∑ q ∈ primesInSlice L j v, (1 : ℝ) / (q : ℝ) ≤ 1 := by
  let S := primesInSlice L j v
  let qv := sliceEndpoint L j v
  have hqv_ge4 : (4 : ℝ) ≤ qv := le_trans (by exact_mod_cast L.hP_ge j) (le_max_left _ _)
  have hexp_le : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    exact div_le_one_of_le₀ hH1 (by positivity)
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rcases lt_or_ge qv 8 with hlt8 | hge8
  · -- Small endpoint q_v < 8: all primes in S lie in {5, 7, 11, 13, 17, 19, 23}
    have hsub : S ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      intro q hq
      obtain ⟨hprime, hPq, _, _, hq_lt⟩ := primesInSlice_bounds L j hq
      have hq5 : 5 ≤ q := by have := L.hP_ge j; omega
      have hq_lt24 : (q : ℝ) < 24 := by
        calc
          (q : ℝ) < qv * Real.exp (1 / (L.H j : ℝ)) := hq_lt
          _ ≤ qv * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
          _ < 8 * 3 := mul_lt_mul hlt8 hexp1_lt3.le (Real.exp_pos 1) (by norm_num)
          _ = 24 := by norm_num
      have hq23 : q ≤ 23 := by
        have : q < 24 := by exact_mod_cast hq_lt24
        omega
      have : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
        have hmem : q ∈ Finset.Icc 5 23 := Finset.mem_Icc.mpr ⟨hq5, hq23⟩
        revert hprime
        fin_cases hmem <;> decide
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    calc
      ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 1 := by norm_num
  · -- Large endpoint q_v ≥ 8: primes > 4 are odd, so {q - 1, q} are pairwise disjoint
    let M : ℕ := ⌊qv⌋₊
    let N : ℕ := ⌊qv * Real.exp 1⌋₊
    have hM8 : 8 ≤ M := Nat.le_floor hge8
    have hM2_ge6 : 6 ≤ M - 2 := by omega
    rcases lt_or_ge N (M - 2) with hNM | hMN
    · -- S is empty
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq
        have hq_ge_M : M ≤ q := Nat.floor_le_of_le hqv_le
        have hq_le_N : q ≤ N := Nat.le_floor (hq_lt.le.trans
          (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
        omega
      change ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤ 1
      rw [hS_empty]
      simp
    · -- Map (q, true) ↦ q and (q, false) ↦ q - 1 into Finset.Ioc (M - 2) N
      have h2sum :
          2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤ ∑ n ∈ Finset.Ioc (M - 2) N, (1 : ℝ) / (n : ℝ) := by
        have hodd : ∀ q ∈ S, Odd q := by
          intro q hq
          obtain ⟨hprime, hPq, _, _, _⟩ := primesInSlice_bounds L j hq
          have hne2 : q ≠ 2 := by have := L.hP_ge j; omega
          exact hprime.odd_of_ne_two hne2
        have hpair_le :
            2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤
              ∑ q ∈ S, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) + (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨hprime, _, _, _, _⟩ := primesInSlice_bounds L j hq
          have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
            have := hprime.two_le; exact_mod_cast (show 0 < q - 1 by omega)
          have hle : (1 : ℝ) / (q : ℝ) ≤ (1 : ℝ) / ((q - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hqm1_pos (by exact_mod_cast Nat.sub_le q 1)
          linarith
        have hdisj : Disjoint S (S.image (fun q ↦ q - 1)) := by
          rw [Finset.disjoint_left]
          intro x hxS hxImg
          rcases Finset.mem_image.mp hxImg with ⟨y, hyS, rfl⟩
          have hxo := hodd (y - 1) hxS
          have hyo := hodd y hyS
          obtain ⟨k, hk⟩ := hyo
          have : Even (y - 1) := ⟨k, by omega⟩
          exact (Nat.not_even_iff_odd.mpr hxo) this
        have hinj : Set.InjOn (fun q : ℕ ↦ q - 1) (S : Set ℕ) := by
          intro x hx y hy hxy
          have hx2 := (primesInSlice_bounds L j hx).1.two_le
          have hy2 := (primesInSlice_bounds L j hy).1.two_le
          dsimp only at hxy
          omega
        have hsum_union :
            ∑ q ∈ S, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) + (1 : ℝ) / (q : ℝ)) =
              ∑ n ∈ S ∪ S.image (fun q ↦ q - 1), (1 : ℝ) / (n : ℝ) := by
          rw [Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h),
            Finset.sum_add_distrib, add_comm]
        have hsub : S ∪ S.image (fun q ↦ q - 1) ⊆ Finset.Ioc (M - 2) N := by
          intro n hn
          rcases Finset.mem_union.mp hn with h1 | h2
          · obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j h1
            have hn_ge_M : M ≤ n := Nat.floor_le_of_le hqv_le
            have hn_le_N : n ≤ N := Nat.le_floor (hq_lt.le.trans
              (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
            exact Finset.mem_Ioc.mpr ⟨by omega, hn_le_N⟩
          · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
            obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq
            have hq_ge_M : M ≤ q := Nat.floor_le_of_le hqv_le
            have hq_le_N : q ≤ N := Nat.le_floor (hq_lt.le.trans
              (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        calc
          2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
            ≤ ∑ n ∈ S ∪ S.image (fun q ↦ q - 1), (1 : ℝ) / (n : ℝ) := by
              rw [← hsum_union]; exact hpair_le
          _ ≤ ∑ n ∈ Finset.Ioc (M - 2) N, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hharm := harmonic_Ioc_le (M - 2) N (by omega) hMN
      have hM2_pos : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := by positivity
      have hM2_ge : (5 / 8 : ℝ) * qv ≤ ((M - 2 : ℕ) : ℝ) := by
        have hlt : qv < (M : ℝ) + 1 := Nat.lt_floor_add_one qv
        have hcast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      have hN_le : (N : ℝ) ≤ qv * Real.exp 1 := Nat.floor_le (by positivity)
      have hratio : (N : ℝ) / ((M - 2 : ℕ) : ℝ) ≤ (8 / 5 : ℝ) * Real.exp 1 := by
        calc
          (N : ℝ) / ((M - 2 : ℕ) : ℝ)
            ≤ (qv * Real.exp 1) / ((5 / 8 : ℝ) * qv) :=
              div_le_div₀ (by positivity) hN_le (by positivity) hM2_ge
          _ = (8 / 5 : ℝ) * Real.exp 1 := by field_simp [show qv ≠ 0 by linarith]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hlog_le : Real.log ((N : ℝ) / ((M - 2 : ℕ) : ℝ)) ≤ 8 / 5 := by
        calc
          Real.log ((N : ℝ) / ((M - 2 : ℕ) : ℝ))
            ≤ Real.log ((8 / 5 : ℝ) * Real.exp 1) :=
              Real.log_le_log (div_pos hN_pos hM2_pos) hratio
          _ = Real.log (8 / 5 : ℝ) + 1 := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
          _ ≤ ((8 / 5 : ℝ) - 1) + 1 := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 5 by norm_num)]
          _ = 8 / 5 := by ring
      have hinv_le : (1 : ℝ) / ((M - 2 : ℕ) : ℝ) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2_ge6)
      linarith

/- ### Section 2: Measurability, Partition, and Integral Split -/

private lemma continuous_Q_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Continuous (Q_poly L j v) := by
  unfold Q_poly
  refine continuous_finsetSum _ fun q _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma measurableSet_isSmallAtScale {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : MeasurableSet {t : ℝ | IsSmallAtScale L j t} := by
  have heq : {t : ℝ | IsSmallAtScale L j t} =
      ⋂ v ∈ sliceRange L j, {t : ℝ | ‖Q_poly L j v t‖ ≤ (sliceEndpoint L j v) ^ (-(L.α j))} := by
    ext t
    simp [IsSmallAtScale]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun v _ ↦ ?_
  exact (isClosed_le (continuous_Q_poly L j v).norm continuous_const).measurableSet

private lemma T_set_measurable {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) (j : Fin L.J) : MeasurableSet (T_set L T₁ Tmax j) := by
  have heq : T_set L T₁ Tmax j =
      (Set.Icc T₁ Tmax ∩ {t : ℝ | IsSmallAtScale L j t}) ∩
        ⋂ i ∈ Finset.univ.filter (fun i : Fin L.J ↦ i < j), {t : ℝ | IsSmallAtScale L i t}ᶜ := by
    ext t
    simp only [T_set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_compl_iff]
    tauto
  rw [heq]
  refine (measurableSet_Icc.inter (measurableSet_isSmallAtScale L j)).inter ?_
  exact Finset.measurableSet_biInter _ fun i _ ↦ (measurableSet_isSmallAtScale L i).compl

/-- Measurability of the top-scale exceptional set `U_set L T₁ Tmax`. -/
theorem U_set_measurable {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    MeasurableSet (U_set L T₁ Tmax) := by
  have heq : U_set L T₁ Tmax =
      Set.Icc T₁ Tmax ∩ ⋂ j : Fin L.J, {t : ℝ | IsSmallAtScale L j t}ᶜ := by
    ext t
    simp [U_set]
  rw [heq]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun j ↦ (measurableSet_isSmallAtScale L j).compl)

/-- `U_set L T₁ Tmax` is contained in `[T₁, Tmax]`. -/
theorem U_set_subset {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    U_set L T₁ Tmax ⊆ Set.Icc T₁ Tmax :=
  fun _ ht ↦ ht.1

private lemma Icc_eq_union_T_U {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    Set.Icc T₁ Tmax = (⋃ j : Fin L.J, T_set L T₁ Tmax j) ∪ U_set L T₁ Tmax := by
  open scoped Classical in
  ext t
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · intro ht
    by_cases h : ∃ j : Fin L.J, IsSmallAtScale L j t
    · left
      let S := Finset.univ.filter fun j : Fin L.J ↦ IsSmallAtScale L j t
      have hS : S.Nonempty := by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem := Finset.mem_filter.mp (S.min'_mem hS)
      refine ⟨j₀, ht, hj₀_mem.2, fun i hi hsm ↦ ?_⟩
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsm⟩
      exact not_lt.mpr (S.min'_le i hi_mem) hi
    · right
      push Not at h
      exact ⟨ht, h⟩
  · rintro (⟨j, hj⟩ | hu)
    · exact hj.1
    · exact hu.1

private lemma integral_Icc_split_T_U {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    {T₁ Tmax : ℝ} (hT : T₁ ≤ Tmax) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in T₁..Tmax, f t =
      (∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, f t) + ∫ t in U_set L T₁ Tmax, f t := by
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    Icc_eq_union_T_U L T₁ Tmax]
  have hint_Icc : MeasureTheory.IntegrableOn f (Set.Icc T₁ Tmax) MeasureTheory.volume :=
    hf.integrableOn_Icc
  have hint_T : ∀ j : Fin L.J,
      MeasureTheory.IntegrableOn f (T_set L T₁ Tmax j) MeasureTheory.volume :=
    fun j ↦ hint_Icc.mono_set (fun _ ht ↦ ht.1)
  have hint_U : MeasureTheory.IntegrableOn f (U_set L T₁ Tmax) MeasureTheory.volume :=
    hint_Icc.mono_set (U_set_subset L T₁ Tmax)
  have hint_unionT :
      MeasureTheory.IntegrableOn f (⋃ j : Fin L.J, T_set L T₁ Tmax j) MeasureTheory.volume := by
    have heq : (⋃ j : Fin L.J, T_set L T₁ Tmax j) = ⋃ j ∈ (Finset.univ : Finset (Fin L.J)),
        T_set L T₁ Tmax j := by simp
    rw [heq]
    exact MeasureTheory.integrableOn_finset_iUnion.mpr fun j _ ↦ hint_T j
  have hdisj_TU : Disjoint (⋃ j : Fin L.J, T_set L T₁ Tmax j) (U_set L T₁ Tmax) := by
    rw [Set.disjoint_left]
    intro t hTmem hUmem
    rcases Set.mem_iUnion.mp hTmem with ⟨j, hj⟩
    exact hUmem.2 j hj.2.1
  rw [MeasureTheory.setIntegral_union hdisj_TU (U_set_measurable L T₁ Tmax) hint_unionT hint_U]
  congr 1
  have hdisj_T :
      ((Finset.univ : Finset (Fin L.J)) : Set (Fin L.J)).PairwiseDisjoint (T_set L T₁ Tmax) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2.2 j₁ hlt h1.2.1
    · exact h1.2.2 j₂ hgt h2.2.1
  have heq : (⋃ j : Fin L.J, T_set L T₁ Tmax j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin L.J)), T_set L T₁ Tmax j := by simp
  rw [heq, MeasureTheory.integral_biUnion_finset Finset.univ
    (fun j _ ↦ T_set_measurable L T₁ Tmax j) hdisj_T (fun j _ ↦ hint_T j)]

/- ### Section 3: Ramaré Decoupling and Error Term `E_j` -/

private lemma exp_one_div_sub_one_le {H : ℕ} (hH : 1 ≤ H) :
    Real.exp (1 / (H : ℝ)) - 1 ≤ 2 / (H : ℝ) := by
  set x : ℝ := 1 / (H : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    exact div_le_one_of_le₀ hH1 (by positivity)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hx2 : 2 / (H : ℝ) = 2 * x := by ring
  nlinarith

private lemma one_sub_inv_exp_one_div_le (H : ℕ) :
    1 - (Real.exp (1 / (H : ℝ)))⁻¹ ≤ 1 / (H : ℝ) := by
  rw [← Real.exp_neg]
  linarith [Real.add_one_le_exp (-(1 / (H : ℝ)))]

private lemma X_rpow_facts {X : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4)) :
    4 ≤ (X : ℝ) ^ (ε / 8) ∧
    256 ≤ (X : ℝ) ^ (ε / 2) ∧
    256 ≤ (X : ℝ) ∧
    256 ≤ (X : ℝ) ^ (1 - ε) ∧
    (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    by_contra hle
    push Not at hle
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := hle
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg X))
    subst hX0
    simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
    linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := by
      by_contra hlt
      have : X = 0 := by omega
      subst this
      simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
      linarith
    exact_mod_cast this
  have h8 : 4 ≤ (X : ℝ) ^ (ε / 8) := by
    have hsq : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith [Real.rpow_pos_of_pos hXpos (ε / 8)]
  have h2 : 256 ≤ (X : ℝ) ^ (ε / 2) := by
    have hsq : ((X : ℝ) ^ (ε / 4)) ^ 2 = (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith
  have hX256 : 256 ≤ (X : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have h1e : 256 ≤ (X : ℝ) ^ (1 - ε) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hlt : (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  exact ⟨h8, h2, hX256, h1e, hlt⟩

open scoped Classical in
/-- Restricted cofactors `b` at scale `j` and slice `v` after factoring out a prime `q ∈ (P_j, Q_j]`. -/
private noncomputable def bGood {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(X : ℝ) ^ (ε / 4) / sliceEndpoint L j v⌋₊
              ⌊(X : ℝ) ^ (ε / 2) / sliceEndpoint L j v⌋₊).filter fun b ↦
    (∀ i : Fin L.J, i ≠ j → ∃ q' : ℕ, q'.Prime ∧ L.P i < q' ∧ q' ≤ L.Q i ∧ q' ∣ b) ∧
    (∀ q' : ℕ, q'.Prime → L.P L.jZero < q' → ¬ (q' ^ 2 ∣ b))

/-- Number of distinct prime divisors of `b` in `(L.P j, L.Q j]`. -/
private def omegaAt {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) (b : ℕ) : ℕ :=
  ((Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ b)).card

open scoped Classical in
/-- Ramaré cofactor weight `r_{j,v}(m)`. -/
private noncomputable def rCoeff {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (m : ℕ) : ℝ :=
  if (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v then
    ∑ b ∈ (bGood L j v).filter (fun b ↦ b ∣ m ∧ (m / b).Prime),
      (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ)
  else 0

/-- Ramaré cofactor Dirichlet polynomial `R_{j,v}(t)`. -/
private noncomputable def R_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (4 * X), ((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))

/-- Decoupled approximation coefficient `cApprox L j n` of `∑_v Q_{j,v} R_{j,v}`. -/
private noncomputable def cApprox {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (n : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n),
    rCoeff L j (sliceIdx L j q) (n / q)

private lemma rCoeff_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v m : ℕ) : 0 ≤ rCoeff L j v m := by
  unfold rCoeff
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · exact le_rfl

private lemma rCoeff_ne_zero_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v m : ℕ) (hm : rCoeff L j v m ≠ 0) :
    (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v := by
  unfold rCoeff at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

private lemma bGood_unique_factor {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) {m : ℕ}
    (hm_lo : (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ bGood L j v) (hb₂ : b₂ ∈ bGood L j v)
    (hdvd₁ : b₁ ∣ m) (hdvd₂ : b₂ ∣ m) (hp₁ : (m / b₁).Prime) (hp₂ : (m / b₂).Prime) :
    b₁ = b₂ := by
  open scoped Classical in
  obtain ⟨_, _, hX256, h1e, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hqv_pos : (0 : ℝ) < sliceEndpoint L j v := by
    have := L.hP_ge j
    have := (sliceEndpoint_bounds L j hv).1
    linarith [show (4 : ℝ) ≤ (L.P j : ℝ) by exact_mod_cast L.hP_ge j]
  have hqv_ge4 : (4 : ℝ) ≤ sliceEndpoint L j v :=
    (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans (sliceEndpoint_bounds L j hv).1
  by_cases hpeq : m / b₁ = m / b₂
  · have h1 : b₁ * (m / b₁) = m := Nat.mul_div_cancel' hdvd₁
    have h2 : b₂ * (m / b₂) = m := Nat.mul_div_cancel' hdvd₂
    rw [hpeq] at h1
    exact Nat.eq_of_mul_eq_mul_right hp₂.pos (h1.trans h2.symm)
  · exfalso
    have hcop : Nat.Coprime (m / b₁) (m / b₂) := (Nat.coprime_primes hp₁ hp₂).mpr hpeq
    have hprod_dvd : (m / b₁) * (m / b₂) ∣ m :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd hdvd₁) (Nat.div_dvd_of_dvd hdvd₂)
    have hm_pos : 0 < m := by
      have h1 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hXpos hqv_pos) hm_lo
      exact_mod_cast h1
    have hprod_le : (((m / b₁ : ℕ) : ℝ)) * (((m / b₂ : ℕ) : ℝ)) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm_pos hprod_dvd
    have hquot_ge : ∀ b ∈ bGood L j v, b ∣ m → (X : ℝ) ^ (1 - ε / 2) ≤ ((m / b : ℕ) : ℝ) := by
      intro b hb hdvd
      have hb_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / sliceEndpoint L j v :=
        (Nat.cast_le.mpr hb_mem.2).trans (Nat.floor_le (by positivity))
      have hcast : ((m / b : ℕ) : ℝ) = (m : ℝ) / (b : ℝ) := by
        exact_mod_cast Nat.cast_div hdvd hb_pos.ne'
      rw [hcast]
      calc
        (X : ℝ) ^ (1 - ε / 2)
          = ((X : ℝ) / sliceEndpoint L j v) / ((X : ℝ) ^ (ε / 2) / sliceEndpoint L j v) := by
            rw [Real.rpow_sub hXpos, Real.rpow_one]
            field_simp [hqv_pos.ne']
        _ ≤ (m : ℝ) / (b : ℝ) := div_le_div₀ (by positivity) hm_lo hb_pos hb_le
    have h1 := hquot_ge b₁ hb₁ hdvd₁
    have h2 := hquot_ge b₂ hb₂ hdvd₂
    have hprod_ge : (X : ℝ) ^ (2 - ε) ≤ (((m / b₁ : ℕ) : ℝ)) * (((m / b₂ : ℕ) : ℝ)) := by
      have hmul : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      rw [hmul]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm_le_X : (m : ℝ) ≤ (X : ℝ) := by
      calc
        (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v := hm_hi
        _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
        _ = (X : ℝ) := by ring
    have hX_lt : (X : ℝ) < (X : ℝ) ^ (2 - ε) := by
      have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
        rw [← Real.rpow_add_one hXpos.ne']; congr 1; ring
      rw [hsplit]
      nlinarith
    linarith

private lemma rCoeff_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) (m : ℕ) :
    rCoeff L j v m ≤ 1 := by
  open scoped Classical in
  unfold rCoeff
  split_ifs with h
  · let F := (bGood L j v).filter (fun b ↦ b ∣ m ∧ (m / b).Prime)
    have hcard : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b₁ hb₁ b₂ hb₂
      simp only [F, Finset.mem_filter] at hb₁ hb₂
      exact bGood_unique_factor L hε0 hε1 hX16 j hv h.1 h.2 hb₁.1 hb₂.1 hb₁.2.1 hb₂.2.1
        hb₁.2.2 hb₂.2.2
    calc
      ∑ b ∈ F, (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ)
        ≤ ∑ _b ∈ F, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ omegaAt L j b + 1 by omega))
            (by positivity)
      _ = (F.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  · norm_num

private lemma sum_Q_mul_R_eq_dirPoly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) (t : ℝ) :
    ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
      dirPoly (fun n ↦ ((cApprox L j n / (n : ℝ) : ℝ) : ℂ)) (12 * X) t := by
  obtain ⟨h8, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have h1 :
      ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
        ∑ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime,
          ((1 / (q : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
            R_poly L j (sliceIdx L j q) t := by
    calc
      ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t
        = ∑ v ∈ sliceRange L j, ∑ q ∈ primesInSlice L j v,
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j v t := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [Q_poly, Finset.sum_mul]
      _ = ∑ v ∈ sliceRange L j, ∑ q ∈ primesInSlice L j v,
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j (sliceIdx L j q) t := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            rw [(Finset.mem_filter.mp hq).2.2]
      _ = ∑ q ∈ (sliceRange L j).biUnion (primesInSlice L j),
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j (sliceIdx L j q) t :=
            (Finset.sum_biUnion (primesInSlice_pairwiseDisjoint L j)).symm
      _ = _ := by rw [primesInSlice_biUnion]
  rw [h1]
  -- Expand R_poly and reindex (q, m) ↔ (n = q * m, q)
  have h2 :
      ∀ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime,
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
          R_poly L j (sliceIdx L j q) t =
        ∑ n ∈ Finset.Icc 1 (12 * X),
          if q ∣ n then
            ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
          else 0 := by
    intro q hq
    have hq_Ioc : q ∈ Finset.Ioc (L.P j) (L.Q j) := (Finset.mem_filter.mp hq).1
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
      Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
    obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
    have hv_mem : sliceIdx L j q ∈ sliceRange L j := sliceIdx_mem_sliceRange L j hq_Ioc
    have hqv_ge4 : (4 : ℝ) ≤ sliceEndpoint L j (sliceIdx L j q) :=
      (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans
        (sliceEndpoint_bounds L j hv_mem).1
    have hqv_le_Q : sliceEndpoint L j (sliceIdx L j q) ≤ (X : ℝ) ^ (ε / 8) :=
      (sliceEndpoint_bounds L j hv_mem).2.trans (L.hQ_top j)
    have hexp_lt3 : Real.exp (1 / (L.H j : ℝ)) < 3 := by
      have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
      have h1 : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
      linarith [Real.exp_one_lt_d9]
    rw [R_poly, Finset.mul_sum]
    open scoped Classical in
    have hLHS :
        ∑ m ∈ Finset.Icc 1 (4 * X),
          ((1 / (q : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
            (((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) =
        ∑ m ∈ (Finset.Icc 1 (4 * X)).filter (fun m ↦ rCoeff L j (sliceIdx L j q) m ≠ 0),
          ((rCoeff L j (sliceIdx L j q) m / ((q * m : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((q * m : ℕ) : ℝ) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hr : rCoeff L j (sliceIdx L j q) m = 0
      · simp [hr]
      · rw [ite_eq_left hr]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
        have hlog : Real.log ((q * m : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (m : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul hqpos.ne' hmpos.ne']
        have hcoeff : ((1 / (q : ℝ) : ℝ) : ℂ) * ((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) =
            ((rCoeff L j (sliceIdx L j q) m / ((q * m : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          rw [Nat.cast_mul]
          ring
        have hexp :
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((q * m : ℕ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, hlog]
          congr 1
          push_cast
          ring
        calc
          ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              (((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)))
            = (((1 / (q : ℝ) : ℝ) : ℂ) * ((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ)) *
              (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcoeff, hexp]
    have hRHS :
        ∑ n ∈ Finset.Icc 1 (12 * X),
          (if q ∣ n then
            ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
          else 0) =
        ∑ n ∈ (Finset.Icc 1 (12 * X)).filter
            (fun n ↦ q ∣ n ∧ rCoeff L j (sliceIdx L j q) (n / q) ≠ 0),
          ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h1 : q ∣ n <;> by_cases h2 : rCoeff L j (sliceIdx L j q) (n / q) = 0 <;> simp [h1, h2]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun m _ ↦ q * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, _⟩, hr⟩ := hm
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) m hr
      have hqm1 : 1 ≤ q * m := Nat.mul_pos hq_prime.pos (by omega)
      have hqm12 : q * m ≤ 12 * X := by
        have hlt : ((q * m : ℕ) : ℝ) < 12 * (X : ℝ) := by
          rw [Nat.cast_mul]
          calc
            (q : ℝ) * (m : ℝ)
              ≤ (q : ℝ) * (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by gcongr
            _ < (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                  (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by
                have h4X_pos : (0 : ℝ) < 4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) :=
                  div_pos (by positivity) (by linarith)
                exact mul_lt_mul_of_pos_right hq_lt h4X_pos
            _ = 4 * Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) := by
                field_simp [show sliceEndpoint L j (sliceIdx L j q) ≠ 0 by linarith]
            _ < 4 * 3 * (X : ℝ) := by nlinarith
            _ = 12 * (X : ℝ) := by ring
        have hlt_nat : q * m < 12 * X := by exact_mod_cast hlt
        omega
      refine ⟨⟨hqm1, hqm12⟩, dvd_mul_right q m, ?_⟩
      rwa [Nat.mul_div_right m hq_prime.pos]
    · intro m₁ _ m₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hq_prime.pos h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, _⟩, hdvd, hr⟩ := hn
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hnq1 : 1 ≤ n / q := by
        have hge : (1 : ℝ) ≤ ((n / q : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) := by
            rw [one_le_div (by linarith)]
            calc
              sliceEndpoint L j (sliceIdx L j q) ≤ (X : ℝ) ^ (ε / 8) := hqv_le_Q
              _ ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (X : ℝ) := Real.rpow_one _
          linarith
        exact_mod_cast hge
      have hnq4 : n / q ≤ 4 * X := by
        have hle : ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
          calc
            ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) := hmhi
            _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
            _ ≤ 4 * (X : ℝ) := by linarith
        exact_mod_cast hle
      exact ⟨n / q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnq1, hnq4⟩, hr⟩,
        Nat.mul_div_cancel' hdvd⟩
    · intro m _
      rw [Nat.mul_div_right m hq_prime.pos]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  unfold dirPoly
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  unfold cApprox
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q.Prime <;> by_cases hdvd : q ∣ n <;> simp [hqp, hdvd]

private lemma cApprox_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (n : ℕ) : 0 ≤ cApprox L j n :=
  Finset.sum_nonneg fun _ _ ↦ rCoeff_nonneg L j _ _

private lemma cApprox_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) (n : ℕ) : cApprox L j n ≤ 1 := by
  open scoped Classical in
  obtain ⟨_, h2, hX256, h1e, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hexp_lt3 : Real.exp (1 / (L.H j : ℝ)) < 3 := by
    have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    have h1 : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
    linarith [Real.exp_one_lt_d9]
  let Qs := (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n)
  let QsActive := Qs.filter (fun q ↦ rCoeff L j (sliceIdx L j q) (n / q) ≠ 0)
  have hc_eq : cApprox L j n = ∑ q ∈ QsActive, rCoeff L j (sliceIdx L j q) (n / q) := by
    symm
    dsimp only [QsActive]
    rw [Finset.sum_filter]
    unfold cApprox
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : rCoeff L j (sliceIdx L j q) (n / q) = 0 <;> simp [h]
  rw [hc_eq]
  rcases QsActive.eq_empty_or_nonempty with hEmpty | ⟨q₀, hq₀⟩
  · simp [hEmpty]
  · -- Extract unique cofactor a = q * b across all active q ∈ QsActive
    have hfactor_info : ∀ q ∈ QsActive,
        ∃ b ∈ bGood L j (sliceIdx L j q),
          b ∣ (n / q) ∧ ((n / q) / b).Prime ∧
          rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ) ∧
          (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 12 * (X : ℝ) ∧
          ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_Qs := Finset.mem_filter.mp hq_mem.1
      have hq_Ioc := hq_Qs.1
      have hq_prime := hq_Qs.2.1
      have hq_dvd := hq_Qs.2.2
      have hr_ne := hq_mem.2
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr_ne
      have hv_mem := sliceIdx_mem_sliceRange L j hq_Ioc
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
      obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        have := (sliceEndpoint_bounds L j hv_mem).1
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith
      let F := (bGood L j (sliceIdx L j q)).filter (fun b ↦ b ∣ (n / q) ∧ ((n / q) / b).Prime)
      have hF_ne : F.Nonempty := by
        by_contra hF_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
        apply hr_ne
        unfold rCoeff
        rw [ite_eq_left ⟨hmlo, hmhi⟩]
        simp [F, hF_empty]
      obtain ⟨b, hb⟩ := hF_ne
      have hb_mem := Finset.mem_filter.mp hb
      have hF_eq : F = {b} := by
        ext b'
        simp only [Finset.mem_singleton]
        constructor
        · intro hb'
          have hb'_mem := Finset.mem_filter.mp hb'
          exact bGood_unique_factor L hε0 hε1 hX16 j hv_mem hmlo hmhi
            hb'_mem.1 hb_mem.1 hb'_mem.2.1 hb_mem.2.1 hb'_mem.2.2 hb_mem.2.2
        · rintro rfl; exact hb
      have hr_eq : rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ) := by
        unfold rCoeff
        rw [ite_eq_left ⟨hmlo, hmhi⟩]
        change ∑ x ∈ F, (1 : ℝ) / ((omegaAt L j x + 1 : ℕ) : ℝ) = _
        rw [hF_eq, Finset.sum_singleton]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
      have hn_lo : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by
            field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      have hn_hi : (n : ℝ) ≤ 12 * (X : ℝ) := by
        rw [hn_cast]
        calc
          (q : ℝ) * ((n / q : ℕ) : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hmhi (by positivity) (by positivity)
          _ = 4 * Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) := by
              field_simp [hqv_pos.ne']
          _ ≤ 4 * 3 * (X : ℝ) := by nlinarith
          _ = 12 * (X : ℝ) := by ring
      have hqb_le : ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) := by
        have hb_hi : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / sliceEndpoint L j (sliceIdx L j q) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb_mem.1).1).2).trans
            (Nat.floor_le (by positivity))
        rw [Nat.cast_mul]
        calc
          (q : ℝ) * (b : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                ((X : ℝ) ^ (ε / 2) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hb_hi (by positivity) (by positivity)
          _ = Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) ^ (ε / 2) := by
              field_simp [hqv_pos.ne']
          _ ≤ 3 * (X : ℝ) ^ (ε / 2) := by
              exact mul_le_mul_of_nonneg_right hexp_lt3.le (by positivity)
      exact ⟨b, hb_mem.1, hb_mem.2.1, hb_mem.2.2, hr_eq, hn_lo, hn_hi, hqb_le⟩
    obtain ⟨b₀, _, hb₀_dvd, hp₀, _, hn_lo, hn_hi, ha₀_le⟩ := hfactor_info q₀ hq₀
    let a₀ : ℕ := q₀ * b₀
    have hq₀_dvd : q₀ ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).2.2
    have hq₀_prime : q₀.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).2.1
    have ha₀_dvd : a₀ ∣ n := by
      obtain ⟨c, hc⟩ := hb₀_dvd
      refine ⟨c, ?_⟩
      have h1 : q₀ * (n / q₀) = n := Nat.mul_div_cancel' hq₀_dvd
      rw [hc] at h1
      dsimp only [a₀]
      linarith
    have hp₀_eq : n / a₀ = (n / q₀) / b₀ := (Nat.div_div_eq_div_mul n q₀ b₀).symm
    -- Every active q has q * b = a₀ and hence q ∣ a₀ and omegaAt L j a₀ ≤ omegaAt L j b + 1
    have hsame_a : ∀ q ∈ QsActive, ∀ b ∈ bGood L j (sliceIdx L j q),
        b ∣ (n / q) → ((n / q) / b).Prime → ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) →
        q * b = a₀ := by
      intro q hq b _ hb_dvd hp ha_le
      have hq_dvd : q ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
      have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have ha_dvd : q * b ∣ n := by
        obtain ⟨c, hc⟩ := hb_dvd
        refine ⟨c, ?_⟩
        have h1 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
        rw [hc] at h1
        linarith
      have hp_eq : n / (q * b) = (n / q) / b := (Nat.div_div_eq_div_mul n q b).symm
      by_cases hpeq : n / (q * b) = n / a₀
      · have h1 : (q * b) * (n / (q * b)) = n := Nat.mul_div_cancel' ha_dvd
        have h2 : a₀ * (n / a₀) = n := Nat.mul_div_cancel' ha₀_dvd
        rw [hpeq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rw [hp₀_eq]; exact hp₀.pos) (h1.trans h2.symm)
      · exfalso
        have hp1 : (n / (q * b)).Prime := by rwa [hp_eq]
        have hp2 : (n / a₀).Prime := by rwa [hp₀_eq]
        have hcop : Nat.Coprime (n / (q * b)) (n / a₀) := (Nat.coprime_primes hp1 hp2).mpr hpeq
        have hprod_dvd : (n / (q * b)) * (n / a₀) ∣ n :=
          hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd ha_dvd) (Nat.div_dvd_of_dvd ha₀_dvd)
        have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
        have hprod_le : (((n / (q * b) : ℕ) : ℝ)) * (((n / a₀ : ℕ) : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
        have hdiv_ge : ∀ a : ℕ, 0 < a → a ∣ n → (a : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) →
            (1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
          intro a ha_pos hadvd hale
          have ha_posr : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
          have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
            exact_mod_cast Nat.cast_div hadvd ha_posr.ne'
          rw [hcast]
          calc
            (1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)
              = (X : ℝ) / (3 * (X : ℝ) ^ (ε / 2)) := by
                rw [Real.rpow_sub hXpos, Real.rpow_one]; ring
            _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) hn_lo ha_posr hale
        have ha_pos : 0 < q * b := Nat.mul_pos hq_prime.pos (by
          by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.div_zero] at hp
          exact Nat.not_prime_zero hp)
        have ha₀_pos : 0 < a₀ := Nat.mul_pos hq₀_prime.pos (by
          by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.div_zero] at hp₀
          exact Nat.not_prime_zero hp₀)
        have h1 := hdiv_ge (q * b) ha_pos ha_dvd ha_le
        have h2 := hdiv_ge a₀ ha₀_pos ha₀_dvd ha₀_le
        have hprod_ge : (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) ≤
            (((n / (q * b) : ℕ) : ℝ)) * (((n / a₀ : ℕ) : ℝ)) := by
          have hmul : (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) =
              ((1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)) * ((1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)) := by
            have : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
              rw [← Real.rpow_add hXpos]; congr 1; ring
            rw [this]; ring
          rw [hmul]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hX_gt : 12 * (X : ℝ) < (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) := by
          have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
            rw [← Real.rpow_add_one hXpos.ne']; congr 1; ring
          rw [hsplit]
          nlinarith
        linarith
    let Pa₀ := (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a₀)
    have hsub : QsActive ⊆ Pa₀ := by
      intro q hq
      obtain ⟨b, hb, hb_dvd, hp, _, _, _, ha_le⟩ := hfactor_info q hq
      have heq := hsame_a q hq b hb hb_dvd hp ha_le
      have hq_Qs := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_filter.mpr ⟨hq_Qs.1, hq_Qs.2.1, heq ▸ dvd_mul_right q b⟩
    have hPa₀_pos : 0 < Pa₀.card := by
      exact Finset.card_pos.mpr ⟨q₀, hsub hq₀⟩
    have hterm : ∀ q ∈ QsActive,
        rCoeff L j (sliceIdx L j q) (n / q) ≤ (1 : ℝ) / (Pa₀.card : ℝ) := by
      intro q hq
      obtain ⟨b, hb, hb_dvd, hp, hr_eq, _, _, ha_le⟩ := hfactor_info q hq
      have heq := hsame_a q hq b hb hb_dvd hp ha_le
      rw [hr_eq]
      have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have hcard_le : Pa₀.card ≤ omegaAt L j b + 1 := by
        have hsub_ins : Pa₀ ⊆ insert q ((Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b)) := by
          intro r hr
          simp only [Pa₀, Finset.mem_filter, Finset.mem_insert] at hr ⊢
          rw [← heq] at hr
          rcases hr.2.1.dvd_mul.mp hr.2.2 with hrq | hrb
          · left; exact (Nat.prime_dvd_prime_iff_eq hr.2.1 hq_prime).mp hrq
          · right; exact ⟨hr.1, hr.2.1, hrb⟩
        exact (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
      exact one_div_le_one_div_of_le (by exact_mod_cast hPa₀_pos) (by exact_mod_cast hcard_le)
    calc
      ∑ q ∈ QsActive, rCoeff L j (sliceIdx L j q) (n / q)
        ≤ ∑ _q ∈ QsActive, (1 : ℝ) / (Pa₀.card : ℝ) := Finset.sum_le_sum hterm
      _ = (QsActive.card : ℝ) / (Pa₀.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Pa₀.card : ℝ) / (Pa₀.card : ℝ) := by gcongr
      _ = 1 := div_self (by exact_mod_cast hPa₀_pos.ne')

private lemma cApprox_eq_gGood_of_good {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {n : ℕ}
    (hB1a : ¬ ((X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (X : ℝ) * Real.exp (1 / (L.H j : ℝ))))
    (hB1b : ¬ (4 * (X : ℝ) / Real.exp (1 / (L.H j : ℝ)) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ 4 * (X : ℝ) * Real.exp (1 / (L.H j : ℝ))))
    (hB2 : ¬ ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ^ 2 ∣ n)
    (hB3 : ¬ ∃ a : ℕ, (X : ℝ) ^ (ε / 4) / Real.exp (1 / (L.H j : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ) ^ (ε / 4) * Real.exp (1 / (L.H j : ℝ)) ∧ a ∣ n)
    (hB4 : ¬ ∃ a : ℕ, (X : ℝ) ^ (ε / 2) / Real.exp (1 / (L.H j : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * Real.exp (1 / (L.H j : ℝ)) ∧ a ∣ n) :
    cApprox L j n = gGood L n := by
  open scoped Classical in
  obtain ⟨_, _, hX256, _, hlt_exp⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set E : ℝ := Real.exp (1 / (L.H j : ℝ))
  have hE_gt1 : 1 < E := by
    have : 0 < 1 / (L.H j : ℝ) := by have := L.hH_pos j; positivity
    exact Real.one_lt_exp_iff.mpr this
  have hE_pos : 0 < E := by linarith
  -- Case 1: n < X or n > 4 * X * E: both sides are 0
  rcases lt_or_ge (n : ℝ) (X : ℝ) with hn_lt | hn_geX
  · have hg0 : gGood L n = 0 := by
      unfold gGood
      rw [ite_eq_right]
      intro h
      have : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).1
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, hqv_le, _⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_ge : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      linarith
    rw [hc0, hg0]
  rcases lt_or_ge (4 * (X : ℝ) * E) (n : ℝ) with hn_gt | hn_le4E
  · have hg0 : gGood L n = 0 := by
      unfold gGood
      rw [ite_eq_right]
      intro h
      have h1 : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).2
      have h2 : 4 * (X : ℝ) ≤ 4 * (X : ℝ) * E := by nlinarith
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, _, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_le : (n : ℝ) ≤ 4 * (X : ℝ) * E := by
        rw [hn_cast]
        calc
          (q : ℝ) * ((n / q : ℕ) : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * E) *
                (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hmhi (by positivity) (by positivity)
          _ = 4 * (X : ℝ) * E := by field_simp [hqv_pos.ne']
      linarith
    rw [hc0, hg0]
  -- Case 2: X * E < n < 4 * X / E
  have hn_gt_XE : (X : ℝ) * E < (n : ℝ) := by
    by_contra hle; push Not at hle; exact hB1a ⟨hn_geX, hle⟩
  have hn_lt_4XE : (n : ℝ) < 4 * (X : ℝ) / E := by
    by_contra hge; push Not at hge; exact hB1b ⟨hge, hn_le4E⟩
  have hn_Icc : n ∈ Finset.Icc X (4 * X) := by
    refine Finset.mem_Icc.mpr ⟨by exact_mod_cast hn_geX, ?_⟩
    have h4X : (n : ℝ) ≤ 4 * (X : ℝ) := by
      have h1 : 4 * (X : ℝ) / E ≤ 4 * (X : ℝ) :=
        div_le_self (by positivity) hE_gt1.le
      linarith
    exact_mod_cast h4X
  by_cases hg : ∃ a ∈ goodCofactors L, a ∣ n ∧ (n / a).Prime
  · -- Subcase 2a: gGood L n = 1
    have hg1 : gGood L n = 1 := by
      unfold gGood; rw [ite_eq_left ⟨hn_Icc, hg⟩]
    rw [hg1]
    obtain ⟨a, ha_good, ha_dvd, hp_prime⟩ := hg
    have ha_mem := Finset.mem_filter.mp ha_good
    have ha_all := Finset.mem_Ioc.mp ha_mem.1
    have ha_primes := ha_mem.2.1
    have ha_sqfree := ha_mem.2.2
    have ha_gt_lo : (X : ℝ) ^ (ε / 4) < (a : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt ha_all.1)
    have ha_le_hi : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_all.2).trans (Nat.floor_le (by positivity))
    have ha_gt_loE : (X : ℝ) ^ (ε / 4) * E < (a : ℝ) := by
      by_contra hle; push Not at hle
      have h1 : (X : ℝ) ^ (ε / 4) / E ≤ (a : ℝ) :=
        (div_le_self (by positivity) hE_gt1.le).trans ha_gt_lo.le
      exact hB3 ⟨a, h1, hle, ha_dvd⟩
    have ha_lt_hiE : (a : ℝ) < (X : ℝ) ^ (ε / 2) / E := by
      by_contra hge; push Not at hge
      have h1 : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E :=
        ha_le_hi.trans (le_mul_of_one_le_right (by positivity) hE_gt1.le)
      exact hB4 ⟨a, hge, h1, ha_dvd⟩
    -- Prime factors of n in (P_j, Q_j] equal prime factors of a in (P_j, Q_j]
    have hP_eq : (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n) =
        (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqIoc, hqp, hqn⟩
        refine ⟨hqIoc, hqp, ?_⟩
        have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
        rw [← hmul] at hqn
        rcases hqp.dvd_mul.mp hqn with hqa | hqp'
        · exact hqa
        · exfalso
          have hqeq : q = n / a := (Nat.prime_dvd_prime_iff_eq hqp hp_prime).mp hqp'
          have hq_le : (q : ℝ) ≤ (X : ℝ) ^ (ε / 8) :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqIoc).2).trans (L.hQ_top j)
          have ha_pos : (0 : ℝ) < (a : ℝ) :=
            lt_trans (by positivity : (0 : ℝ) < (X : ℝ) ^ (ε / 4)) ha_gt_lo
          have hp_ge : (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
            have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
              exact_mod_cast Nat.cast_div ha_dvd ha_pos.ne'
            rw [hcast]
            calc
              (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
                rw [Real.rpow_sub hXpos, Real.rpow_one]
              _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) hn_geX ha_pos ha_le_hi
          rw [hqeq] at hq_le
          linarith
      · rintro ⟨hqIoc, hqp, hqa⟩
        exact ⟨hqIoc, hqp, hqa.trans ha_dvd⟩
    -- For every q dividing a in (P_j, Q_j], rCoeff = 1 / omegaAt L j a
    have hterm_eq : ∀ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a),
        rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / (omegaAt L j a : ℝ) := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_Ioc := hq_mem.1
      have hq_prime := hq_mem.2.1
      have hq_dvd_a := hq_mem.2.2
      have hq_dvd_n : q ∣ n := hq_dvd_a.trans ha_dvd
      have hv_mem := sliceIdx_mem_sliceRange L j hq_Ioc
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
      obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      set qv : ℝ := sliceEndpoint L j (sliceIdx L j q)
      have hqv_pos : (0 : ℝ) < qv := by
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [(sliceEndpoint_bounds L j hv_mem).1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hm_cast : ((n / q : ℕ) : ℝ) = (n : ℝ) / (q : ℝ) := by
        exact_mod_cast Nat.cast_div hq_dvd_n hq_pos.ne'
      have hm_lo : (X : ℝ) / qv ≤ ((n / q : ℕ) : ℝ) := by
        rw [hm_cast]
        calc
          (X : ℝ) / qv = ((X : ℝ) * E) / (qv * E) := by field_simp [hE_pos.ne', hqv_pos.ne']
          _ ≤ (n : ℝ) / (q : ℝ) := div_le_div₀ (by positivity) hn_gt_XE.le hq_pos hq_lt.le
      have hm_hi : ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) / qv := by
        rw [hm_cast]
        calc
          (n : ℝ) / (q : ℝ) ≤ (4 * (X : ℝ) / E) / qv :=
            div_le_div₀ (by positivity) hn_lt_4XE.le hqv_pos hqv_le
          _ ≤ 4 * (X : ℝ) / qv := by
            have h1 : 4 * (X : ℝ) / E ≤ 4 * (X : ℝ) := div_le_self (by positivity) hE_gt1.le
            exact div_le_div_of_nonneg_right h1 hqv_pos.le
      let b : ℕ := a / q
      have hb_cast : (b : ℝ) = (a : ℝ) / (q : ℝ) := by
        dsimp only [b]
        exact Nat.cast_div hq_dvd_a hq_pos.ne'
      have hb_good : b ∈ bGood L j (sliceIdx L j q) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · have hb_gt : (X : ℝ) ^ (ε / 4) / qv < (b : ℝ) := by
            rw [hb_cast]
            calc
              (X : ℝ) ^ (ε / 4) / qv = ((X : ℝ) ^ (ε / 4) * E) / (qv * E) := by
                field_simp [hE_pos.ne', hqv_pos.ne']
              _ ≤ ((X : ℝ) ^ (ε / 4) * E) / (q : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hq_pos hq_lt.le
              _ < (a : ℝ) / (q : ℝ) :=
                div_lt_div_of_pos_right ha_gt_loE hq_pos
          have hfl : (⌊(X : ℝ) ^ (ε / 4) / qv⌋₊ : ℝ) < (b : ℝ) :=
            (Nat.floor_le (by positivity)).trans_lt hb_gt
          exact_mod_cast hfl
        · have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / qv := by
            rw [hb_cast]
            calc
              (a : ℝ) / (q : ℝ) ≤ ((X : ℝ) ^ (ε / 2) / E) / qv :=
                div_le_div₀ (by positivity) ha_lt_hiE.le hqv_pos hqv_le
              _ ≤ (X : ℝ) ^ (ε / 2) / qv :=
                div_le_div_of_nonneg_right (div_le_self (by positivity) hE_gt1.le) hqv_pos.le
          exact Nat.le_floor hb_le
        · intro i hij
          obtain ⟨q', hq'p, hPi, hQi, hq'a⟩ := ha_primes i
          have hq'ne : q' ≠ q := by
            intro heq; subst heq
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have := L.hdisj i j hlt
              have := (Finset.mem_Ioc.mp hq_Ioc).1
              omega
            · have := L.hdisj j i hgt
              have := (Finset.mem_Ioc.mp hq_Ioc).2
              omega
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          rw [← hqb] at hq'a
          rcases hq'p.dvd_mul.mp hq'a with hq'q | hq'b
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq'p hq_prime).mp hq'q) hq'ne
          · exact ⟨q', hq'p, hPi, hQi, hq'b⟩
        · intro q' hq'p hP0 hsq
          exact ha_sqfree q' hq'p hP0 (hsq.trans (Nat.div_dvd_of_dvd hq_dvd_a))
      have hb_dvd_m : b ∣ n / q := by
        obtain ⟨c, hc⟩ := ha_dvd
        have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
        refine ⟨c, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq_prime.pos
        calc
          q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
          _ = a * c := hc
          _ = q * (b * c) := by rw [← hqb, mul_assoc]
      have hdiv_eq : (n / q) / b = n / a := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hq_dvd_a]
      have hF_eq : (bGood L j (sliceIdx L j q)).filter (fun b' ↦ b' ∣ (n / q) ∧ ((n / q) / b').Prime) = {b} := by
        ext b'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hb'g, hb'd, hb'p⟩
          exact bGood_unique_factor L hε0 hε1 hX16 j hv_mem hm_lo hm_hi hb'g hb_good
            hb'd hb_dvd_m hb'p (hdiv_eq ▸ hp_prime)
        · rintro rfl
          exact ⟨hb_good, hb_dvd_m, hdiv_eq ▸ hp_prime⟩
      -- Also ¬(q ∣ b) because ¬(q^2 ∣ n)
      have hq_not_dvd_b : ¬ (q ∣ b) := by
        intro hqb_dvd
        have hq2_a : q ^ 2 ∣ a := by
          obtain ⟨c, hc⟩ := hqb_dvd
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          refine ⟨c, ?_⟩
          rw [← hqb, hc, sq]; ring
        have hqIoc := Finset.mem_Ioc.mp hq_Ioc
        exact hB2 ⟨q, hq_prime, hqIoc.1, hqIoc.2, hq2_a.trans ha_dvd⟩
      have homega_eq : omegaAt L j b + 1 = omegaAt L j a := by
        unfold omegaAt
        have hins :
            (Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ a) =
              insert q ((Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b)) := by
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          ext r
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hrIoc, hrp, hra⟩
            rw [← hqb] at hra
            rcases hrp.dvd_mul.mp hra with hrq | hrb
            · left; exact (Nat.prime_dvd_prime_iff_eq hrp hq_prime).mp hrq
            · right; exact ⟨hrIoc, hrp, hrb⟩
          · rintro (rfl | ⟨hrIoc, hrp, hrb⟩)
            · exact ⟨hq_Ioc, hq_prime, hq_dvd_a⟩
            · exact ⟨hrIoc, hrp, hrb.trans (Nat.div_dvd_of_dvd hq_dvd_a)⟩
        have hnotmem : q ∉ (Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b) := by
          simp [hq_not_dvd_b]
        rw [hins, Finset.card_insert_of_notMem hnotmem]
      unfold rCoeff
      rw [ite_eq_left ⟨hm_lo, hm_hi⟩, hF_eq, Finset.sum_singleton, homega_eq]
    -- Sum over all q dividing a in (P_j, Q_j]
    have homega_pos : 0 < omegaAt L j a := by
      obtain ⟨q, hqp, hPj, hQj, hqa⟩ := ha_primes j
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPj, hQj⟩, hqp, hqa⟩⟩
    unfold cApprox
    rw [hP_eq, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    change (omegaAt L j a : ℝ) * ((1 : ℝ) / (omegaAt L j a : ℝ)) = 1
    exact mul_one_div_cancel (by exact_mod_cast homega_pos.ne')
  · -- Subcase 2b: gGood L n = 0
    have hg0 : gGood L n = 0 := by
      unfold gGood; rw [ite_eq_right]; intro h; exact hg h.2
    rw [hg0]
    unfold cApprox
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    by_contra hr
    obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
    have hq_mem := Finset.mem_filter.mp hq
    have hq_Ioc := hq_mem.1
    have hq_prime := hq_mem.2.1
    have hq_dvd_n := hq_mem.2.2
    have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
      Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
    obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
    set qv : ℝ := sliceEndpoint L j (sliceIdx L j q)
    have hqv_pos : (0 : ℝ) < qv := by
      dsimp only [qv]
      unfold sliceEndpoint
      have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
      linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
    let F := (bGood L j (sliceIdx L j q)).filter (fun b ↦ b ∣ (n / q) ∧ ((n / q) / b).Prime)
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      apply hr
      unfold rCoeff
      rw [ite_eq_left ⟨hmlo, hmhi⟩]
      simp [F, hF_empty]
    obtain ⟨b, hb⟩ := hF_ne
    have hb_mem := Finset.mem_filter.mp hb
    have hb_g := Finset.mem_filter.mp hb_mem.1
    have hb_Ioc := Finset.mem_Ioc.mp hb_g.1
    let a : ℕ := q * b
    have ha_dvd : a ∣ n := by
      obtain ⟨c, hc⟩ := hb_mem.2.1
      refine ⟨c, ?_⟩
      have h1 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
      rw [hc] at h1
      dsimp only [a]; linarith
    have hp_prime : (n / a).Prime := by
      rw [show n / a = (n / q) / b from (Nat.div_div_eq_div_mul n q b).symm]
      exact hb_mem.2.2
    have ha_good : a ∈ goodCofactors L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · have hb_gt : (X : ℝ) ^ (ε / 4) / qv < (b : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hb_Ioc.1)
        have ha_gt : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
          rw [Nat.cast_mul]
          calc
            (X : ℝ) ^ (ε / 4) = qv * ((X : ℝ) ^ (ε / 4) / qv) := by field_simp [hqv_pos.ne']
            _ < qv * (b : ℝ) := mul_lt_mul_of_pos_left hb_gt hqv_pos
            _ ≤ (q : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right hqv_le (by positivity)
        have hfl : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) < (a : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt ha_gt
        exact_mod_cast hfl
      · have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / qv :=
          (Nat.cast_le.mpr hb_Ioc.2).trans (Nat.floor_le (by positivity))
        have ha_le_E : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E := by
          rw [Nat.cast_mul]
          calc
            (q : ℝ) * (b : ℝ) ≤ (qv * E) * ((X : ℝ) ^ (ε / 2) / qv) :=
              mul_le_mul hq_lt.le hb_le (by positivity) (by positivity)
            _ = (X : ℝ) ^ (ε / 2) * E := by field_simp [hqv_pos.ne']
        have ha_lt_lo : (a : ℝ) < (X : ℝ) ^ (ε / 2) / E := by
          by_contra hge; push Not at hge
          exact hB4 ⟨a, hge, ha_le_E, ha_dvd⟩
        exact Nat.le_floor (ha_lt_lo.le.trans (div_le_self (by positivity) hE_gt1.le))
      · intro i
        by_cases hij : i = j
        · subst hij
          exact ⟨q, hq_prime, (Finset.mem_Ioc.mp hq_Ioc).1, (Finset.mem_Ioc.mp hq_Ioc).2,
            dvd_mul_right q b⟩
        · obtain ⟨q', hq'p, hPi, hQi, hq'b⟩ := hb_g.2.1 i hij
          exact ⟨q', hq'p, hPi, hQi, hq'b.trans (dvd_mul_left b q)⟩
      · intro q' hq'p hP0 hq'2
        by_cases hqq' : q' = q
        · subst hqq'
          exact hB2 ⟨q', hq'p, (Finset.mem_Ioc.mp hq_Ioc).1, (Finset.mem_Ioc.mp hq_Ioc).2,
            hq'2.trans ha_dvd⟩
        · have hcop : Nat.Coprime (q' ^ 2) q :=
            ((Nat.coprime_primes hq'p hq_prime).mpr hqq').pow_left 2
          exact hb_g.2.2 q' hq'p hP0 (hcop.dvd_of_dvd_mul_left hq'2)
    exact hg ⟨a, ha_good, ha_dvd, hp_prime⟩

private lemma card_multiples_Icc_le (N a : ℕ) (ha : 1 ≤ a) :
    (#((Finset.Icc 1 N).filter fun n ↦ a ∣ n) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hcard : #((Finset.Icc 1 N).filter fun n ↦ a ∣ n) ≤ N / a := by
    calc
      #((Finset.Icc 1 N).filter fun n ↦ a ∣ n)
        ≤ #(Finset.Icc 1 (N / a)) := by
          refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
            obtain ⟨k, rfl⟩ := hn.2
            have hk : 1 ≤ k := by
              by_contra h0; simp only [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < k), mul_zero] at hn
              omega
            rwa [Nat.mul_div_right k ha_pos]
          · intro n₁ hn₁ n₂ hn₂ hdiv
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            dsimp only at hdiv
            have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2
            have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2
            rw [hdiv] at h1
            exact h1.symm.trans h2
      _ = N / a := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / a) 1
  exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le

open scoped Classical in
private lemma card_div_by_window_le {X H P : ℕ} {A : ℝ}
    (hH : 1 ≤ H) (hP : 4 ≤ P) (hA16 : 16 ≤ A) (hPA : (P : ℝ) ≤ A) :
    (#((Finset.Icc 1 (12 * X)).filter fun n ↦
      ∃ a : ℕ, A / Real.exp (1 / (H : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ A * Real.exp (1 / (H : ℝ)) ∧ a ∣ n) : ℝ) ≤
      24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by
  set E : ℝ := Real.exp (1 / (H : ℝ))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE_lt3 : E < 3 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h1 : E ≤ Real.exp 1 := Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
    linarith [Real.exp_one_lt_d9]
  let M : ℕ := ⌈A / E⌉₊
  let N : ℕ := ⌊A * E⌋₊
  have hM6 : 6 ≤ M := by
    have hgt5 : (5 : ℝ) < A / E := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have : (5 : ℝ) < (M : ℝ) := hgt5.trans_le (Nat.le_ceil _)
    have : 5 < M := by exact_mod_cast this
    omega
  have hsub :
      ((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ⊆
      (Finset.Ioc (M - 1) N).biUnion fun a ↦ (Finset.Icc 1 (12 * X)).filter (a ∣ ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hn ⊢
    obtain ⟨hnIcc, a, hlo, hhi, hdvd⟩ := hn
    have hMa : M ≤ a := Nat.ceil_le.mpr hlo
    have haN : a ≤ N := Nat.le_floor hhi
    exact ⟨a, ⟨by omega, haN⟩, hnIcc, hdvd⟩
  have hcard1 :
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ) ≤
      12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
    have hnat :
        #((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ≤
        ∑ a ∈ Finset.Ioc (M - 1) N, #((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (#((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (12 * (X : ℝ)) / (a : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          simpa [Nat.cast_mul] using card_multiples_Icc_le (12 * X) a ha1
      _ = 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  rcases lt_or_ge N (M - 1) with hNM | hMN
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero] at hcard1
    exact hcard1.trans (by positivity)
  · have hharm := harmonic_Ioc_le (M - 1) N (by omega) hMN
    have hM1_ge : A / E - 1 ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil (A / E)]
    have hM1_ge_A4 : A / 4 ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : A / 3 ≤ A / E := div_le_div_of_nonneg_left (by linarith) (by linarith) hE_lt3.le
      linarith
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hinv_le : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 4 / (P : ℝ) := by
      calc
        (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 1 / (A / 4) := one_div_le_one_div_of_le (by linarith) hM1_ge_A4
        _ = 4 / A := by ring
        _ ≤ 4 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hu_lt : E / A < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h1mu_pos : 0 < 1 - E / A := by linarith
    have hM1_fac : (A / E) * (1 - E / A) ≤ ((M - 1 : ℕ) : ℝ) := by
      have : (A / E) * (1 - E / A) = A / E - 1 := by field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith]
      linarith
    have hratio : (N : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ E ^ 2 * (1 - E / A)⁻¹ := by
      have hN_le : (N : ℝ) ≤ A * E := Nat.floor_le (by positivity)
      calc
        (N : ℝ) / ((M - 1 : ℕ) : ℝ)
          ≤ (A * E) / ((A / E) * (1 - E / A)) :=
            div_le_div₀ (by positivity) hN_le (by positivity) hM1_fac
        _ = E ^ 2 * (1 - E / A)⁻¹ := by
            field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith, h1mu_pos.ne']
    have hlog_inv : Real.log ((1 - E / A)⁻¹) ≤ 6 / (P : ℝ) := by
      calc
        Real.log ((1 - E / A)⁻¹) ≤ (1 - E / A)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
        _ = (E / A) / (1 - E / A) := by
            rw [eq_div_iff h1mu_pos.ne', sub_mul, inv_mul_cancel₀ h1mu_pos.ne', one_mul]
            ring
        _ ≤ (E / A) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 * E / A := by ring
        _ ≤ 6 / A := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 6 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hlog_le : Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ)) ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by
      calc
        Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ))
          ≤ Real.log (E ^ 2 * (1 - E / A)⁻¹) := Real.log_le_log (div_pos hN_pos hM1_pos) hratio
        _ = 2 * Real.log E + Real.log ((1 - E / A)⁻¹) := by
            rw [Real.log_mul (by positivity) (inv_pos.mpr h1mu_pos).ne', Real.log_pow]
            norm_num
        _ = 2 / (H : ℝ) + Real.log ((1 - E / A)⁻¹) := by
            simp only [E, Real.log_exp]; ring
        _ ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by linarith
    have hsum_le : ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) ≤ 2 / (H : ℝ) + 10 / (P : ℝ) := by
      have hP10 : 4 / (P : ℝ) + 6 / (P : ℝ) = 10 / (P : ℝ) := by ring
      linarith [hharm, hinv_le, hlog_le, hP10]
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := hcard1
      _ ≤ 12 * (X : ℝ) * (2 / (H : ℝ) + 10 / (P : ℝ)) := by gcongr
      _ = 24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by ring

private lemma ramare_error_l2_sum_le {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) :
    ∑ n ∈ Finset.Icc 1 (12 * X),
      ‖(((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ) := by
  open scoped Classical in
  obtain ⟨h8, h2, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hP_pos : (0 : ℝ) < (L.P j : ℝ) := by
    exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
  have hH_pos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  set E : ℝ := Real.exp (1 / (L.H j : ℝ))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hP_le_X4 : (L.P j : ℝ) ≤ (X : ℝ) ^ (ε / 4) := by
    calc
      (L.P j : ℝ) ≤ (L.Q j : ℝ) := by exact_mod_cast (L.hPQ j).le
      _ ≤ (X : ℝ) ^ (ε / 8) := L.hQ_top j
      _ ≤ (X : ℝ) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hP_le_X2 : (L.P j : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
    hP_le_X4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hP_le_X : (L.P j : ℝ) ≤ (X : ℝ) :=
    hP_le_X2.trans (by
      calc (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _)
  have hone_le_XP : (1 : ℝ) ≤ (X : ℝ) / (L.P j : ℝ) := (one_le_div hP_pos).mpr hP_le_X
  -- Define the four bad sets inside Finset.Icc 1 (12 * X)
  let B1a : Finset ℕ :=
    (Finset.Icc 1 (12 * X)).filter fun n ↦ (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (X : ℝ) * E
  let B1b : Finset ℕ :=
    (Finset.Icc 1 (12 * X)).filter fun n ↦ 4 * (X : ℝ) / E ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * (X : ℝ) * E
  let B2 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ^ 2 ∣ n
  let B3 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ a : ℕ, (X : ℝ) ^ (ε / 4) / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ (ε / 4) * E ∧ a ∣ n
  let B4 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ a : ℕ, (X : ℝ) ^ (ε / 2) / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E ∧ a ∣ n
  let Diff := (Finset.Icc 1 (12 * X)).filter fun n ↦ gGood L n ≠ cApprox L j n
  -- Every n ∈ Diff has n ≥ X (for n < X, both gGood and cApprox are 0) and lies in B1a ∪ B1b ∪ B2 ∪ B3 ∪ B4
  have hDiff_geX : ∀ n ∈ Diff, (X : ℝ) ≤ (n : ℝ) := by
    intro n hn
    by_contra hlt
    push Not at hlt
    have hne : gGood L n ≠ cApprox L j n := (Finset.mem_filter.mp hn).2
    have hg0 : gGood L n = 0 := by
      unfold gGood; rw [ite_eq_right]; intro h
      have : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).1
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, hqv_le, _⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_ge : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      linarith
    exact hne (hg0.trans hc0.symm)
  have hDiff_sub : Diff ⊆ B1a ∪ (B1b ∪ (B2 ∪ (B3 ∪ B4))) := by
    intro n hn
    have hn_Icc := (Finset.mem_filter.mp hn).1
    have hne := (Finset.mem_filter.mp hn).2
    by_contra hnot
    simp only [Finset.mem_union, B1a, B1b, B2, B3, B4, Finset.mem_filter, hn_Icc, true_and,
      not_or] at hnot
    obtain ⟨h1a, h1b, h2', h3, h4⟩ := hnot
    exact hne (cApprox_eq_gGood_of_good L hε0 hε1 hX16 j h1a h1b h2' h3 h4).symm
  -- Cardinality bounds on each bad set
  have hB1a_card : (B1a.card : ℝ) ≤ 2 * (X : ℝ) / (L.H j : ℝ) + (X : ℝ) / (L.P j : ℝ) := by
    have hsub : B1a ⊆ Finset.Icc X ⌊(X : ℝ) * E⌋₊ := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, Nat.le_floor hhi⟩
    have hle : B1a.card ≤ ⌊(X : ℝ) * E⌋₊ + 1 - X := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    have hX_le_fl : X ≤ ⌊(X : ℝ) * E⌋₊ := Nat.le_floor (by nlinarith)
    have hcast : (B1a.card : ℝ) ≤ (⌊(X : ℝ) * E⌋₊ : ℝ) + 1 - (X : ℝ) := by
      have h1 : (B1a.card : ℝ) ≤ ((⌊(X : ℝ) * E⌋₊ + 1 - X : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hfl : (⌊(X : ℝ) * E⌋₊ : ℝ) ≤ (X : ℝ) * E := Nat.floor_le (by positivity)
    have hE1 : E - 1 ≤ 2 / (L.H j : ℝ) := exp_one_div_sub_one_le (L.hH_pos j)
    have hmul : (X : ℝ) * (E - 1) ≤ 2 * (X : ℝ) / (L.H j : ℝ) := by
      calc (X : ℝ) * (E - 1) ≤ (X : ℝ) * (2 / (L.H j : ℝ)) := by gcongr
        _ = 2 * (X : ℝ) / (L.H j : ℝ) := by ring
    linarith
  have hB1b_card : (B1b.card : ℝ) ≤ 12 * (X : ℝ) / (L.H j : ℝ) + (X : ℝ) / (L.P j : ℝ) := by
    have hsub : B1b ⊆ Finset.Icc ⌈4 * (X : ℝ) / E⌉₊ ⌊4 * (X : ℝ) * E⌋₊ := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
    have hle : B1b.card ≤ ⌊4 * (X : ℝ) * E⌋₊ + 1 - ⌈4 * (X : ℝ) / E⌉₊ :=
      (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    rcases lt_or_ge (⌊4 * (X : ℝ) * E⌋₊ + 1) ⌈4 * (X : ℝ) / E⌉₊ with hlt | hge
    · have : B1b.card = 0 := by omega
      rw [this, Nat.cast_zero]; positivity
    · have hcast : (B1b.card : ℝ) ≤ (⌊4 * (X : ℝ) * E⌋₊ : ℝ) + 1 - (⌈4 * (X : ℝ) / E⌉₊ : ℝ) := by
        have h1 : (B1b.card : ℝ) ≤ ((⌊4 * (X : ℝ) * E⌋₊ + 1 - ⌈4 * (X : ℝ) / E⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast hle
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have hfl : (⌊4 * (X : ℝ) * E⌋₊ : ℝ) ≤ 4 * (X : ℝ) * E := Nat.floor_le (by positivity)
      have hcl : 4 * (X : ℝ) / E ≤ (⌈4 * (X : ℝ) / E⌉₊ : ℝ) := Nat.le_ceil _
      have hE1 : E - 1 ≤ 2 / (L.H j : ℝ) := exp_one_div_sub_one_le (L.hH_pos j)
      have hE2 : 1 - E⁻¹ ≤ 1 / (L.H j : ℝ) := one_sub_inv_exp_one_div_le (L.H j)
      have hEdiff : 4 * (X : ℝ) * E - 4 * (X : ℝ) / E ≤ 12 * (X : ℝ) / (L.H j : ℝ) := by
        have hrew : 4 * (X : ℝ) * E - 4 * (X : ℝ) / E = 4 * (X : ℝ) * ((E - 1) + (1 - E⁻¹)) := by
          rw [div_eq_mul_inv]; ring
        rw [hrew]
        calc
          4 * (X : ℝ) * ((E - 1) + (1 - E⁻¹))
            ≤ 4 * (X : ℝ) * (2 / (L.H j : ℝ) + 1 / (L.H j : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 12 * (X : ℝ) / (L.H j : ℝ) := by ring
      linarith
  have hB2_card : (B2.card : ℝ) ≤ 24 * (X : ℝ) / (L.P j : ℝ) := by
    let Ps := (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime
    have hsub : B2 ⊆ Ps.biUnion fun q ↦ (Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·) := by
      intro n hn
      simp only [B2, Ps, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hn ⊢
      obtain ⟨hnIcc, q, hqp, hPq, hqQ, hq2⟩ := hn
      exact ⟨q, ⟨⟨hPq, hqQ⟩, hqp⟩, hnIcc, hq2⟩
    have hnat : B2.card ≤ ∑ q ∈ Ps, #((Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (B2.card : ℝ) ≤ ∑ q ∈ Ps, (#((Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·)) : ℝ) := by
        exact_mod_cast hnat
      _ ≤ ∑ q ∈ Ps, (12 * (X : ℝ)) / ((q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq2_1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (Finset.mem_filter.mp hq).2.pos
        simpa [Nat.cast_mul, Nat.cast_pow] using card_multiples_Icc_le (12 * X) (q ^ 2) hq2_1
      _ = 12 * (X : ℝ) * ∑ q ∈ Ps, (1 : ℝ) / ((q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 12 * (X : ℝ) * (2 / (L.P j : ℝ)) := by
        gcongr
        exact prime_recip_sq_sum_le (L.P j) (L.Q j) (by have := L.hP_ge j; omega)
      _ = 24 * (X : ℝ) / (L.P j : ℝ) := by ring
  have hB3_card : (B3.card : ℝ) ≤ 24 * (X : ℝ) / (L.H j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) :=
    card_div_by_window_le (L.hH_pos j) (L.hP_ge j) hX16 hP_le_X4
  have hB4_card : (B4.card : ℝ) ≤ 24 * (X : ℝ) / (L.H j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) :=
    card_div_by_window_le (L.hH_pos j) (L.hP_ge j) (by linarith) hP_le_X2
  have hDiff_card :
      (Diff.card : ℝ) ≤ 266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ) := by
    have hnat : Diff.card ≤ B1a.card + B1b.card + B2.card + B3.card + B4.card := by
      calc
        Diff.card ≤ (B1a ∪ (B1b ∪ (B2 ∪ (B3 ∪ B4)))).card := Finset.card_le_card hDiff_sub
        _ ≤ B1a.card + (B1b ∪ (B2 ∪ (B3 ∪ B4))).card := Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2 ∪ (B3 ∪ B4)).card) := by gcongr; exact Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2.card + (B3 ∪ B4).card)) := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2.card + (B3.card + B4.card))) := by
            gcongr; exact Finset.card_union_le _ _
        _ = B1a.card + B1b.card + B2.card + B3.card + B4.card := by omega
    have hcast : (Diff.card : ℝ) ≤
        (B1a.card : ℝ) + (B1b.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
      exact_mod_cast hnat
    have hHsum : 2 * (X : ℝ) / (L.H j : ℝ) + 12 * (X : ℝ) / (L.H j : ℝ) +
        24 * (X : ℝ) / (L.H j : ℝ) + 24 * (X : ℝ) / (L.H j : ℝ) =
        62 * (X : ℝ) / (L.H j : ℝ) := by ring
    have hPsum : (X : ℝ) / (L.P j : ℝ) + (X : ℝ) / (L.P j : ℝ) + 24 * (X : ℝ) / (L.P j : ℝ) +
        120 * (X : ℝ) / (L.P j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) =
        266 * (X : ℝ) / (L.P j : ℝ) := by ring
    have h62 : (62 : ℝ) * (X : ℝ) / (L.H j : ℝ) ≤ 266 * (X : ℝ) / (L.H j : ℝ) := by
      gcongr; norm_num
    have hring :
        266 * (X : ℝ) / (L.H j : ℝ) + 266 * (X : ℝ) / (L.P j : ℝ) =
          266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ) := by ring
    linarith
  -- Bound the L² sum over Finset.Icc 1 (12 * X) by Diff.card / X^2
  calc
    ∑ n ∈ Finset.Icc 1 (12 * X),
        ‖(((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)‖ ^ 2
      = ∑ n ∈ Diff, ((gGood L n - cApprox L j n) / (n : ℝ)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        by_cases h : gGood L n = cApprox L j n
        · simp [h]
        · rw [ite_eq_left h]
    _ ≤ ∑ _n ∈ Diff, (1 / (X : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hdiff_abs : |gGood L n - cApprox L j n| ≤ 1 := by
          rw [abs_le]
          have hg0 := gGood_nonneg L n
          have hg1 := gGood_le_one L n
          have hc0 := cApprox_nonneg L j n
          have hc1 := cApprox_le_one L hε0 hε1 hX16 j n
          constructor <;> linarith
        have hn_geX := hDiff_geX n hn
        have hdiv : |(gGood L n - cApprox L j n) / (n : ℝ)| ≤ 1 / (X : ℝ) := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
          exact div_le_div₀ zero_le_one hdiff_abs hXpos hn_geX
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        simpa [sq_abs, div_pow] using hsq
    _ = (Diff.card : ℝ) / (X : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ)) / (X : ℝ) ^ 2 := by gcongr
    _ = 266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ) := by
        field_simp [hXpos.ne']

private lemma dirPolyReal_gGood_eq_dirPoly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hX : 1 ≤ X) (t : ℝ) :
    dirPolyReal (gGood L) X t =
      dirPoly (fun n ↦ ((gGood L n / (n : ℝ) : ℝ) : ℂ)) (12 * X) t := by
  unfold dirPolyReal dirPoly
  have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (12 * X) :=
    Finset.Icc_subset_Icc hX (by omega)
  rw [← Finset.sum_subset hsub]
  intro n _ hnot
  have hg0 : gGood L n = 0 := by
    unfold gGood; rw [ite_eq_right]; intro h; exact hnot h.1
  simp [hg0]

/- ### Section 4: Partial-Injection LCM Lemma for Prime Tuples -/

private lemma exists_partial_inj_lcm :
    ∀ {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, (p i).Prime) → (∀ j, (q j).Prime) →
      ∃ f : Fin m → Option (Fin n),
        (∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂) ∧
        (∀ i j, f i = some j → p i = q j) ∧
        Nat.lcm (∏ i, p i) (∏ j, q j) =
          (∏ i, p i) * ∏ j ∈ Finset.univ.filter (fun j ↦ ∀ i, f i ≠ some j), q j := by
  intro m
  induction m with
  | zero =>
    intro n p q _ _
    refine ⟨Fin.elim0, fun i₁ ↦ i₁.elim0, fun i ↦ i.elim0, ?_⟩
    simp
  | succ m ih =>
    intro n p q hp hq
    let p' : Fin m → ℕ := fun i ↦ p i.castSucc
    obtain ⟨f', hf'_inj, hf'_eq, hf'_lcm⟩ := ih p' q (fun i ↦ hp i.castSucc) hq
    let r : ℕ := p (Fin.last m)
    have hr : r.Prime := hp (Fin.last m)
    let U' : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∀ i : Fin m, f' i ≠ some j)
    let P' : ℕ := ∏ i : Fin m, p' i
    let Q : ℕ := ∏ j : Fin n, q j
    have hP'_prod : (∏ i : Fin (m + 1), p i) = P' * r := Fin.prod_univ_castSucc p
    have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ (hp i.castSucc).pos
    by_cases hmatch : ∃ j₀ ∈ U', q j₀ = r
    · obtain ⟨j₀, hj₀_U', hqj₀⟩ := hmatch
      have hj₀_free : ∀ i : Fin m, f' i ≠ some j₀ := (Finset.mem_filter.mp hj₀_U').2
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' (some j₀)
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h1
          subst hj
          exact absurd h2 (hj₀_free a₂)
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h2
          subst hj
          exact absurd h1 (hj₀_free a₁)
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij
          simp only [f, Fin.snoc_last] at hij
          have hj : j₀ = j := Option.some.inj hij
          subst hj
          exact hqj₀.symm
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U'.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, U']
        constructor
        · intro h
          refine ⟨?_, fun i ↦ by simpa [f] using h i.castSucc⟩
          intro hj
          subst hj
          exact h (Fin.last m) (by simp [f])
        · rintro ⟨hne, hrest⟩ i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f, Ne.symm hne]
          · simpa [f] using hrest a
      have hU'_prod : (∏ j ∈ U', q j) = r * ∏ j ∈ U'.erase j₀, q j := by
        rw [← Finset.mul_prod_erase U' q hj₀_U', hqj₀]
      have hlcm_eq : Nat.lcm (P' * r) Q = Nat.lcm P' Q := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd ?_ (Nat.dvd_lcm_right P' Q)
          rw [hf'_lcm, hU'_prod]
          exact ⟨∏ j ∈ U'.erase j₀, q j, by ring⟩
        · exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
            (Nat.dvd_lcm_right _ _)
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq, hf'_lcm, hU'_prod]
      ring
    · push Not at hmatch
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' none
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 _; simp [f] at h1
        · intro _ h2; simp [f] at h2
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij; simp [f] at hij
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U' := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U']
        constructor
        · intro h i
          simpa [f] using h i.castSucc
        · intro h i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f]
          · simpa [f] using h a
      let M : ℕ := ∏ j ∈ U', q j
      have hcop : Nat.Coprime r M := by
        refine Nat.Coprime.prod_right fun j hj ↦ ?_
        exact (Nat.coprime_primes hr (hq j)).mpr (Ne.symm (hmatch j hj))
      have hlcm_eq : Nat.lcm (P' * r) Q = (P' * r) * M := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd (dvd_mul_right _ _) ?_
          have hQ_dvd : Q ∣ P' * M := by
            rw [← hf'_lcm]
            exact Nat.dvd_lcm_right P' Q
          exact hQ_dvd.trans ⟨r, by ring⟩
        · have hPr_dvd : P' * r ∣ Nat.lcm (P' * r) Q := Nat.dvd_lcm_left _ _
          obtain ⟨t, ht⟩ := hPr_dvd
          have hPM_dvd : P' * M ∣ Nat.lcm (P' * r) Q := by
            rw [← hf'_lcm]
            exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
              (Nat.dvd_lcm_right _ _)
          rw [ht] at hPM_dvd
          have hM_dvd_rt : M ∣ r * t := by
            have h1 : P' * M ∣ P' * (r * t) := by
              simpa [mul_assoc] using hPM_dvd
            exact (Nat.mul_dvd_mul_iff_left hP'_pos).mp h1
          have hM_dvd_t : M ∣ t := hcop.symm.dvd_of_dvd_mul_left hM_dvd_rt
          obtain ⟨s, rfl⟩ := hM_dvd_t
          exact ⟨s, by rw [ht]; ring⟩
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq]

private lemma sum_prod_piFinset {R : Type*} [CommSemiring R] {k : ℕ} (S : Finset ℕ)
    (g : Fin k → ℕ → R) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ j : Fin k, g j (q j) =
      ∏ j : Fin k, ∑ r ∈ S, g j r := by
  have h1 : (∏ j : Fin k, ∑ r ∈ S, g j r) = ∏ j : Fin k, ∑ r : S, g j r.1 :=
    Finset.prod_congr rfl fun j _ ↦ (Finset.sum_coe_sort S (g j)).symm
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun (q : Fin k → S) _ (j : Fin k) ↦ (q j).1) ?_ ?_ ?_ ?_
  · intro q _
    exact Fintype.mem_piFinset.mpr fun j ↦ (q j).2
  · intro q₁ _ q₂ _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro q hq
    refine ⟨fun j ↦ ⟨q j, Fintype.mem_piFinset.mp hq j⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma sum_inv_lcm_prime_tuples_le (k : ℕ) (S : Finset ℕ)
    (hS_prime : ∀ r ∈ S, r.Prime)
    (hS_sum : ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ≤ 1) :
    let Sk := Fintype.piFinset fun _ : Fin k ↦ S
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ k := by
  open scoped Classical in
  intro Sk
  let Pinj : Finset (Fin k → Option (Fin k)) :=
    Finset.univ.filter fun f ↦ ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂
  let U : (Fin k → Option (Fin k)) → Finset (Fin k) :=
    fun f ↦ Finset.univ.filter fun j ↦ ∀ i : Fin k, f i ≠ some j
  -- Pointwise bound: sum over all partial injections dominates the single witness
  have hpt : ∀ p ∈ Sk, ∀ q ∈ Sk,
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
        ∑ f ∈ Pinj,
          if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0 := by
    intro p hp q hq
    have hp_prime : ∀ i, (p i).Prime := fun i ↦ hS_prime (p i) (Fintype.mem_piFinset.mp hp i)
    have hq_prime : ∀ j, (q j).Prime := fun j ↦ hS_prime (q j) (Fintype.mem_piFinset.mp hq j)
    obtain ⟨f₀, hf₀_inj, hf₀_eq, hf₀_lcm⟩ := exists_partial_inj_lcm p q hp_prime hq_prime
    have hf₀_mem : f₀ ∈ Pinj := Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀_inj⟩
    calc
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
        = (if (∀ i j, f₀ i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f₀, (q j : ℝ))
          else 0) := by
            rw [ite_eq_left hf₀_eq, hf₀_lcm]
            push_cast
            rfl
      _ ≤ ∑ f ∈ Pinj,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
            else 0) :=
          Finset.single_le_sum
            (f := fun f ↦ if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ)) else 0)
            (fun f _ ↦ by split_ifs <;> positivity) hf₀_mem
  -- For fixed f ∈ Pinj and p ∈ Sk, the sum over q ∈ Sk is ≤ 1 / ∏ i, p i
  have hinner : ∀ f ∈ Pinj, ∀ p ∈ Sk,
      ∑ q ∈ Sk,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
        else 0) ≤
        (1 : ℝ) / (∏ i, (p i : ℝ)) := by
    intro f hf p hp
    have hf_inj := (Finset.mem_filter.mp hf).2
    let g : Fin k → ℕ → ℝ := fun j r ↦
      if h : ∃ i, f i = some j then (if r = p h.choose then 1 else 0)
      else (1 : ℝ) / (r : ℝ)
    have hprod_eq : ∀ q : Fin k → ℕ,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
        else 0) = ∏ j : Fin k, g j (q j) := by
      intro q
      by_cases hcond : ∀ i j, f i = some j → p i = q j
      · rw [ite_eq_left hcond, one_div, ← Finset.prod_inv_distrib]
        have hsplit : (∏ j : Fin k, g j (q j)) =
            (∏ j ∈ U f, g j (q j)) * ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have h1 : ∏ j ∈ U f, g j (q j) = ∏ j ∈ U f, ((q j : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hno : ¬ ∃ i, f i = some j := by
            push Not
            exact (Finset.mem_filter.mp hj).2
          simp [g, hno, one_div]
        have h2 : ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hex : ∃ i, f i = some j := by
            have hnot := (Finset.mem_sdiff.mp hj).2
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_not] at hnot
            exact hnot
          have hEq : q j = p hex.choose := (hcond hex.choose j hex.choose_spec).symm
          simp [g, hex, hEq]
        rw [h1, h2, mul_one]
      · rw [ite_eq_right hcond]
        push Not at hcond
        obtain ⟨i, j, hij, hne⟩ := hcond
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hex : ∃ i', f i' = some j := ⟨i, hij⟩
        have hch : hex.choose = i := hf_inj hex.choose i j hex.choose_spec hij
        have hne' : q j ≠ p hex.choose := by rw [hch]; exact Ne.symm hne
        simp [g, hex, hne']
    have hq_sum_le :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
          else 0) ≤ 1 := by
      simp_rw [hprod_eq]
      rw [sum_prod_piFinset S g]
      calc
        ∏ j : Fin k, ∑ r ∈ S, g j r
          ≤ ∏ _j : Fin k, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun r _ ↦ ?_) fun j _ ↦ ?_
            · dsimp only [g]
              split_ifs <;> positivity
            · by_cases hex : ∃ i, f i = some j
              · have hmem : p hex.choose ∈ S := Fintype.mem_piFinset.mp hp hex.choose
                have hsum1 : ∑ r ∈ S, g j r = 1 := by
                  simp only [g, dite_eq_left hex]
                  rw [Finset.sum_ite_eq' S (p hex.choose), ite_eq_left hmem]
                exact hsum1.le
              · have hsumS : ∑ r ∈ S, g j r = ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
                  refine Finset.sum_congr rfl fun r _ ↦ by simp [g, hex]
                rw [hsumS]
                exact hS_sum
        _ = 1 := by simp
    have hfactor :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) =
        ((1 : ℝ) / (∏ i, (p i : ℝ))) *
          ∑ q ∈ Sk,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor]
    have hPpos : 0 ≤ (1 : ℝ) / (∏ i, (p i : ℝ)) := by positivity
    calc
      ((1 : ℝ) / (∏ i, (p i : ℝ))) * _ ≤ ((1 : ℝ) / (∏ i, (p i : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hq_sum_le hPpos
      _ = (1 : ℝ) / (∏ i, (p i : ℝ)) := mul_one _
  -- Sum over p ∈ Sk of 1 / ∏ i, p i is ≤ 1
  have hp_sum_le : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) ≤ 1 := by
    have hprod : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) =
        ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
      rw [← sum_prod_piFinset S (fun (_ : Fin k) (r : ℕ) ↦ (1 : ℝ) / (r : ℝ))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [one_div]
    rw [hprod]
    calc
      ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ)
        ≤ ∏ _i : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun _ _ ↦ hS_sum
      _ = 1 := by simp
  -- Card of Pinj is ≤ (k + 1)^k
  have hPinj_card : (Pinj.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
    have h1 : Pinj.card ≤ Fintype.card (Fin k → Option (Fin k)) :=
      Finset.card_le_univ Pinj
    have h2 : Fintype.card (Fin k → Option (Fin k)) = (k + 1) ^ k := by
      simp [Fintype.card_option, Fintype.card_fin]
    exact_mod_cast (h1.trans_eq h2)
  -- Assemble the full sum bound
  calc
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
      ≤ ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpt p hp q hq
    _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) := by
        calc
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
              (if (∀ i j, f i = some j → p i = q j) then
                (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
              else 0)
            = ∑ p ∈ Sk, ∑ f ∈ Pinj, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_comm
    _ ≤ ∑ _f ∈ Pinj, (1 : ℝ) := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        exact (Finset.sum_le_sum fun p hp ↦ hinner f hf p hp).trans hp_sum_le
    _ = (Pinj.card : ℝ) := by simp
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ k := hPinj_card

/- ### Section 5: Scale-by-Scale Ramaré Bounds and `integral_T_and_U_split` -/

private lemma continuous_dirPoly_local (a : ℕ → ℂ) (N : ℕ) : Continuous (dirPoly a N) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun _ _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma continuous_R_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Continuous (R_poly L j v) := by
  unfold R_poly
  refine continuous_finsetSum _ fun _ _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma setIntegral_le_intervalIntegral_zero {S : Set ℝ} {T₁ Tmax : ℝ}
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hS : S ⊆ Set.Icc T₁ Tmax)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    ∫ t in S, f t ≤ ∫ t in (0 : ℝ)..Tmax, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : S ⊆ Set.Ioc 0 Tmax := fun t ht ↦ by
    have hIcc := hS ht
    exact ⟨by linarith [hIcc.1], hIcc.2⟩
  exact MeasureTheory.setIntegral_mono_set
    ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf_nn)
    (Filter.Eventually.of_forall hsub)

private lemma dirPoly_sub (a b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    dirPoly a N t - dirPoly b N t = dirPoly (fun n ↦ a n - b n) N t := by
  unfold dirPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma ramare_error_integral_le {X : ℕ} {ε αTop T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (j : Fin L.J) :
    ∫ t in T_set L T₁ Tmax j,
      ‖dirPolyReal (gGood L) X t - ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
      3458 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) := by
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  let coeff : ℕ → ℂ := fun n ↦ (((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)
  have heq : ∀ t : ℝ,
      dirPolyReal (gGood L) X t - ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
        dirPoly coeff (12 * X) t := by
    intro t
    rw [dirPolyReal_gGood_eq_dirPoly L hX1 t, sum_Q_mul_R_eq_dirPoly L hε0 hε1 hX16 j t,
      dirPoly_sub]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    dsimp only [coeff]
    push_cast
    ring
  simp_rw [heq]
  have hsub : T_set L T₁ Tmax j ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  have hle1 : ∫ t in T_set L T₁ Tmax j, ‖dirPoly coeff (12 * X) t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..Tmax, ‖dirPoly coeff (12 * X) t‖ ^ 2 :=
    setIntegral_le_intervalIntegral_zero hT₁ hT hsub
      (((continuous_dirPoly_local coeff (12 * X)).norm).pow 2) (fun _ ↦ sq_nonneg _)
  have hle2 := hmvt Tmax (12 * X) coeff (by linarith) (by omega)
  have hl2 := ramare_error_l2_sum_le L hε0 hε1 hX16 j
  have hT_bound : Tmax + ((12 * X : ℕ) : ℝ) ≤ 13 * (X : ℝ) := by
    push_cast; linarith
  calc
    ∫ t in T_set L T₁ Tmax j, ‖dirPoly coeff (12 * X) t‖ ^ 2
      ≤ ∫ t in (0 : ℝ)..Tmax, ‖dirPoly coeff (12 * X) t‖ ^ 2 := hle1
    _ ≤ C_mvt * (Tmax + ((12 * X : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 (12 * X), ‖coeff n‖ ^ 2 := hle2
    _ ≤ C_mvt * (13 * (X : ℝ)) *
          (266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hT_bound hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 3458 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) := by
        field_simp [hXpos.ne']
        ring

private lemma R_poly_jZero_integral_le {X : ℕ} {ε αTop T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax)
    (hTQ0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ))
    {v : ℕ} (hv : v ∈ sliceRange L L.jZero) :
    ∫ t in (0 : ℝ)..Tmax, ‖R_poly L L.jZero v t‖ ^ 2 ≤ 20 * C_mvt := by
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set qv : ℝ := sliceEndpoint L L.jZero v
  obtain ⟨hP_qv, hqv_Q⟩ := sliceEndpoint_bounds L L.jZero hv
  have hqv_ge4 : (4 : ℝ) ≤ qv := (by exact_mod_cast L.hP_ge L.jZero : (4 : ℝ) ≤ (L.P L.jZero : ℝ)).trans hP_qv
  have hqv_pos : (0 : ℝ) < qv := by linarith
  have hT_qv : Tmax * qv ≤ (X : ℝ) :=
    (mul_le_mul_of_nonneg_left hqv_Q (by linarith)).trans hTQ0
  have hT_le_div : Tmax ≤ (X : ℝ) / qv := (le_div_iff₀ hqv_pos).mpr hT_qv
  let Mv : ℕ := ⌊4 * (X : ℝ) / qv⌋₊
  have hMv_ge1 : 1 ≤ Mv := by
    have h4 : (4 : ℝ) ≤ 4 * (X : ℝ) / qv := by
      have : (1 : ℝ) ≤ (X : ℝ) / qv := by linarith
      rw [mul_div_assoc]
      linarith
    have : 4 ≤ Mv := Nat.le_floor h4
    omega
  have hMv_le4X : Mv ≤ 4 * X := by
    have h1 : (Mv : ℝ) ≤ 4 * (X : ℝ) / qv := Nat.floor_le (by positivity)
    have h2 : 4 * (X : ℝ) / qv ≤ (X : ℝ) := by
      rw [div_le_iff₀ hqv_pos]; nlinarith
    have h3 : (Mv : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  let aR : ℕ → ℂ := fun m ↦ ((rCoeff L L.jZero v m / (m : ℝ) : ℝ) : ℂ)
  have hR_eq : ∀ t : ℝ, R_poly L L.jZero v t = dirPoly aR Mv t := by
    intro t
    unfold R_poly dirPoly
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMv_le4X) ?_
    intro m hm hnot
    have hm_gt : Mv < m := by
      simp only [Finset.mem_Icc] at hm hnot
      omega
    have hm_gt_real : 4 * (X : ℝ) / qv < (m : ℝ) := by
      have h1 : 4 * (X : ℝ) / qv < (Mv : ℝ) + 1 := Nat.lt_floor_add_one (4 * (X : ℝ) / qv)
      have h2 : (Mv : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm_gt
      linarith
    have hr0 : rCoeff L L.jZero v m = 0 := by
      by_contra hne
      have hmhi := (rCoeff_ne_zero_bounds L L.jZero v m hne).2
      linarith
    simp [aR, hr0]
  simp_rw [hR_eq]
  have hmvt_app := hmvt Tmax Mv aR (by linarith) hMv_ge1
  have hl2 : ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2 ≤ 4 * qv / (X : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 Mv, (qv / (X : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          dsimp only [aR]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          by_cases hr0 : rCoeff L L.jZero v m = 0
          · simp [hr0]; positivity
          · obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L L.jZero v m hr0
            have hr_nn := rCoeff_nonneg L L.jZero v m
            have hr_le1 := rCoeff_le_one L hε0 hε1 hX16 L.jZero hv m
            have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hXpos hqv_pos) hmlo
            have hdiv : rCoeff L L.jZero v m / (m : ℝ) ≤ qv / (X : ℝ) := by
              calc
                rCoeff L L.jZero v m / (m : ℝ)
                  ≤ 1 / ((X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one hr_le1 (div_pos hXpos hqv_pos) hmlo
                _ = qv / (X : ℝ) := by field_simp [hXpos.ne', hqv_pos.ne']
            exact pow_le_pow_left₀ (by positivity) hdiv 2
      _ = (Mv : ℝ) * (qv / (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (4 * (X : ℝ) / qv) * (qv / (X : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)
      _ = 4 * qv / (X : ℝ) := by field_simp [hXpos.ne', hqv_pos.ne']
  have hT_Mv : Tmax + (Mv : ℝ) ≤ 5 * (X : ℝ) / qv := by
    have hfl : (Mv : ℝ) ≤ 4 * (X : ℝ) / qv := Nat.floor_le (by positivity)
    have hsum : (X : ℝ) / qv + 4 * (X : ℝ) / qv = 5 * (X : ℝ) / qv := by ring
    linarith
  calc
    ∫ t in (0 : ℝ)..Tmax, ‖dirPoly aR Mv t‖ ^ 2
      ≤ C_mvt * (Tmax + (Mv : ℝ)) * ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2 := hmvt_app
    _ ≤ C_mvt * (5 * (X : ℝ) / qv) * (4 * qv / (X : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hT_Mv hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 20 * C_mvt := by field_simp [hXpos.ne', hqv_pos.ne']; ring

private lemma main_term_jZero_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax)
    (hTQ0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut) :
    ∫ t in T_set L T₁ Tmax L.jZero,
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
      20 * C_mvt * ρ := by
  let S := T_set L T₁ Tmax L.jZero
  have hS_sub : S ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  have hP0_pos : (0 : ℝ) < (L.P L.jZero : ℝ) := by
    exact_mod_cast (show 0 < L.P L.jZero by have := L.hP_ge L.jZero; omega)
  have hα0_pos : 0 < L.α L.jZero := L.hα_pos L.jZero
  have hpt : ∀ t ∈ S,
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
        ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
    intro t ht
    have hsmall : IsSmallAtScale L L.jZero t := ht.2.1
    have h1 : ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ≤
        ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖ := by
      calc
        ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖
          ≤ ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t * R_poly L L.jZero v t‖ :=
            norm_sum_le _ _
        _ = ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖ := by
            refine Finset.sum_congr rfl fun v _ ↦ norm_mul _ _
    have h2 : (∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 ≤
        ((sliceRange L L.jZero).card : ℝ) *
          ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := sliceRange L L.jZero)
        (f := fun v ↦ ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖)
    have h3 : ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 ≤
        (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [mul_pow]
      have hQle : ‖Q_poly L L.jZero v t‖ ≤ (L.P L.jZero : ℝ) ^ (-(L.α L.jZero)) := by
        calc
          ‖Q_poly L L.jZero v t‖ ≤ (sliceEndpoint L L.jZero v) ^ (-(L.α L.jZero)) := hsmall v hv
          _ ≤ (L.P L.jZero : ℝ) ^ (-(L.α L.jZero)) :=
              Real.rpow_le_rpow_of_nonpos hP0_pos (sliceEndpoint_bounds L L.jZero hv).1 (by linarith)
      have hQsq : ‖Q_poly L L.jZero v t‖ ^ 2 ≤ (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) := by
        calc
          ‖Q_poly L L.jZero v t‖ ^ 2
            ≤ ((L.P L.jZero : ℝ) ^ (-(L.α L.jZero))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQle 2
          _ = (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP0_pos.le]; congr 1; push_cast; ring
      exact mul_le_mul_of_nonneg_right hQsq (sq_nonneg _)
    calc
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2
        ≤ (∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((sliceRange L L.jZero).card : ℝ) *
            ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 := h2
      _ ≤ ((sliceRange L L.jZero).card : ℝ) *
            ((L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
              ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
            ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by ring
  have hcont_lhs : Continuous (fun t ↦
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2) := by
    have hsum : Continuous (fun t ↦
        ∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t) :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L L.jZero v).mul (continuous_R_poly L L.jZero v)
    exact (hsum.norm).pow 2
  have hcont_R : ∀ v : ℕ, Continuous (fun t ↦ ‖R_poly L L.jZero v t‖ ^ 2) :=
    fun v ↦ ((continuous_R_poly L L.jZero v).norm).pow 2
  have hcont_rhs : Continuous (fun t ↦
      ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
        ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun v _ ↦ hcont_R v)
  have hint_mono :
      ∫ t in S, ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
        ∫ t in S, ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on
      (hcont_lhs.integrableOn_Icc.mono_set hS_sub)
      (hcont_rhs.integrableOn_Icc.mono_set hS_sub)
      (T_set_measurable L T₁ Tmax L.jZero) hpt
  have hint_pull :
      ∫ t in S, ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 =
        ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_finsetSum _ fun v _ ↦ (hcont_R v).integrableOn_Icc.mono_set hS_sub
  have hsum_R : ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 ≤
      ((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt) := by
    calc
      ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2
        ≤ ∑ _v ∈ sliceRange L L.jZero, (20 * C_mvt) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact (setIntegral_le_intervalIntegral_zero hT₁ hT hS_sub (hcont_R v)
            (fun _ ↦ sq_nonneg _)).trans
            (R_poly_jZero_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTQ0 hv)
      _ = ((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sq : ((sliceRange L L.jZero).card : ℝ) ^ 2 ≤
      (L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 := by
    have h1 := sliceRange_card_le L L.jZero
    have h2 : ((sliceRange L L.jZero).card : ℝ) ^ 2 ≤ (L.sliceFactor L.jZero) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    simpa [ScaleLadder.sliceFactor, mul_pow] using h2
  calc
    ∫ t in S, ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2
      ≤ ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 := by
        rw [← hint_pull]; exact hint_mono
    _ ≤ ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          (((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt)) := by
        exact mul_le_mul_of_nonneg_left hsum_R (by positivity)
    _ = 20 * C_mvt * (((sliceRange L L.jZero).card : ℝ) ^ 2 *
          (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero))) := by ring
    _ ≤ 20 * C_mvt * ((L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 *
          (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero))) := by
        gcongr
    _ ≤ 20 * C_mvt * ρ := by
        exact mul_le_mul_of_nonneg_left hB.hL1_slice (by positivity)

private lemma Q_poly_pow_eq_sum_piFinset {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (w k : ℕ) (t : ℝ) :
    (Q_poly L j w t) ^ k =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ primesInSlice L j w),
        ((1 / ((∏ i : Fin k, p i : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) : ℂ)) := by
  have hpow : (Q_poly L j w t) ^ k = ∏ _i : Fin k, Q_poly L j w t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  unfold Q_poly
  rw [← sum_prod_piFinset (primesInSlice L j w)
    (fun (_ : Fin k) (q : ℕ) ↦ ((1 / (q : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hpos : ∀ i : Fin k, ((p i : ℕ) : ℝ) ≠ 0 := fun i ↦ by
    have hprime : (p i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.1
    exact_mod_cast hprime.ne_zero
  congr 1
  · rw [← Complex.ofReal_prod]
    congr 1
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [one_div]
  · congr 1
    rw [← Finset.mul_sum, Nat.cast_prod, Real.log_prod (fun i _ ↦ hpos i), Complex.ofReal_sum]

private lemma R_mul_Q_pow_integral_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    (j : Fin L.J) (hj : 0 < j.val)
    {v w : ℕ} (hv : v ∈ sliceRange L j)
    (hw : w ∈ sliceRange L ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    let k : ℕ := ⌊Real.log (sliceEndpoint L j v) / Real.log (sliceEndpoint L j' w)⌋₊ + 1
    ∫ t in (0 : ℝ)..Tmax, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2 ≤
      52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
  open scoped Classical in
  intro j' k
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hj'_lt : j' < j := by
    change j.val - 1 < j.val; omega
  set qv : ℝ := sliceEndpoint L j v
  set qw : ℝ := sliceEndpoint L j' w
  obtain ⟨hPj_qv, hqv_Qj⟩ := sliceEndpoint_bounds L j hv
  obtain ⟨hPj'_qw, hqw_Qj'⟩ := sliceEndpoint_bounds L j' hw
  have hQj'_lt_Pj : (L.Q j' : ℝ) < (L.P j : ℝ) := by exact_mod_cast L.hdisj j' j hj'_lt
  have hPj'_ge4 : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
  have hqw_ge4 : (4 : ℝ) ≤ qw := hPj'_ge4.trans hPj'_qw
  have hqw_pos : (0 : ℝ) < qw := by linarith
  have hqv_ge4 : (4 : ℝ) ≤ qv := (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans hPj_qv
  have hqv_pos : (0 : ℝ) < qv := by linarith
  have hlog_Pj'_gt1 : 1 < Real.log (L.P j' : ℝ) := log_P_gt_one L j'
  have hlog_qw_gt1 : 1 < Real.log qw := hlog_Pj'_gt1.trans_le (Real.log_le_log (by linarith) hPj'_qw)
  have hlog_qw_pos : 0 < Real.log qw := by linarith
  have hlog_qv_gt1 : 1 < Real.log qv :=
    (log_P_gt_one L j).trans_le (Real.log_le_log (by linarith) hPj_qv)
  have hk_le_kMax : k ≤ L.stepKMaxQ j hj := by
    dsimp only [k, ScaleLadder.stepKMaxQ]
    have hdiv : Real.log qv / Real.log qw ≤ Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ) := by
      exact div_le_div₀ (by linarith [log_Q_gt_one L j]) (Real.log_le_log hqv_pos hqv_Qj)
        (by linarith) (Real.log_le_log (by linarith) hPj'_qw)
    exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1
  have hk_le_Hj' : k ≤ L.H j' := hk_le_kMax.trans (hB.hstep_kQ j hj)
  -- Key sandwich: qv < qw ^ k ≤ qv * (L.Q j')
  have hqv_lt_qwk : qv < qw ^ k := by
    have hlt : Real.log qv / Real.log qw < (k : ℝ) := by
      dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
    have hlt_log : Real.log qv < (k : ℝ) * Real.log qw := (div_lt_iff₀ hlog_qw_pos).mp hlt
    rw [← Real.log_pow] at hlt_log
    exact (Real.log_lt_log_iff hqv_pos (pow_pos hqw_pos k)).mp hlt_log
  have hqwk_le : qw ^ k ≤ qv * (L.Q j' : ℝ) := by
    have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
      Nat.floor_le (by positivity)
    have hle_log : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log qw ≤ Real.log qv :=
      (le_div_iff₀ hlog_qw_pos).mp hfl
    rw [← Real.log_pow] at hle_log
    have hpow_le : qw ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv :=
      (Real.log_le_log_iff (pow_pos hqw_pos _) hqv_pos).mp hle_log
    calc
      qw ^ k = qw ^ ⌊Real.log qv / Real.log qw⌋₊ * qw := by dsimp only [k]; rw [pow_succ]
      _ ≤ qv * (L.Q j' : ℝ) := mul_le_mul hpow_le hqw_Qj' hqw_pos.le hqv_pos.le
  set S : Finset ℕ := primesInSlice L j' w
  set Sk : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ S
  have hexp_k_lt3 : Real.exp ((k : ℝ) / (L.H j' : ℝ)) < 3 := by
    have hHpos : (0 : ℝ) < (L.H j' : ℝ) := by exact_mod_cast L.hH_pos j'
    have hle1 : (k : ℝ) / (L.H j' : ℝ) ≤ 1 :=
      (div_le_one hHpos).mpr (by exact_mod_cast hk_le_Hj')
    have := Real.exp_le_exp.mpr hle1
    linarith [Real.exp_one_lt_d9]
  have hd_bounds : ∀ p ∈ Sk,
      qv < ((∏ i : Fin k, p i : ℕ) : ℝ) ∧
      ((∏ i : Fin k, p i : ℕ) : ℝ) ≤ 3 * qv * (L.Q j' : ℝ) ∧
      1 ≤ ∏ i : Fin k, p i := by
    intro p hp
    have hpi : ∀ i : Fin k, p i ∈ S := fun i ↦ Fintype.mem_piFinset.mp hp i
    have hlo : qw ^ k ≤ ((∏ i : Fin k, p i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc
        qw ^ k = ∏ _i : Fin k, qw := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, (p i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hqw_pos.le) fun i _ ↦ (primesInSlice_bounds L j' (hpi i)).2.2.2.1
    have hhi : ((∏ i : Fin k, p i : ℕ) : ℝ) ≤ 3 * qv * (L.Q j' : ℝ) := by
      rw [Nat.cast_prod]
      calc
        ∏ i : Fin k, (p i : ℝ)
          ≤ ∏ _i : Fin k, (qw * Real.exp (1 / (L.H j' : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
              (primesInSlice_bounds L j' (hpi i)).2.2.2.2.le
        _ = qw ^ k * Real.exp ((k : ℝ) / (L.H j' : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ (qv * (L.Q j' : ℝ)) * 3 :=
            mul_le_mul hqwk_le hexp_k_lt3.le (Real.exp_pos _).le (by positivity)
        _ = 3 * qv * (L.Q j' : ℝ) := by ring
    have hpos : 1 ≤ ∏ i : Fin k, p i :=
      Finset.one_le_prod fun i _ ↦ (primesInSlice_bounds L j' (hpi i)).1.pos
    exact ⟨hqv_lt_qwk.trans_le hlo, hhi, hpos⟩
  let N_max : ℕ := 12 * X * L.Q j'
  have hN_pos : 1 ≤ N_max := by
    have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ (X : ℝ) by linarith)
    have hQ1 : 1 ≤ L.Q j' := by have := L.hP_ge j'; have := L.hPQ j'; omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) hX1) hQ1
  let cN : ℕ → ℝ := fun n ↦
    ∑ p ∈ Sk, if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0
  have hprod_eq : ∀ t : ℝ,
      R_poly L j v t * (Q_poly L j' w t) ^ k = dirPoly (fun n ↦ (cN n : ℂ)) N_max t := by
    intro t
    rw [Q_poly_pow_eq_sum_piFinset L j' w k t]
    unfold R_poly
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    have hinner : ∀ p ∈ Sk,
        ∑ m ∈ Finset.Icc 1 (4 * X),
          (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) *
          (((1 / ((∏ i : Fin k, p i : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 N_max,
          if (∏ i : Fin k, p i) ∣ n then
            (((rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
          else 0 := by
      intro p hp
      set d : ℕ := ∏ i : Fin k, p i
      obtain ⟨_, hd_hi, hd1⟩ := hd_bounds p hp
      have hd_pos : 0 < d := by omega
      have hterm_eq : ∀ m ∈ Finset.Icc 1 (4 * X),
          (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) *
          (((1 / (d : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ))) =
          (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (Finset.mem_Icc.mp hm).1; omega)
        have hd_posr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hexp :
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hd_posr.ne']
          congr 1; push_cast; ring
        have hcoef :
            ((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ) =
              ((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; rw [Nat.cast_mul]; ring
        calc
          _ = (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ)) *
                (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
                  Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcoef, hexp]
      rw [Finset.sum_congr rfl hterm_eq]
      -- Restrict both sides to active terms where rCoeff ≠ 0
      have hlhs_f :
          ∑ m ∈ Finset.Icc 1 (4 * X),
            (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) =
          ∑ m ∈ (Finset.Icc 1 (4 * X)).filter (fun m ↦ rCoeff L j v m ≠ 0),
            (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hr : rCoeff L j v m = 0 <;> simp [hr]
      have hrhs_f :
          ∑ n ∈ Finset.Icc 1 N_max,
            (if d ∣ n then
              (((rCoeff L j v (n / d) / (n : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
            else 0) =
          ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ d ∣ n ∧ rCoeff L j v (n / d) ≠ 0),
            (((rCoeff L j v (n / d) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hdvd : d ∣ n
        · by_cases hr : rCoeff L j v (n / d) = 0 <;> simp [hdvd, hr]
        · simp [hdvd]
      rw [hlhs_f, hrhs_f]
      refine Finset.sum_bij (fun m _ ↦ m * d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        obtain ⟨⟨hm1, _⟩, hr⟩ := hm
        obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j v m hr
        have hmd1 : 1 ≤ m * d := Nat.mul_pos (by omega) hd_pos
        have hmd_le : m * d ≤ N_max := by
          have hreal : ((m * d : ℕ) : ℝ) ≤ (N_max : ℝ) := by
            rw [Nat.cast_mul]
            calc
              (m : ℝ) * (d : ℝ)
                ≤ (4 * (X : ℝ) / qv) * (3 * qv * (L.Q j' : ℝ)) :=
                  mul_le_mul hmhi hd_hi (by positivity) (by positivity)
              _ = 12 * (X : ℝ) * (L.Q j' : ℝ) := by field_simp [hqv_pos.ne']; ring
              _ = (N_max : ℝ) := by dsimp only [N_max]; push_cast; ring
          exact_mod_cast hreal
        refine ⟨⟨hmd1, hmd_le⟩, dvd_mul_left d m, ?_⟩
        rwa [Nat.mul_div_cancel m hd_pos]
      · intro m₁ _ m₂ _ h
        exact Nat.eq_of_mul_eq_mul_right hd_pos h
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨_, _⟩, hdvd, hr⟩ := hn
        obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j v (n / d) hr
        have hnd1 : 1 ≤ n / d := by
          have hqv_le_X : qv ≤ (X : ℝ) := by
            calc
              qv ≤ (L.Q j : ℝ) := hqv_Qj
              _ ≤ (X : ℝ) ^ (ε / 8) := L.hQ_top j
              _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (X : ℝ) := Real.rpow_one _
          have h1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) :=
            ((one_le_div hqv_pos).mpr hqv_le_X).trans hmlo
          exact_mod_cast h1
        have hnd4 : n / d ≤ 4 * X := by
          have hle : ((n / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
            calc
              ((n / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) / qv := hmhi
              _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
              _ ≤ 4 * (X : ℝ) := by linarith
          exact_mod_cast hle
        exact ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnd1, hnd4⟩, hr⟩,
          Nat.div_mul_cancel hdvd⟩
      · intro m _
        rw [Nat.mul_div_cancel m hd_pos]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [cN]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hdvd : (∏ i : Fin k, p i) ∣ n <;> simp [hdvd]
  simp_rw [hprod_eq]
  -- Bound the L² norm of cN using sum_inv_lcm_prime_tuples_le
  have hl2 : ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 ≤
      (4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k := by
    have hsq_expand :
        ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 =
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
            (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
            (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) := by
      calc
        ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2
          = ∑ n ∈ Finset.Icc 1 N_max, (cN n) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ = ∑ n ∈ Finset.Icc 1 N_max, ∑ p ∈ Sk, ∑ q ∈ Sk,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [cN]
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ p ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max, ∑ q ∈ Sk,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsq_expand]
    have hpair : ∀ p ∈ Sk, ∀ q ∈ Sk,
        ∑ n ∈ Finset.Icc 1 N_max,
          (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
          (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) ≤
        (4 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ)) := by
      intro p hp q hq
      set d₁ : ℕ := ∏ i : Fin k, p i
      set d₂ : ℕ := ∏ i : Fin k, q i
      set L₁₂ : ℕ := Nat.lcm d₁ d₂
      obtain ⟨hd₁_gt_qv, _, hd₁_1⟩ := hd_bounds p hp
      obtain ⟨_, _, hd₂_1⟩ := hd_bounds q hq
      have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
      have hL₁₂_1 : 1 ≤ L₁₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hL₁₂_pos : (0 : ℝ) < (L₁₂ : ℝ) := by exact_mod_cast hL₁₂_1
      let GoodN : Finset ℕ := (Finset.Icc 1 N_max).filter fun n ↦
        d₁ ∣ n ∧ d₂ ∣ n ∧ rCoeff L j v (n / d₁) ≠ 0
      have hsum_eq :
          ∑ n ∈ Finset.Icc 1 N_max,
            (if d₁ ∣ n then rCoeff L j v (n / d₁) / (n : ℝ) else 0) *
            (if d₂ ∣ n then rCoeff L j v (n / d₂) / (n : ℝ) else 0) =
          ∑ n ∈ GoodN, (rCoeff L j v (n / d₁) / (n : ℝ)) * (rCoeff L j v (n / d₂) / (n : ℝ)) := by
        symm
        dsimp only [GoodN]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h1 : d₁ ∣ n
        · by_cases h2 : d₂ ∣ n
          · by_cases hr : rCoeff L j v (n / d₁) = 0 <;> simp [h1, h2, hr]
          · simp [h1, h2]
        · simp [h1]
      rw [hsum_eq]
      have hGood_sub : GoodN ⊆ (Finset.Icc 1 ⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊).filter (L₁₂ ∣ ·) := by
        intro n hn
        simp only [GoodN, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨hn1, _⟩, hd₁n, hd₂n, hr⟩ := hn
        obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j v (n / d₁) hr
        have hn_cast : (n : ℝ) = ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hd₁n).symm
        have hn_hi : (n : ℝ) ≤ 4 * (d₁ : ℝ) * (X : ℝ) / qv := by
          rw [hn_cast]
          calc
            ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) ≤ (4 * (X : ℝ) / qv) * (d₁ : ℝ) :=
              mul_le_mul_of_nonneg_right hmhi hd₁_pos.le
            _ = 4 * (d₁ : ℝ) * (X : ℝ) / qv := by ring
        exact ⟨⟨hn1, Nat.le_floor hn_hi⟩, Nat.lcm_dvd hd₁n hd₂n⟩
      have hGood_card : (GoodN.card : ℝ) ≤ (4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ) := by
        calc
          (GoodN.card : ℝ)
            ≤ (#((Finset.Icc 1 ⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊).filter (L₁₂ ∣ ·)) : ℝ) := by
              exact_mod_cast Finset.card_le_card hGood_sub
          _ ≤ (⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊ : ℝ) / (L₁₂ : ℝ) :=
              card_multiples_Icc_le _ L₁₂ hL₁₂_1
          _ ≤ (4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ) := by
              exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hL₁₂_pos.le
      calc
        ∑ n ∈ GoodN, (rCoeff L j v (n / d₁) / (n : ℝ)) * (rCoeff L j v (n / d₂) / (n : ℝ))
          ≤ ∑ _n ∈ GoodN, (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            obtain ⟨_, hd₁n, _, hr⟩ := Finset.mem_filter.mp hn
            obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j v (n / d₁) hr
            have hn_cast : (n : ℝ) = ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := by
              exact_mod_cast (Nat.div_mul_cancel hd₁n).symm
            have hn_lo : (d₁ : ℝ) * (X : ℝ) / qv ≤ (n : ℝ) := by
              rw [hn_cast]
              calc
                (d₁ : ℝ) * (X : ℝ) / qv = ((X : ℝ) / qv) * (d₁ : ℝ) := by ring
                _ ≤ ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := mul_le_mul_of_nonneg_right hmlo hd₁_pos.le
            have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_lo
            have h1 : rCoeff L j v (n / d₁) / (n : ℝ) ≤ qv / ((d₁ : ℝ) * (X : ℝ)) := by
              calc
                rCoeff L j v (n / d₁) / (n : ℝ)
                  ≤ 1 / ((d₁ : ℝ) * (X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one (rCoeff_le_one L hε0 hε1 hX16 j hv _) (by positivity) hn_lo
                _ = qv / ((d₁ : ℝ) * (X : ℝ)) := by field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne']
            have h2 : rCoeff L j v (n / d₂) / (n : ℝ) ≤ qv / ((d₁ : ℝ) * (X : ℝ)) := by
              calc
                rCoeff L j v (n / d₂) / (n : ℝ)
                  ≤ 1 / ((d₁ : ℝ) * (X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one (rCoeff_le_one L hε0 hε1 hX16 j hv _) (by positivity) hn_lo
                _ = qv / ((d₁ : ℝ) * (X : ℝ)) := by field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne']
            rw [sq]
            exact mul_le_mul h1 h2 (div_nonneg (rCoeff_nonneg L j v _) hn_pos.le) (by positivity)
        _ = (GoodN.card : ℝ) * (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ)) * (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hGood_card (sq_nonneg _)
        _ = (qv / (d₁ : ℝ)) * ((4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ))) := by
            field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne', hL₁₂_pos.ne']
        _ ≤ 1 * ((4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ))) := by
            exact mul_le_mul_of_nonneg_right ((div_le_one hd₁_pos).mpr hd₁_gt_qv.le) (by positivity)
        _ = (4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ)) := one_mul _
    calc
      ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
          (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
          (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0)
        ≤ ∑ p ∈ Sk, ∑ q ∈ Sk,
            (4 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
      _ = (4 / (X : ℝ)) * ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
      _ ≤ (4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_inv_lcm_prime_tuples_le k S
            (fun r hr ↦ (Finset.mem_filter.mp hr).2.1)
            (sum_inv_primesInSlice_le_one L j' w)
  have hQ_ge1 : (1 : ℝ) ≤ (L.Q j' : ℝ) := by
    have := L.hP_ge j'; have := L.hPQ j'
    exact_mod_cast (show 1 ≤ L.Q j' by omega)
  have hTN : Tmax + (N_max : ℝ) ≤ 13 * (X : ℝ) * (L.Q j' : ℝ) := by
    have hN_cast : (N_max : ℝ) = 12 * (X : ℝ) * (L.Q j' : ℝ) := by
      dsimp only [N_max]; push_cast; ring
    rw [hN_cast]
    nlinarith
  calc
    ∫ t in (0 : ℝ)..Tmax, ‖dirPoly (fun n ↦ (cN n : ℂ)) N_max t‖ ^ 2
      ≤ C_mvt * (Tmax + (N_max : ℝ)) * ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 :=
        hmvt Tmax N_max (fun n ↦ (cN n : ℂ)) (by linarith) hN_pos
    _ ≤ C_mvt * (13 * (X : ℝ) * (L.Q j' : ℝ)) * ((4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
        field_simp [hXpos.ne']
        ring

private lemma main_term_step_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hα1 : αTop < 1 / 20)
    (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    (j : Fin L.J) (hj : 0 < j.val) :
    ∫ t in T_set L T₁ Tmax j,
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
      52 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)) := by
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hj'_lt : j' < j := by change j.val - 1 < j.val; omega
  let S := T_set L T₁ Tmax j
  have hS_sub : S ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  let kfn : ℕ → ℕ → ℕ := fun v w ↦
    ⌊Real.log (sliceEndpoint L j v) / Real.log (sliceEndpoint L j' w)⌋₊ + 1
  have hα_gap : 0 < L.α j - L.α j' := sub_pos.mpr (L.hα_mono j' j hj'_lt)
  have hαj'_pos : 0 < L.α j' := L.hα_pos j'
  have h2αj'_le1 : 2 * L.α j' ≤ 1 := by linarith [L.hα_le j']
  -- Pointwise upper bound on T_set L T₁ Tmax j
  have hpt : ∀ t ∈ S,
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
    intro t ht
    have hsmall : IsSmallAtScale L j t := ht.2.1
    have hnot_prev : ¬ IsSmallAtScale L j' t := ht.2.2 j' hj'_lt
    unfold IsSmallAtScale at hnot_prev
    push Not at hnot_prev
    obtain ⟨w₀, hw₀, hQ_big⟩ := hnot_prev
    have hqw₀_pos : (0 : ℝ) < sliceEndpoint L j' w₀ := by
      have : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
      linarith [(sliceEndpoint_bounds L j' hw₀).1]
    have hone_lt : 1 < (sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖ := by
      have hpos : 0 < (sliceEndpoint L j' w₀) ^ (L.α j') := Real.rpow_pos_of_pos hqw₀_pos _
      have hmul := mul_lt_mul_of_pos_left hQ_big hpos
      rw [← Real.rpow_add hqw₀_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hone_le_sum : ∀ v ∈ sliceRange L j,
        (1 : ℝ) ≤ ∑ w ∈ sliceRange L j',
          (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
            ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
      intro v _
      have hpow : (1 : ℝ) ≤ ((sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖) ^ (2 * kfn v w₀) :=
        one_le_pow₀ hone_lt.le
      have hrew :
          ((sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖) ^ (2 * kfn v w₀) =
            (sliceEndpoint L j' w₀) ^ (2 * (kfn v w₀ : ℝ) * L.α j') *
              ‖(Q_poly L j' w₀ t) ^ (kfn v w₀)‖ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqw₀_pos.le, norm_pow, ← pow_mul]
        congr 1
        · congr 1; push_cast; ring
        · rw [mul_comm]
      rw [hrew] at hpow
      refine hpow.trans (Finset.single_le_sum
        (f := fun w ↦ (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
          ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) (fun w hw ↦ ?_) hw₀)
      have hqw_pos : (0 : ℝ) < sliceEndpoint L j' w := by
        have : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
        linarith [(sliceEndpoint_bounds L j' hw).1]
      exact mul_nonneg (Real.rpow_nonneg hqw_pos.le _) (sq_nonneg _)
    have hcs1 : ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ≤
        ∑ v ∈ sliceRange L j, ‖Q_poly L j v t‖ * ‖R_poly L j v t‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have hcs2 : (∑ v ∈ sliceRange L j, ‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := sliceRange L j)
        (f := fun v ↦ ‖Q_poly L j v t‖ * ‖R_poly L j v t‖)
    calc
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2
        ≤ ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans hcs2
      _ ≤ ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (Nat.cast_nonneg _)
          have hqv_pos : (0 : ℝ) < sliceEndpoint L j v := by
            have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
            linarith [(sliceEndpoint_bounds L j hv).1]
          have hQsq : ‖Q_poly L j v t‖ ^ 2 ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) := by
            calc
              ‖Q_poly L j v t‖ ^ 2
                ≤ ((sliceEndpoint L j v) ^ (-(L.α j))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hsmall v hv) 2
              _ = (sliceEndpoint L j v) ^ (-(2 * L.α j)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]; congr 1; push_cast; ring
          calc
            (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2
              = ‖Q_poly L j v t‖ ^ 2 * ‖R_poly L j v t‖ ^ 2 := mul_pow _ _ _
            _ ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hQsq (sq_nonneg _)
            _ = (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 *
                  ∑ w ∈ sliceRange L j',
                    (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                      ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hone_le_sum v hv) (by positivity)
            _ = ∑ w ∈ sliceRange L j',
                  (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                    (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                    ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [norm_mul, mul_pow]
                ring
  -- Integrate the pointwise bound over S
  have hcont_lhs : Continuous (fun t ↦
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2) := by
    have hsum : Continuous (fun t ↦ ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t) :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L j v).mul (continuous_R_poly L j v)
    exact (hsum.norm).pow 2
  have hcont_term : ∀ v w : ℕ, Continuous (fun t ↦
      ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) := fun v w ↦
    (((continuous_R_poly L j v).mul ((continuous_Q_poly L j' w).pow _)).norm).pow 2
  have hcont_rhs : Continuous (fun t ↦
      ((sliceRange L j).card : ℝ) *
        ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
          (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
            (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
            ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun v _ ↦ continuous_finsetSum _ fun w _ ↦
      continuous_const.mul (hcont_term v w))
  have hint_mono :
      ∫ t in S, ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
    have h1 := MeasureTheory.setIntegral_mono_on
      ((hcont_lhs.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set hS_sub)
      ((hcont_rhs.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set hS_sub)
      (T_set_measurable L T₁ Tmax j) hpt
    have h2 :
        ∫ t in S, ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 =
          ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hint_w : ∀ v w : ℕ,
          MeasureTheory.IntegrableOn
            (fun t ↦ (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2)
            S MeasureTheory.volume := fun v w ↦
        ((hcont_term v w).const_mul _).integrableOn_Icc.mono_set hS_sub
      have hint_v : ∀ v : ℕ,
          MeasureTheory.IntegrableOn
            (fun t ↦ ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2)
            S MeasureTheory.volume := fun v ↦
        (continuous_finsetSum _ fun w _ ↦ (hcont_term v w).const_mul _).integrableOn_Icc.mono_set hS_sub
      rw [MeasureTheory.integral_finsetSum _ fun v _ ↦ hint_v v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun w _ ↦ hint_w v w]
      refine Finset.sum_congr rfl fun w _ ↦ MeasureTheory.integral_const_mul _ _
    linarith
  -- Bound each (v, w) term uniformly using hstep_log_kQ and hstep_boundQ
  have hterm_vw : ∀ v ∈ sliceRange L j, ∀ w ∈ sliceRange L j',
      (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
        (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
        ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 ≤
      52 * C_mvt *
        (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
    intro v hv w hw
    set qv : ℝ := sliceEndpoint L j v
    set qw : ℝ := sliceEndpoint L j' w
    set k : ℕ := kfn v w
    obtain ⟨hPj_qv, hqv_Qj⟩ := sliceEndpoint_bounds L j hv
    obtain ⟨hPj'_qw, hqw_Qj'⟩ := sliceEndpoint_bounds L j' hw
    have hPj_pos : (0 : ℝ) < (L.P j : ℝ) := by
      exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
    have hPj'_pos : (0 : ℝ) < (L.P j' : ℝ) := by
      exact_mod_cast (show 0 < L.P j' by have := L.hP_ge j'; omega)
    have hQj'_ge1 : (1 : ℝ) ≤ (L.Q j' : ℝ) := by
      have := L.hP_ge j'; have := L.hPQ j'
      exact_mod_cast (show 1 ≤ L.Q j' by omega)
    have hqv_pos : (0 : ℝ) < qv := lt_of_lt_of_le hPj_pos hPj_qv
    have hqw_pos : (0 : ℝ) < qw := lt_of_lt_of_le hPj'_pos hPj'_qw
    have hlog_qw_pos : 0 < Real.log qw :=
      lt_of_lt_of_le (by linarith [log_P_gt_one L j']) (Real.log_le_log hPj'_pos hPj'_qw)
    have hint_le : ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2 ≤
        52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k :=
      (setIntegral_le_intervalIntegral_zero hT₁ hT hS_sub (hcont_term v w)
        (fun _ ↦ sq_nonneg _)).trans
        (R_mul_Q_pow_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTmax hB j hj hv hw)
    -- Bound qw ^ (2 * k * α j') ≤ qv ^ (2 * α j') * L.Q j'
    have hqwk_le : qw ^ k ≤ qv * (L.Q j' : ℝ) := by
      have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
        Nat.floor_le (by
          have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
            (Real.log_le_log hPj_pos hPj_qv)
          positivity)
      have hle_log : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log qw ≤ Real.log qv :=
        (le_div_iff₀ hlog_qw_pos).mp hfl
      rw [← Real.log_pow] at hle_log
      have hpow_le : qw ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv :=
        (Real.log_le_log_iff (pow_pos hqw_pos _) hqv_pos).mp hle_log
      calc
        qw ^ k = qw ^ ⌊Real.log qv / Real.log qw⌋₊ * qw := by dsimp only [k, kfn]; rw [pow_succ]
        _ ≤ qv * (L.Q j' : ℝ) := mul_le_mul hpow_le hqw_Qj' hqw_pos.le hqv_pos.le
    have hqw_rpow : qw ^ (2 * (k : ℝ) * L.α j') ≤ qv ^ (2 * L.α j') * (L.Q j' : ℝ) := by
      calc
        qw ^ (2 * (k : ℝ) * L.α j')
          = (qw ^ k) ^ (2 * L.α j') := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqw_pos.le]; congr 1; ring
        _ ≤ (qv * (L.Q j' : ℝ)) ^ (2 * L.α j') :=
            Real.rpow_le_rpow (pow_nonneg hqw_pos.le k) hqwk_le (by positivity)
        _ = qv ^ (2 * L.α j') * (L.Q j' : ℝ) ^ (2 * L.α j') :=
            Real.mul_rpow hqv_pos.le (by positivity)
        _ ≤ qv ^ (2 * L.α j') * (L.Q j' : ℝ) ^ (1 : ℝ) := by gcongr
        _ = qv ^ (2 * L.α j') * (L.Q j' : ℝ) := by rw [Real.rpow_one]
    -- Bound ((k + 1) : ℝ) ^ k ≤ ((stepKMaxQ + 1) : ℝ) * qv ^ (α j - α j')
    have hk_le_kMax : k ≤ L.stepKMaxQ j hj := by
      dsimp only [k, kfn, ScaleLadder.stepKMaxQ]
      have hdiv : Real.log qv / Real.log qw ≤ Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ) :=
        div_le_div₀ (by linarith [log_Q_gt_one L j])
          (Real.log_le_log hqv_pos hqv_Qj)
          (by linarith [log_P_gt_one L j']) (Real.log_le_log hPj'_pos hPj'_qw)
      exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1
    have hk_pow_le : ((k + 1 : ℕ) : ℝ) ^ k ≤
        ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * qv ^ (L.α j - L.α j') := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_split : ((k + 1 : ℕ) : ℝ) ^ k =
          ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊ := by
        dsimp only [k, kfn]; rw [pow_succ']
      rw [hk_split]
      have hfac1 : ((k + 1 : ℕ) : ℝ) ≤ ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hk_le_kMax 1
      have hfac2 : ((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv ^ (L.α j - L.α j') := by
        have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊) ≤
            Real.log (qv ^ (L.α j - L.α j')) := by
          rw [Real.log_pow, Real.log_rpow hqv_pos]
          have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
            Nat.floor_le (by
              have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
                (Real.log_le_log hPj_pos hPj_qv)
              positivity)
          have hlog_k : Real.log ((k + 1 : ℕ) : ℝ) ≤ (L.α j - L.α j') * Real.log qw := by
            calc
              Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) :=
                Real.log_le_log hk1_pos hfac1
              _ ≤ (L.α j - L.α j') * Real.log (L.P j' : ℝ) := hB.hstep_log_kQ j hj
              _ ≤ (L.α j - L.α j') * Real.log qw :=
                mul_le_mul_of_nonneg_left (Real.log_le_log hPj'_pos hPj'_qw) hα_gap.le
          calc
            (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)
              ≤ (Real.log qv / Real.log qw) * ((L.α j - L.α j') * Real.log qw) :=
                mul_le_mul hfl hlog_k (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
                  (by
                    have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
                      (Real.log_le_log hPj_pos hPj_qv)
                    positivity)
            _ = (L.α j - L.α j') * Real.log qv := by field_simp [hlog_qw_pos.ne']
        exact (Real.log_le_log_iff (pow_pos hk1_pos _) (Real.rpow_pos_of_pos hqv_pos _)).mp hlog_le
      exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    -- Combine all factors
    have hqv_comb :
        qv ^ (-(2 * L.α j)) * qv ^ (2 * L.α j') * qv ^ (L.α j - L.α j') =
          qv ^ (-(L.α j - L.α j')) := by
      rw [← Real.rpow_add hqv_pos, ← Real.rpow_add hqv_pos]
      congr 1; ring
    have hqv_to_Pj : qv ^ (-(L.α j - L.α j')) ≤ (L.P j : ℝ) ^ (-(L.α j - L.α j')) :=
      Real.rpow_le_rpow_of_nonpos hPj_pos hPj_qv (by linarith)
    calc
      qv ^ (-(2 * L.α j)) * qw ^ (2 * (k : ℝ) * L.α j') *
          ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2
        ≤ qv ^ (-(2 * L.α j)) * (qv ^ (2 * L.α j') * (L.Q j' : ℝ)) *
            (52 * C_mvt * (L.Q j' : ℝ) * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * qv ^ (L.α j - L.α j'))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hqw_rpow (Real.rpow_nonneg hqv_pos.le _))
            (hint_le.trans (mul_le_mul_of_nonneg_left hk_pow_le (by positivity)))
            (MeasureTheory.setIntegral_nonneg (T_set_measurable L T₁ Tmax j) fun _ _ ↦ sq_nonneg _)
            (by positivity)
      _ = 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            (qv ^ (-(2 * L.α j)) * qv ^ (2 * L.α j') * qv ^ (L.α j - L.α j'))) := by ring
      _ = 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            qv ^ (-(L.α j - L.α j'))) := by rw [hqv_comb]
      _ ≤ 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by gcongr
  -- Sum over v and w and apply hstep_boundQ
  have hcard_j := sliceRange_card_le L j
  have hcard_j' := sliceRange_card_le L j'
  calc
    ∫ t in S, ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2
      ≤ ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := hint_mono
    _ ≤ ((sliceRange L j).card : ℝ) *
          ∑ _v ∈ sliceRange L j, ∑ _w ∈ sliceRange L j',
            52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
              (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hterm_vw v hv w hw)
          (Nat.cast_nonneg _)
    _ = 52 * C_mvt * ((((sliceRange L j).card : ℝ) ^ 2 * ((sliceRange L j').card : ℝ)) *
          ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 52 * C_mvt * (((L.sliceFactor j) ^ 2 * (L.sliceFactor j')) *
          ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        have hsq : ((sliceRange L j).card : ℝ) ^ 2 ≤ (L.sliceFactor j) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_j 2
        gcongr
    _ ≤ 52 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)) := by
        exact mul_le_mul_of_nonneg_left (hB.hstep_boundQ j hj) (by positivity)

private lemma sum_inv_two_pow_fin_le_one (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ 1 := by
  have h1 : ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) =
      ∑ k ∈ Finset.range J, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', one_div_pow]
    ring
  rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ J := by ring
  linarith

/-- Splitting the $L^2$ integral of the good-cofactor Dirichlet polynomial on $[T_1, T_{\max}]$
into the Ramaré ladder scales $T_j$ (bounded by $C_R \rho$) and the exceptional set $U$. -/
theorem integral_T_and_U_split :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ {ε αTop ρ K_cut : ℝ} {h X : ℕ} {T₁ Tmax : ℝ}
        (L : ScaleLadder X ε αTop),
        0 < ε → ε < 1 / 4 → 0 < αTop → αTop < 1 / 20 →
        0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut →
        1 ≤ T₁ → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
        Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ) →
        16 ≤ (X : ℝ) ^ (ε / 4) →
        L.Bounds h ρ K_cut →
        ∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          C_R * ρ + ∫ t in U_set L T₁ Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 := by
  obtain ⟨C_mvt, hC_mvt, hmvt⟩ := dirichlet_mvt_zero_T
  refine ⟨7060 * C_mvt, by positivity, ?_⟩
  intro ε αTop ρ K_cut h X T₁ Tmax L hε0 hε1 _ hα1 hρ0 _ _ hT₁ hT hTmax hTQ0 hX16 hB
  have hcont_F : Continuous (fun t ↦ ‖dirPolyReal (gGood L) X t‖ ^ 2) := by
    have h1 : Continuous (dirPolyReal (gGood L) X) := by
      unfold dirPolyReal
      refine continuous_finsetSum _ fun _ _ ↦ ?_
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)
    exact (h1.norm).pow 2
  rw [integral_Icc_split_T_U L hT hcont_F]
  -- Bound each scale j by 2 * (error_j + main_j)
  have hscale : ∀ j : Fin L.J,
      ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) +
          (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) := by
    intro j
    let A : ℝ → ℂ := fun t ↦ ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t
    let E : ℝ → ℂ := fun t ↦ dirPolyReal (gGood L) X t - A t
    have hcont_A : Continuous A :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L j v).mul (continuous_R_poly L j v)
    have hcont_F' : Continuous (dirPolyReal (gGood L) X) := by
      unfold dirPolyReal
      refine continuous_finsetSum _ fun _ _ ↦ ?_
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)
    have hcont_E : Continuous E := hcont_F'.sub hcont_A
    have hS_sub : T_set L T₁ Tmax j ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
    have htri : ∀ t : ℝ, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ 2 * ‖E t‖ ^ 2 + 2 * ‖A t‖ ^ 2 := by
      intro t
      have h1 : ‖dirPolyReal (gGood L) X t‖ ≤ ‖E t‖ + ‖A t‖ := by
        have : dirPolyReal (gGood L) X t = E t + A t := by dsimp only [E]; ring
        rw [this]
        exact norm_add_le _ _
      have h2 : ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ (‖E t‖ + ‖A t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖E t‖ - ‖A t‖)]
    have hsplit_int :
        ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          2 * (∫ t in T_set L T₁ Tmax j, ‖E t‖ ^ 2) +
            2 * (∫ t in T_set L T₁ Tmax j, ‖A t‖ ^ 2) := by
      have hintE : MeasureTheory.IntegrableOn (fun t ↦ ‖E t‖ ^ 2) (T_set L T₁ Tmax j) MeasureTheory.volume :=
        ((hcont_E.norm).pow 2).integrableOn_Icc.mono_set hS_sub
      have hintA : MeasureTheory.IntegrableOn (fun t ↦ ‖A t‖ ^ 2) (T_set L T₁ Tmax j) MeasureTheory.volume :=
        ((hcont_A.norm).pow 2).integrableOn_Icc.mono_set hS_sub
      have hmono := MeasureTheory.setIntegral_mono_on
        (hcont_F.integrableOn_Icc.mono_set hS_sub)
        ((hintE.const_mul 2).add (hintA.const_mul 2))
        (T_set_measurable L T₁ Tmax j) (fun t _ ↦ htri t)
      simp only [Pi.add_apply] at hmono
      rw [MeasureTheory.integral_add (hintE.const_mul 2) (hintA.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      exact hmono
    have herr := ramare_error_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTmax j
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0]
      have hj_eq : j = L.jZero := Fin.ext hj0
      subst hj_eq
      have hmain := main_term_jZero_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTQ0 hB
      linarith
    · rw [ite_eq_right hj0]
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hmain := main_term_step_le L hC_mvt hmvt hε0 hε1 hα1 hX16 hT₁ hT hTmax hB j hj_pos
      linarith
  have hsum_bound :
      ∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ 7060 * C_mvt * ρ := by
    have h1 :
        ∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          (∑ j : Fin L.J, 6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ))) +
          (∑ j : Fin L.J, if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hscale j
    have herr_sum :
        ∑ j : Fin L.J, 6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) ≤ 6916 * C_mvt * ρ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hB.hHP_inv_sum (by positivity)
    have hmain_sum :
        (∑ j : Fin L.J, if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) ≤
          144 * C_mvt * ρ := by
      have hpt_le : ∀ j : Fin L.J,
          (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) ≤
            (if j = L.jZero then 40 * C_mvt * ρ else 0) +
              104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by
        intro j
        by_cases hj0 : j.val = 0
        · have hjeq : j = L.jZero := Fin.ext hj0
          rw [ite_eq_left hj0, ite_eq_left hjeq]
          have : 0 ≤ 104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by positivity
          linarith
        · have hjne : j ≠ L.jZero := fun h ↦ hj0 (congrArg Fin.val h)
          rw [ite_eq_right hj0, ite_eq_right hjne, zero_add]
          ring_nf
          rfl
      calc
        ∑ j : Fin L.J, (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)))
          ≤ (∑ j : Fin L.J, if j = L.jZero then 40 * C_mvt * ρ else 0) +
              ∑ j : Fin L.J, 104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ ↦ hpt_le j
        _ = 40 * C_mvt * ρ + (104 * C_mvt * ρ) * ∑ j : Fin L.J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) := by
            rw [Finset.sum_ite_eq' Finset.univ L.jZero, ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
        _ ≤ 40 * C_mvt * ρ + (104 * C_mvt * ρ) * 1 := by
            gcongr
            exact sum_inv_two_pow_fin_le_one L.J
        _ = 144 * C_mvt * ρ := by ring
    linarith
  linarith

/- ### Section 6: Top-Scale Exceptional Set `U` Bound (`exceptional_set_U_card_bound`) -/

private lemma Q_pow_discrete_mvt_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_dmvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_dmvt : 0 < C_dmvt)
    (hdmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
      1 ≤ T → 1 ≤ N → WellSpaced W → (∀ t ∈ W, |t| ≤ T) →
      ∑ t ∈ W, ‖dirPoly a N t‖ ^ 2 ≤
        C_dmvt * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hX16 : 16 ≤ X)
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    {W : Finset ℝ} (hW : WellSpaced W) (hWU : ∀ t ∈ W, t ∈ U_set L T₁ Tmax)
    {w : ℕ} (hw : w ∈ sliceRange L L.jLast) :
    let kw : ℕ := ⌈Real.log (X : ℝ) / Real.log (sliceEndpoint L L.jLast w)⌉₊
    ∑ t ∈ W, ‖(Q_poly L L.jLast w t) ^ kw‖ ^ 2 ≤
      40 * C_dmvt * (L.Q L.jLast : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := by
  open scoped Classical in
  intro kw
  let jL := L.jLast
  set qw : ℝ := sliceEndpoint L jL w
  obtain ⟨hPL_qw, hqw_QL⟩ := sliceEndpoint_bounds L jL hw
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hPL_ge4 : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
  have hqw_ge4 : (4 : ℝ) ≤ qw := hPL_ge4.trans hPL_qw
  have hqw_pos : (0 : ℝ) < qw := by linarith
  have hlog_PL_gt1 : 1 < Real.log (L.P jL : ℝ) := log_P_gt_one L jL
  have hlog_qw_gt1 : 1 < Real.log qw :=
    hlog_PL_gt1.trans_le (Real.log_le_log (by linarith) hPL_qw)
  have hlog_qw_pos : 0 < Real.log qw := by linarith
  have hlog_X_gt1 : 1 < Real.log (X : ℝ) := by
    have he : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hkw_pos : 1 ≤ kw := by
    have hpos : 0 < Real.log (X : ℝ) / Real.log qw := div_pos (by linarith) hlog_qw_pos
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hkw_le_topK : kw ≤ L.topK := by
    dsimp only [kw, ScaleLadder.topK]
    refine Nat.ceil_mono ?_
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (Real.log_le_log (by linarith) hPL_qw)
  have hkw_le_H : kw ≤ L.H jL := hkw_le_topK.trans hB.htop_k
  -- Key sandwich: X ≤ qw ^ kw ≤ X * L.Q jL
  have hX_le_qwk : (X : ℝ) ≤ qw ^ kw := by
    have hle : Real.log (X : ℝ) / Real.log qw ≤ (kw : ℝ) := Nat.le_ceil _
    have hle_log : Real.log (X : ℝ) ≤ (kw : ℝ) * Real.log qw := (div_le_iff₀ hlog_qw_pos).mp hle
    rw [← Real.log_pow] at hle_log
    exact (Real.log_le_log_iff hXpos (pow_pos hqw_pos kw)).mp hle_log
  have hqwk_le : qw ^ kw ≤ (X : ℝ) * (L.Q jL : ℝ) := by
    have hlt_sub : ((kw - 1 : ℕ) : ℝ) < Real.log (X : ℝ) / Real.log qw := by
      by_contra hge
      push Not at hge
      have hceil : kw ≤ kw - 1 := Nat.ceil_le.mpr hge
      omega
    have hlt_log : ((kw - 1 : ℕ) : ℝ) * Real.log qw < Real.log (X : ℝ) :=
      (lt_div_iff₀ hlog_qw_pos).mp hlt_sub
    rw [← Real.log_pow] at hlt_log
    have hpow_le : qw ^ (kw - 1) ≤ (X : ℝ) :=
      ((Real.log_lt_log_iff (pow_pos hqw_pos _) hXpos).mp hlt_log).le
    calc
      qw ^ kw = qw ^ (kw - 1) * qw := by
        conv_lhs => rw [show kw = (kw - 1) + 1 by omega, pow_succ]
      _ ≤ (X : ℝ) * (L.Q jL : ℝ) := mul_le_mul hpow_le hqw_QL hqw_pos.le hXpos.le
  set S : Finset ℕ := primesInSlice L jL w
  set Sk : Finset (Fin kw → ℕ) := Fintype.piFinset fun _ : Fin kw ↦ S
  have hexp_lt3 : Real.exp ((kw : ℝ) / (L.H jL : ℝ)) < 3 := by
    have hHpos : (0 : ℝ) < (L.H jL : ℝ) := by exact_mod_cast L.hH_pos jL
    have hle1 : (kw : ℝ) / (L.H jL : ℝ) ≤ 1 := (div_le_one hHpos).mpr (by exact_mod_cast hkw_le_H)
    have := Real.exp_le_exp.mpr hle1
    linarith [Real.exp_one_lt_d9]
  let N_top : ℕ := 3 * X * L.Q jL
  have hQL_ge1 : 1 ≤ L.Q jL := by have := L.hP_ge jL; have := L.hPQ jL; omega
  have hN_pos : 1 ≤ N_top := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQL_ge1
  have hprod_bounds : ∀ p ∈ Sk,
      (X : ℝ) ≤ ((∏ i : Fin kw, p i : ℕ) : ℝ) ∧
      ∏ i : Fin kw, p i ∈ Finset.Icc 1 N_top := by
    intro p hp
    have hpi : ∀ i : Fin kw, p i ∈ S := fun i ↦ Fintype.mem_piFinset.mp hp i
    have hlo : (X : ℝ) ≤ ((∏ i : Fin kw, p i : ℕ) : ℝ) := by
      calc
        (X : ℝ) ≤ qw ^ kw := hX_le_qwk
        _ = ∏ _i : Fin kw, qw := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin kw, (p i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hqw_pos.le) fun i _ ↦ (primesInSlice_bounds L jL (hpi i)).2.2.2.1
        _ = ((∏ i : Fin kw, p i : ℕ) : ℝ) := by rw [Nat.cast_prod]
    have hhi : ((∏ i : Fin kw, p i : ℕ) : ℝ) ≤ (N_top : ℝ) := by
      rw [Nat.cast_prod]
      calc
        ∏ i : Fin kw, (p i : ℝ)
          ≤ ∏ _i : Fin kw, (qw * Real.exp (1 / (L.H jL : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
              (primesInSlice_bounds L jL (hpi i)).2.2.2.2.le
        _ = qw ^ kw * Real.exp ((kw : ℝ) / (L.H jL : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) * 3 :=
            mul_le_mul hqwk_le hexp_lt3.le (Real.exp_pos _).le (by positivity)
        _ = (N_top : ℝ) := by dsimp only [N_top]; push_cast; ring
    have hd1 : 1 ≤ ∏ i : Fin kw, p i :=
      Finset.one_le_prod fun i _ ↦ (primesInSlice_bounds L jL (hpi i)).1.pos
    exact ⟨hlo, Finset.mem_Icc.mpr ⟨hd1, by exact_mod_cast hhi⟩⟩
  let aw : ℕ → ℂ := fun n ↦
    ((∑ p ∈ Sk.filter (fun p ↦ ∏ i : Fin kw, p i = n), (1 : ℝ) / (n : ℝ) : ℝ) : ℂ)
  have hQpow_eq : ∀ t : ℝ, (Q_poly L jL w t) ^ kw = dirPoly aw N_top t := by
    intro t
    rw [Q_poly_pow_eq_sum_piFinset L jL w kw t]
    rw [← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ (hprod_bounds p hp).2)]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [aw]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have heq : (∏ i : Fin kw, p i) = n := (Finset.mem_filter.mp hp).2
    rw [heq]
  change ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2 ≤ _
  simp_rw [hQpow_eq]
  have hW_abs : ∀ t ∈ W, |t| ≤ Tmax := fun t ht ↦ by
    have hIcc := (hWU t ht).1
    rw [abs_of_nonneg (by linarith [hIcc.1])]
    exact hIcc.2
  have hdmvt_app := hdmvt Tmax N_top aw W (by linarith) hN_pos hW hW_abs
  -- Bound the L² sum of aw via sum_inv_lcm_prime_tuples_le
  have hl2 : ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 ≤ ((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ) := by
    have hrew :
        ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 =
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
            if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 := by
      calc
        ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2
          = ∑ n ∈ Finset.Icc 1 N_top,
              (∑ p ∈ Sk.filter (fun p ↦ ∏ i : Fin kw, p i = n), (1 : ℝ) / (n : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [aw]
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ = ∑ n ∈ Finset.Icc 1 N_top, ∑ p ∈ Sk, ∑ q ∈ Sk,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : ∏ i : Fin kw, p i = n
            · rw [ite_eq_left hp, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hq : ∏ i : Fin kw, q i = n <;> simp [hp, hq, sq]
            · rw [ite_eq_right hp]
              symm
              refine Finset.sum_eq_zero fun q _ ↦ by simp [hp]
        _ = ∑ p ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top, ∑ q ∈ Sk,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 :=
            Finset.sum_comm
        _ = ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrew]
    have hpair : ∀ p ∈ Sk, ∀ q ∈ Sk,
        (∑ n ∈ Finset.Icc 1 N_top,
          if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
        (1 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ)) := by
      intro p hp q hq
      set d₁ : ℕ := ∏ i : Fin kw, p i
      set d₂ : ℕ := ∏ i : Fin kw, q i
      by_cases heq : d₁ = d₂
      · rw [heq, Nat.lcm_self]
        have hd₂_mem : d₂ ∈ Finset.Icc 1 N_top := (hprod_bounds q hq).2
        have hd₂_geX : (X : ℝ) ≤ (d₂ : ℝ) := (hprod_bounds q hq).1
        have hsum_d₂ :
            (∑ n ∈ Finset.Icc 1 N_top, if d₂ = n ∧ d₂ = n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) =
              (1 : ℝ) / ((d₂ : ℝ) ^ 2) := by
          have hcond : ∀ n, (d₂ = n ∧ d₂ = n) ↔ n = d₂ := fun n ↦ by tauto
          simp_rw [hcond]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 N_top) d₂, ite_eq_left hd₂_mem]
        rw [hsum_d₂]
        have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := lt_of_lt_of_le hXpos hd₂_geX
        calc
          (1 : ℝ) / ((d₂ : ℝ) ^ 2) = (1 / (d₂ : ℝ)) * (1 / (d₂ : ℝ)) := by ring
          _ ≤ (1 / (X : ℝ)) * (1 / (d₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hXpos hd₂_geX) (by positivity)
      · have hzero :
            ∑ n ∈ Finset.Icc 1 N_top,
              (if d₁ = n ∧ d₂ = n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [ite_eq_right]; rintro ⟨rfl, h2⟩; exact heq h2.symm
        rw [hzero]
        positivity
    calc
      ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
          (if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        ≤ ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
      _ = (1 / (X : ℝ)) * ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ ≤ (1 / (X : ℝ)) * ((kw + 1 : ℕ) : ℝ) ^ kw := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_inv_lcm_prime_tuples_le kw S
            (fun r hr ↦ (Finset.mem_filter.mp hr).2.1)
            (sum_inv_primesInSlice_le_one L jL w)
      _ = ((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ) := by ring
  -- Bound (Tmax + N_top) ≤ 4 * X * L.Q jL and (1 + (log N_top)^2) ≤ 10 * (log X)^2
  have hQL_le_X : (L.Q jL : ℝ) ≤ (X : ℝ) := by
    calc
      (L.Q jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := hB.hQ_last_le
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (X : ℝ) := Real.rpow_one _
  have hTN : Tmax + (N_top : ℝ) ≤ 4 * (X : ℝ) * (L.Q jL : ℝ) := by
    have hQL1 : (1 : ℝ) ≤ (L.Q jL : ℝ) := by exact_mod_cast hQL_ge1
    have hN_cast : (N_top : ℝ) = 3 * (X : ℝ) * (L.Q jL : ℝ) := by
      dsimp only [N_top]; push_cast; ring
    rw [hN_cast]; nlinarith
  have hlogN : 1 + (Real.log (N_top : ℝ)) ^ 2 ≤ 10 * (Real.log (X : ℝ)) ^ 2 := by
    have hN_le_X3 : (N_top : ℝ) ≤ (X : ℝ) ^ 3 := by
      have hN_cast : (N_top : ℝ) = 3 * (X : ℝ) * (L.Q jL : ℝ) := by
        dsimp only [N_top]; push_cast; ring
      rw [hN_cast]
      have h1 : 3 * (X : ℝ) * (L.Q jL : ℝ) ≤ 3 * (X : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left hQL_le_X (by positivity)
      have h2 : 3 * (X : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 3 := by nlinarith
      linarith
    have hlog_le : Real.log (N_top : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      calc
        Real.log (N_top : ℝ) ≤ Real.log ((X : ℝ) ^ 3) :=
          Real.log_le_log (by exact_mod_cast hN_pos) hN_le_X3
        _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (N_top : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
    have hsq : (Real.log (N_top : ℝ)) ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    nlinarith
  calc
    ∑ t ∈ W, ‖dirPoly aw N_top t‖ ^ 2
      ≤ C_dmvt * (Tmax + (N_top : ℝ)) * (1 + (Real.log (N_top : ℝ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 := hdmvt_app
    _ ≤ C_dmvt * (4 * (X : ℝ) * (L.Q jL : ℝ)) * (10 * (Real.log (X : ℝ)) ^ 2) *
          (((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ)) := by
        have h1 : C_dmvt * (Tmax + (N_top : ℝ)) * (1 + (Real.log (N_top : ℝ)) ^ 2) ≤
            C_dmvt * (4 * (X : ℝ) * (L.Q jL : ℝ)) * (10 * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTN hC_dmvt.le) hlogN (by positivity) (by positivity)
        exact mul_le_mul h1 hl2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 40 * C_dmvt * (L.Q jL : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := by
        field_simp [hXpos.ne']
        ring

/-- Cardinality bound for any 1-well-spaced subset $W \subset U \subset [T_1, T_{\max}]$:
$|W| \le X^{3 \alpha_{\mathrm{top}}}$ for all sufficiently large $X \ge X_0(\varepsilon, \alpha_{\mathrm{top}})$. -/
theorem exceptional_set_U_card_bound {ε αTop : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20) :
    ∃ X₀ : ℕ, ∀ (X h : ℕ) (ρ K_cut T₁ Tmax : ℝ) (L : ScaleLadder X ε αTop),
      X₀ ≤ X → 0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut →
      1 ≤ T₁ → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
      L.Bounds h ρ K_cut →
      ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U_set L T₁ Tmax) →
        (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) := by
  obtain ⟨C_dmvt, hC_dmvt, hdmvt⟩ := dirichlet_discrete_mvt
  let U₀ : ℝ := max 4 (max ((160 / αTop) ^ 2) (10 * (|Real.log (40 * C_dmvt)| + 1) / αTop))
  refine ⟨⌈Real.exp U₀⌉₊, ?_⟩
  intro X h ρ K_cut T₁ Tmax L hX0 _ _ _ hT₁ hT hTmax hB W hW hWU
  have hU₀_ge4 : 4 ≤ U₀ := le_max_left _ _
  have hX_ge_exp : Real.exp U₀ ≤ (X : ℝ) := (Nat.le_ceil (Real.exp U₀)).trans (by exact_mod_cast hX0)
  have hX_ge16_real : (16 : ℝ) ≤ (X : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    exact h16.trans ((Real.exp_le_exp.mpr hU₀_ge4).trans hX_ge_exp)
  have hX16 : 16 ≤ X := by exact_mod_cast hX_ge16_real
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set u : ℝ := Real.log (X : ℝ)
  have hu_ge_U₀ : U₀ ≤ u := by
    have := Real.log_le_log (Real.exp_pos U₀) hX_ge_exp
    rwa [Real.log_exp] at this
  have hu_ge4 : 4 ≤ u := hU₀_ge4.trans hu_ge_U₀
  have hu_pos : 0 < u := by linarith
  let jL := L.jLast
  let kfn : ℕ → ℕ := fun w ↦ ⌈u / Real.log (sliceEndpoint L jL w)⌉₊
  -- For every t ∈ W, 1 ≤ ∑ w ∈ sliceRange L jL, qw^(2 * kw * α jL) * ‖Q_{jL, w}(t)^kw‖^2
  have hpt : ∀ t ∈ W,
      (1 : ℝ) ≤ ∑ w ∈ sliceRange L jL,
        (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
          ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := by
    intro t ht
    have hnot : ¬ IsSmallAtScale L jL t := (hWU t ht).2 jL
    unfold IsSmallAtScale at hnot
    push Not at hnot
    obtain ⟨w₀, hw₀, hQ_big⟩ := hnot
    have hqw₀_pos : (0 : ℝ) < sliceEndpoint L jL w₀ := by
      have : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
      linarith [(sliceEndpoint_bounds L jL hw₀).1]
    have hone_lt : 1 < (sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖ := by
      have hpos : 0 < (sliceEndpoint L jL w₀) ^ (L.α jL) := Real.rpow_pos_of_pos hqw₀_pos _
      have hmul := mul_lt_mul_of_pos_left hQ_big hpos
      rw [← Real.rpow_add hqw₀_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hpow : (1 : ℝ) ≤ ((sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖) ^ (2 * kfn w₀) :=
      one_le_pow₀ hone_lt.le
    have hrew :
        ((sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖) ^ (2 * kfn w₀) =
          (sliceEndpoint L jL w₀) ^ (2 * (kfn w₀ : ℝ) * L.α jL) *
            ‖(Q_poly L jL w₀ t) ^ (kfn w₀)‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqw₀_pos.le, norm_pow, ← pow_mul]
      congr 1
      · congr 1; push_cast; ring
      · rw [mul_comm]
    rw [hrew] at hpow
    refine hpow.trans (Finset.single_le_sum
      (f := fun w ↦ (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
        ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2) (fun w hw ↦ ?_) hw₀)
    have hqw_pos : (0 : ℝ) < sliceEndpoint L jL w := by
      have : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
      linarith [(sliceEndpoint_bounds L jL hw).1]
    exact mul_nonneg (Real.rpow_nonneg hqw_pos.le _) (sq_nonneg _)
  -- Bound the sub-exponential factor 40 * C_dmvt * u^2 * (topK + 1)^topK ≤ X ^ (αTop / 5)
  have hsubexp : 40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK ≤ (X : ℝ) ^ (αTop / 5) := by
    have htopK_le : (L.topK : ℝ) ≤ 2 * u ^ ((1 : ℝ) / 10) := by
      have hlog_PL_pos : 0 < Real.log (L.P jL : ℝ) := by linarith [log_P_gt_one L jL]
      have hdiv_le : u / Real.log (L.P jL : ℝ) ≤ u ^ ((1 : ℝ) / 10) := by
        calc
          u / Real.log (L.P jL : ℝ) ≤ u / u ^ ((9 : ℝ) / 10) :=
            div_le_div_of_nonneg_left hu_pos.le (Real.rpow_pos_of_pos hu_pos _) hB.htop_log
          _ = u ^ (1 : ℝ) / u ^ ((9 : ℝ) / 10) := by rw [Real.rpow_one]
          _ = u ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_sub hu_pos]
            congr 1; norm_num
      have hu10_ge1 : (1 : ℝ) ≤ u ^ ((1 : ℝ) / 10) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hceil_lt : (L.topK : ℝ) < u / Real.log (L.P jL : ℝ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hu_pos.le hlog_PL_pos.le)
      linarith
    have htopK1_le : ((L.topK + 1 : ℕ) : ℝ) ≤ 3 * u ^ ((1 : ℝ) / 10) := by
      have hu10_ge1 : (1 : ℝ) ≤ u ^ ((1 : ℝ) / 10) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      push_cast; linarith
    have hlog_u2 : Real.log (u ^ 2) ≤ 10 * u ^ ((1 : ℝ) / 5) := by
      have h1 : u = (u ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by
        rw [← Real.rpow_mul hu_pos.le]; norm_num
      have hlog_u : Real.log u ≤ 5 * u ^ ((1 : ℝ) / 5) := by
        conv_lhs => rw [h1]
        rw [Real.log_rpow (Real.rpow_pos_of_pos hu_pos _)]
        have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 5))
        linarith
      rw [Real.log_pow]
      push_cast
      linarith
    have hlog_topK : Real.log (((L.topK + 1 : ℕ) : ℝ) ^ L.topK) ≤ 6 * u ^ ((1 : ℝ) / 5) := by
      rw [Real.log_pow]
      have hlog1 : Real.log ((L.topK + 1 : ℕ) : ℝ) ≤ 3 * u ^ ((1 : ℝ) / 10) := by
        calc
          Real.log ((L.topK + 1 : ℕ) : ℝ) ≤ Real.log (3 * u ^ ((1 : ℝ) / 10)) :=
            Real.log_le_log (by positivity) htopK1_le
          _ ≤ 3 * u ^ ((1 : ℝ) / 10) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 3 * u ^ ((1 : ℝ) / 10) := by linarith
      calc
        (L.topK : ℝ) * Real.log ((L.topK + 1 : ℕ) : ℝ)
          ≤ (2 * u ^ ((1 : ℝ) / 10)) * (3 * u ^ ((1 : ℝ) / 10)) :=
            mul_le_mul htopK_le hlog1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L.topK + 1 by omega)))
              (by positivity)
        _ = 6 * (u ^ ((1 : ℝ) / 10) * u ^ ((1 : ℝ) / 10)) := by ring
        _ = 6 * u ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_add hu_pos]; congr 2; norm_num
    have hlog_C : Real.log (40 * C_dmvt) ≤ (αTop / 10) * u := by
      have hu_ge : 10 * (|Real.log (40 * C_dmvt)| + 1) / αTop ≤ u :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
      have hmul := (div_le_iff₀ hα0).mp hu_ge
      have habs : Real.log (40 * C_dmvt) ≤ |Real.log (40 * C_dmvt)| := le_abs_self _
      linarith
    have h16_le : 16 * u ^ ((1 : ℝ) / 5) ≤ (αTop / 10) * u := by
      have hu_sq : (160 / αTop) ^ 2 ≤ u :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
      have hsqrt : 160 / αTop ≤ u ^ ((1 : ℝ) / 2) := by
        have h1 : (160 / αTop) ^ (2 : ℝ) ≤ u := by exact_mod_cast hu_sq
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      have hpow_mono : u ^ ((1 : ℝ) / 2) ≤ u ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hdiv : 160 / αTop ≤ u ^ ((4 : ℝ) / 5) := hsqrt.trans hpow_mono
      have hmul : 160 ≤ αTop * u ^ ((4 : ℝ) / 5) := by
        have := (div_le_iff₀ hα0).mp hdiv; linarith
      have hu_split : u = u ^ ((4 : ℝ) / 5) * u ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hstep : 160 * u ^ ((1 : ℝ) / 5) ≤ αTop * u := by
        calc
          160 * u ^ ((1 : ℝ) / 5) ≤ (αTop * u ^ ((4 : ℝ) / 5)) * u ^ ((1 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = αTop * (u ^ ((4 : ℝ) / 5) * u ^ ((1 : ℝ) / 5)) := by ring
          _ = αTop * u := by rw [← hu_split]
      linarith
    have hlog_tot :
        Real.log (40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK) ≤
          Real.log ((X : ℝ) ^ (αTop / 5)) := by
      rw [Real.log_rpow hXpos,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hXpos _)).mp hlog_tot
  -- Bound each slice w ∈ sliceRange L jL uniformly
  have hslice_w : ∀ w ∈ sliceRange L jL,
      (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 ≤
      (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
    intro w hw
    set qw : ℝ := sliceEndpoint L jL w
    set kw : ℕ := kfn w
    obtain ⟨hPL_qw, hqw_QL⟩ := sliceEndpoint_bounds L jL hw
    have hPL_ge4 : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
    have hqw_pos : (0 : ℝ) < qw := by linarith
    have hlog_qw_pos : 0 < Real.log qw :=
      lt_of_lt_of_le (by linarith [log_P_gt_one L jL]) (Real.log_le_log (by linarith) hPL_qw)
    have hkw_pos : 1 ≤ kw := by
      have hpos : 0 < u / Real.log qw := div_pos hu_pos hlog_qw_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hkw_le_topK : kw ≤ L.topK := by
      dsimp only [kw, kfn, ScaleLadder.topK]
      refine Nat.ceil_mono ?_
      exact div_le_div_of_nonneg_left hu_pos.le (by linarith [log_P_gt_one L jL])
        (Real.log_le_log (by linarith) hPL_qw)
    have hqwk_le : qw ^ kw ≤ (X : ℝ) * (L.Q jL : ℝ) := by
      have hlt_sub : ((kw - 1 : ℕ) : ℝ) < u / Real.log qw := by
        by_contra hge; push Not at hge
        have : kw ≤ kw - 1 := Nat.ceil_le.mpr hge; omega
      have hlt_log : ((kw - 1 : ℕ) : ℝ) * Real.log qw < u := (lt_div_iff₀ hlog_qw_pos).mp hlt_sub
      rw [← Real.log_pow] at hlt_log
      have hpow_le : qw ^ (kw - 1) ≤ (X : ℝ) :=
        ((Real.log_lt_log_iff (pow_pos hqw_pos _) hXpos).mp hlt_log).le
      calc
        qw ^ kw = qw ^ (kw - 1) * qw := by
          conv_lhs => rw [show kw = (kw - 1) + 1 by omega, pow_succ]
        _ ≤ (X : ℝ) * (L.Q jL : ℝ) := mul_le_mul hpow_le hqw_QL hqw_pos.le hXpos.le
    have hqw_rpow : qw ^ (2 * (kw : ℝ) * L.α jL) ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) := by
      have hXQL_ge1 : (1 : ℝ) ≤ (X : ℝ) * (L.Q jL : ℝ) := by
        have h1 : (4 : ℝ) ≤ (L.Q jL : ℝ) := by
          have := L.hP_ge jL; have := L.hPQ jL; exact_mod_cast (show 4 ≤ L.Q jL by omega)
        nlinarith
      calc
        qw ^ (2 * (kw : ℝ) * L.α jL)
          = (qw ^ kw) ^ (2 * L.α jL) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqw_pos.le]; congr 1; ring
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) ^ (2 * L.α jL) :=
            Real.rpow_le_rpow (pow_nonneg hqw_pos.le kw) hqwk_le (by linarith [L.hα_pos jL])
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) ^ (2 * αTop) :=
            Real.rpow_le_rpow_of_exponent_le hXQL_ge1 (by linarith [L.hα_le jL])
        _ ≤ ((X : ℝ) * (X : ℝ) ^ (αTop / 4)) ^ (2 * αTop) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hB.hQ_last_le hXpos.le) (by positivity)
        _ = (X : ℝ) ^ ((1 + αTop / 4) * (2 * αTop)) := by
            have h1 : (X : ℝ) * (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (1 + αTop / 4) := by
              rw [Real.rpow_add hXpos, Real.rpow_one]
            rw [h1, ← Real.rpow_mul hXpos.le]
        _ ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            nlinarith
    have hk_pow_mono : ((kw + 1 : ℕ) : ℝ) ^ kw ≤ ((L.topK + 1 : ℕ) : ℝ) ^ L.topK := by
      have hbase : ((kw + 1 : ℕ) : ℝ) ≤ ((L.topK + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hkw_le_topK 1
      calc
        ((kw + 1 : ℕ) : ℝ) ^ kw ≤ ((L.topK + 1 : ℕ) : ℝ) ^ kw :=
          pow_le_pow_left₀ (by positivity) hbase kw
        _ ≤ ((L.topK + 1 : ℕ) : ℝ) ^ L.topK :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L.topK + 1 by omega)) hkw_le_topK
    have hdmvt_w := Q_pow_discrete_mvt_le L hC_dmvt hdmvt hα0 hα1 hX16 hT₁ hT hTmax hB hW hWU hw
    have hsum_w :
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2 ≤ (X : ℝ) ^ (αTop / 4 + αTop / 5) := by
      calc
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2
          ≤ 40 * C_dmvt * (L.Q jL : ℝ) * u ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := hdmvt_w
        _ = (L.Q jL : ℝ) * (40 * C_dmvt * u ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw) := by ring
        _ ≤ (X : ℝ) ^ (αTop / 4) * (40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK) := by
            refine mul_le_mul hB.hQ_last_le ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hk_pow_mono (by positivity)
        _ ≤ (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 5) :=
            mul_le_mul_of_nonneg_left hsubexp (by positivity)
        _ = (X : ℝ) ^ (αTop / 4 + αTop / 5) := (Real.rpow_add hXpos _ _).symm
    calc
      qw ^ (2 * (kw : ℝ) * L.α jL) * ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2
        ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) * (X : ℝ) ^ (αTop / 4 + αTop / 5) :=
          mul_le_mul hqw_rpow hsum_w (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
  -- Assemble the full cardinality bound
  calc
    (W.card : ℝ)
      = ∑ _t ∈ W, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ W, ∑ w ∈ sliceRange L jL,
          (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
            ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := Finset.sum_le_sum hpt
    _ = ∑ w ∈ sliceRange L jL,
          (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
            ∑ t ∈ W, ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ _w ∈ sliceRange L jL, (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) :=
        Finset.sum_le_sum hslice_w
    _ = ((sliceRange L jL).card : ℝ) * (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ (αTop / 2) * (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
        exact mul_le_mul_of_nonneg_right ((sliceRange_card_le L jL).trans hB.htop_slice) (by positivity)
    _ = (X : ℝ) ^ (αTop / 2 + (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5)) :=
        (Real.rpow_add hXpos _ _).symm
    _ ≤ (X : ℝ) ^ (3 * αTop) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        linarith

end Erdos1201.Ws54
