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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Regime I Hitting-Set Certificate (`β = 7/4`)

Finite kernel-verified hitting-set decision tree proving that any subset `D ⊆ {1, …, 420}`
with `∑_{d ∈ D} 1/d < 7/4` misses at least one unit-fraction representation of `1`.
-/

@[expose] public section

namespace Erdos308Ws53RegimeI

private def L : ℕ := 1663200
private def limit : ℕ := 2910600
private def M0 : ℕ := 420

mutual
  private inductive CertTree where
    | node (rep : List ℕ) (children : CertChildren)

  private inductive CertChildren where
    | nil
    | cons (d : ℕ) (child : CertTree) (rest : CertChildren)
end

private def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedStrict (b :: rest)

private def isValidRep (banned : List ℕ) (rep : List ℕ) : Bool :=
  isSortedStrict rep &&
  rep.all (fun d => decide (1 ≤ d) && decide (d ≤ M0) && (L % d == 0) && !banned.contains d) &&
  ((rep.map (L / ·)).sum == L)

mutual
  private def checkTree (banned forced : List ℕ) (dsum : ℕ) : CertTree → Bool
    | .node rep children =>
        isValidRep banned rep &&
        checkChildren banned forced dsum
          (rep.filter (fun d => !forced.contains d && decide (dsum + L / d < limit))) children

  private def checkChildren (banned forced : List ℕ) (dsum : ℕ) : List ℕ → CertChildren → Bool
    | [], .nil => true
    | d :: ds, .cons dc ch rest =>
        (d == dc) &&
        checkTree (d :: banned) forced (dsum + L / d) ch &&
        checkChildren banned (d :: forced) dsum ds rest
    | _, _ => false
end

/-! ### Soundness of the pure-`ℕ` certificate verifier -/

private lemma isSortedStrict_lt_all : ∀ (a : ℕ) (l : List ℕ),
    isSortedStrict (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
      simp only [isSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 (isSortedStrict_lt_all b rest h.2 x hx')

private lemma isSortedStrict_nodup : ∀ (l : List ℕ), isSortedStrict l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
      refine List.nodup_cons.mpr ⟨fun ha => ?_, ?_⟩
      · exact Nat.lt_irrefl a (isSortedStrict_lt_all a rest h a ha)
      · cases rest with
        | nil => exact List.nodup_nil
        | cons b tl =>
            simp only [isSortedStrict, Bool.and_eq_true] at h
            exact isSortedStrict_nodup (b :: tl) h.2

private lemma inv_eq_div_L (d : ℕ) (hd1 : 1 ≤ d) (hdiv : L % d = 0) :
    (1 : ℚ) / (d : ℚ) = ((L / d : ℕ) : ℚ) / (L : ℚ) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (L : ℚ) ≠ 0 := by norm_num [L]
  have hmul : d * (L / d) = L := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hmulq : (d : ℚ) * ((L / d : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast hmul
  rw [div_eq_div_iff hd0 hL0, one_mul, mul_comm]
  exact hmulq.symm

private lemma sum_list_inv_eq_div_L : ∀ (l : List ℕ),
    (∀ d ∈ l, 1 ≤ d ∧ L % d = 0) →
    (l.map (fun (d : ℕ) => (1 : ℚ) / (d : ℚ))).sum = (((l.map (L / ·)).sum : ℕ) : ℚ) / (L : ℚ)
  | [], _ => by simp
  | d :: tl, h => by
      have hd := h d (List.mem_cons_self ..)
      have htl := sum_list_inv_eq_div_L tl (fun x hx => h x (List.mem_cons_of_mem d hx))
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      rw [inv_eq_div_L d hd.1 hd.2, htl]

private lemma not_contains_iff_not_mem (l : List ℕ) (x : ℕ) :
    (!l.contains x) = true ↔ x ∉ l := by
  simp

private lemma isValidRep_sound (banned rep : List ℕ) (h : isValidRep banned rep = true) :
    rep.Nodup ∧
    (∀ d ∈ rep, 1 ≤ d ∧ d ≤ M0 ∧ L % d = 0 ∧ d ∉ banned) ∧
    ∑ d ∈ rep.toFinset, (1 : ℚ) / (d : ℚ) = 1 := by
  simp only [isValidRep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, not_contains_iff_not_mem] at h
  rcases h with ⟨⟨hsort, hall⟩, hsum⟩
  have hnodup : rep.Nodup := isSortedStrict_nodup rep hsort
  have hmem : ∀ d ∈ rep, 1 ≤ d ∧ d ≤ M0 ∧ L % d = 0 ∧ d ∉ banned := by
    intro d hd
    have h1 := hall d hd
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  refine ⟨hnodup, hmem, ?_⟩
  rw [List.sum_toFinset _ hnodup]
  have hq := sum_list_inv_eq_div_L rep (fun d hd => ⟨(hmem d hd).1, (hmem d hd).2.2.1⟩)
  rw [hq, hsum]
  norm_num [L]

private lemma sum_toFinset_eq_div_L (l : List ℕ) (hnodup : l.Nodup)
    (hdiv : ∀ d ∈ l, 1 ≤ d ∧ L % d = 0) :
    ∑ d ∈ l.toFinset, (1 : ℚ) / (d : ℚ) = (((l.map (L / ·)).sum : ℕ) : ℚ) / (L : ℚ) := by
  rw [List.sum_toFinset _ hnodup]
  exact sum_list_inv_eq_div_L l hdiv

private lemma dsum_step_lt_limit (D : Finset ℕ)
    (hD_bound : ∑ x ∈ D, (1 : ℚ) / (x : ℚ) < (7 : ℚ) / 4)
    (banned : List ℕ) (dsum : ℕ) (d : ℕ)
    (hb_nodup : banned.Nodup)
    (hb_sub : ∀ b ∈ banned, b ∈ D)
    (hb_div : ∀ b ∈ banned, 1 ≤ b ∧ L % b = 0)
    (hdsum : dsum = (banned.map (L / ·)).sum)
    (hd_mem : d ∈ D) (hd_not_b : d ∉ banned)
    (hd1 : 1 ≤ d) (hd_div : L % d = 0) :
    dsum + L / d < limit := by
  have hnodup' : (d :: banned).Nodup := List.nodup_cons.mpr ⟨hd_not_b, hb_nodup⟩
  have hdiv' : ∀ x ∈ d :: banned, 1 ≤ x ∧ L % x = 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hd1, hd_div⟩
    · exact hb_div x hx'
  have hsub' : (d :: banned).toFinset ⊆ D := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hd_mem
    · exact hb_sub x hx'
  have hle : ∑ x ∈ (d :: banned).toFinset, (1 : ℚ) / (x : ℚ) ≤ ∑ x ∈ D, (1 : ℚ) / (x : ℚ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub' ?_
    intro x _ _
    positivity
  have hsum' := sum_toFinset_eq_div_L (d :: banned) hnodup' hdiv'
  simp only [List.map_cons, List.sum_cons, ← hdsum, add_comm (L / d) dsum] at hsum'
  have hlt : (((dsum + L / d : ℕ) : ℚ) / (L : ℚ)) < (7 : ℚ) / 4 := by
    rw [← hsum']
    exact lt_of_le_of_lt hle hD_bound
  have hlim : (7 : ℚ) / 4 = (limit : ℚ) / (L : ℚ) := by norm_num [limit, L]
  rw [hlim] at hlt
  have hLpos : (0 : ℚ) < (L : ℚ) := by norm_num [L]
  have hq : ((dsum + L / d : ℕ) : ℚ) < (limit : ℚ) := (div_lt_div_iff_of_pos_right hLpos).mp hlt
  exact_mod_cast hq

mutual
  private lemma checkTree_sound (D : Finset ℕ)
      (hD_bound : ∑ x ∈ D, (1 : ℚ) / (x : ℚ) < (7 : ℚ) / 4)
      (banned forced : List ℕ) (dsum : ℕ) (t : CertTree)
      (hchk : checkTree banned forced dsum t = true)
      (hb_nodup : banned.Nodup)
      (hb_sub : ∀ b ∈ banned, b ∈ D)
      (hb_div : ∀ b ∈ banned, 1 ≤ b ∧ L % b = 0)
      (hforced : ∀ f ∈ forced, f ∉ D)
      (hdsum : dsum = (banned.map (L / ·)).sum) :
      ∃ R ⊆ Finset.Icc 1 M0, Disjoint R D ∧ ∑ d ∈ R, (1 : ℚ) / (d : ℚ) = 1 := by
    cases t with
    | node rep children =>
        simp only [checkTree, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hval, hch⟩
        rcases isValidRep_sound banned rep hval with ⟨_, hmem, hsum1⟩
        have hRsub : rep.toFinset ⊆ Finset.Icc 1 M0 := by
          intro d hd
          rw [List.mem_toFinset] at hd
          exact Finset.mem_Icc.mpr ⟨(hmem d hd).1, (hmem d hd).2.1⟩
        by_cases hdisj : Disjoint rep.toFinset D
        · exact ⟨rep.toFinset, hRsub, hdisj, hsum1⟩
        · rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨d, hd_rep, hd_D⟩
          rw [List.mem_toFinset] at hd_rep
          have hd_info := hmem d hd_rep
          have hd_not_f : d ∉ forced := fun hf => hforced d hf hd_D
          have hd_lt : dsum + L / d < limit :=
            dsum_step_lt_limit D hD_bound banned dsum d hb_nodup hb_sub hb_div hdsum
              hd_D hd_info.2.2.2 hd_info.1 hd_info.2.2.1
          have hd_filt :
              d ∈ rep.filter (fun x => !forced.contains x && decide (dsum + L / x < limit)) := by
            rw [List.mem_filter]
            refine ⟨hd_rep, ?_⟩
            simp only [Bool.and_eq_true, not_contains_iff_not_mem, decide_eq_true_eq]
            exact ⟨hd_not_f, hd_lt⟩
          have hfilt_info :
              ∀ x ∈ rep.filter (fun x => !forced.contains x && decide (dsum + L / x < limit)),
                1 ≤ x ∧ L % x = 0 ∧ x ∉ banned := by
            intro x hx
            have hx' := (List.mem_filter.mp hx).1
            exact ⟨(hmem x hx').1, (hmem x hx').2.2.1, (hmem x hx').2.2.2⟩
          exact checkChildren_sound D hD_bound banned forced dsum _ children hch
            hb_nodup hb_sub hb_div hforced hdsum hfilt_info ⟨d, hd_filt, hd_D⟩

  private lemma checkChildren_sound (D : Finset ℕ)
      (hD_bound : ∑ x ∈ D, (1 : ℚ) / (x : ℚ) < (7 : ℚ) / 4)
      (banned forced : List ℕ) (dsum : ℕ) (ds : List ℕ) (children : CertChildren)
      (hchk : checkChildren banned forced dsum ds children = true)
      (hb_nodup : banned.Nodup)
      (hb_sub : ∀ b ∈ banned, b ∈ D)
      (hb_div : ∀ b ∈ banned, 1 ≤ b ∧ L % b = 0)
      (hforced : ∀ f ∈ forced, f ∉ D)
      (hdsum : dsum = (banned.map (L / ·)).sum)
      (hds_info : ∀ x ∈ ds, 1 ≤ x ∧ L % x = 0 ∧ x ∉ banned)
      (hex : ∃ x ∈ ds, x ∈ D) :
      ∃ R ⊆ Finset.Icc 1 M0, Disjoint R D ∧ ∑ d ∈ R, (1 : ℚ) / (d : ℚ) = 1 := by
    cases ds with
    | nil =>
        rcases hex with ⟨_, hx, _⟩
        cases hx
    | cons d tl =>
        cases children with
        | nil => simp [checkChildren] at hchk
        | cons dc ch rest =>
            simp only [checkChildren, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨_, hch⟩, hrest⟩
            have hd_info := hds_info d (List.mem_cons_self ..)
            by_cases hd_D : d ∈ D
            · refine checkTree_sound D hD_bound (d :: banned) forced (dsum + L / d) ch hch
                (List.nodup_cons.mpr ⟨hd_info.2.2, hb_nodup⟩) ?_ ?_ hforced ?_
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact hd_D
                · exact hb_sub b hb'
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact ⟨hd_info.1, hd_info.2.1⟩
                · exact hb_div b hb'
              · simp only [List.map_cons, List.sum_cons, ← hdsum, add_comm]
            · refine checkChildren_sound D hD_bound banned (d :: forced) dsum tl rest hrest
                hb_nodup hb_sub hb_div ?_ hdsum
                (fun x hx => hds_info x (List.mem_cons_of_mem d hx)) ?_
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf'
                · exact hd_D
                · exact hforced f hf'
              · rcases hex with ⟨x, hx, hxD⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact absurd hxD hd_D
                · exact ⟨x, hx', hxD⟩
end

/-! ### Kernel-verified hitting-set certificate (`β = 7/4`, `M0 = 420`) -/

private def subTree0 : CertTree :=
  (.node [3, 4, 5, 6, 20] (.cons 5 (.node [3, 4, 6, 10, 12, 15] .nil) (.cons 6 (.node [3, 4, 5, 10, 12, 30] (.cons 30 (.node [3, 4, 5, 9, 18, 20] .nil) .nil)) (.cons 20 (.node [3, 4, 6, 9, 12, 18] (.cons 9 (.node [3, 4, 6, 8, 10, 40] (.cons 40 (.node [3, 4, 6, 10, 12, 15] .nil) .nil)) (.cons 12 (.node [3, 4, 6, 8, 9, 72] (.cons 72 (.node [3, 4, 6, 8, 10, 40] (.cons 10 (.node [3, 4, 6, 7, 14, 28] .nil) (.cons 40 (.node [3, 4, 6, 7, 10, 140] (.cons 140 (.node [3, 4, 6, 7, 14, 28] (.cons 28 (.node [3, 5, 6, 9, 10, 18, 30] (.cons 30 (.node [3, 4, 5, 6, 36, 45] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) (.cons 18 (.node [3, 4, 5, 9, 12, 45] (.cons 45 (.node [3, 4, 6, 8, 12, 24] (.cons 24 (.node [3, 4, 6, 10, 12, 15] (.cons 15 (.node [3, 4, 6, 7, 14, 28] .nil) .nil)) .nil)) .nil)) .nil)))) .nil))))

private def subTree1 : CertTree :=
  (.node [2, 4, 6, 12] (.cons 4 (.node [2, 5, 6, 12, 20] (.cons 12 (.node [2, 5, 6, 10, 30] (.cons 30 (.node [2, 6, 9, 10, 15, 18] .nil) .nil)) (.cons 20 (.node [2, 5, 6, 8, 120] (.cons 120 (.node [2, 5, 6, 9, 45] (.cons 45 (.node [2, 5, 6, 10, 30] (.cons 30 (.node [2, 6, 9, 10, 15, 18] .nil) .nil)) .nil)) .nil)) .nil))) (.cons 6 (.node [2, 4, 5, 20] (.cons 5 (.node [2, 4, 10, 12, 15] .nil) (.cons 20 (.node [2, 4, 10, 12, 15] (.cons 10 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 4, 9, 12, 18] (.cons 12 (.node [2, 4, 7, 14, 28] .nil) (.cons 18 (.node [2, 4, 8, 12, 24] .nil) .nil))) .nil)) (.cons 12 (.node [2, 4, 8, 10, 40] (.cons 40 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 5, 8, 10, 24, 30] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) (.cons 15 (.node [2, 4, 7, 12, 42] (.cons 42 (.node [2, 4, 9, 12, 18] (.cons 18 (.node [2, 4, 8, 12, 24] (.cons 24 (.node [2, 4, 7, 14, 28] .nil) .nil)) .nil)) .nil)) .nil)))) .nil))) (.cons 12 (.node [2, 5, 6, 10, 30] (.cons 5 (.node [2, 6, 9, 10, 15, 18] (.cons 9 (.node [2, 4, 7, 14, 28] .nil) (.cons 10 (.node [2, 4, 7, 14, 28] .nil) (.cons 15 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 20, 30] .nil) .nil)) (.cons 18 (.node [2, 6, 8, 10, 15, 24] (.cons 24 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 20, 30] .nil) .nil)) .nil)) .nil))))) (.cons 10 (.node [2, 4, 5, 20] (.cons 20 (.node [2, 6, 8, 9, 18, 24] (.cons 8 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 18, 36] .nil) .nil)) (.cons 9 (.node [2, 5, 6, 8, 120] (.cons 120 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 5, 6, 14, 30, 35] .nil) .nil)) .nil)) (.cons 18 (.node [2, 5, 6, 9, 45] (.cons 45 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 5, 6, 8, 120] (.cons 120 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 4, 6, 21, 28] .nil) (.cons 28 (.node [2, 4, 6, 16, 48] (.cons 48 (.node [2, 5, 6, 14, 30, 35] .nil) .nil)) .nil))) .nil)) .nil)) .nil)) (.cons 24 (.node [2, 4, 6, 18, 36] (.cons 36 (.node [2, 6, 7, 9, 18, 42] (.cons 42 (.node [2, 5, 6, 9, 45] (.cons 45 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 5, 6, 14, 30, 35] (.cons 35 (.node [2, 4, 6, 16, 48] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) .nil))))) .nil)) (.cons 30 (.node [2, 4, 5, 20] (.cons 20 (.node [2, 6, 9, 10, 15, 18] (.cons 9 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 8, 10, 40] (.cons 8 (.node [2, 4, 7, 14, 28] .nil) (.cons 40 (.node [2, 5, 6, 8, 120] (.cons 120 (.node [2, 6, 8, 10, 15, 24] (.cons 15 (.node [2, 4, 7, 14, 28] .nil) (.cons 24 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 18, 36] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) (.cons 15 (.node [2, 5, 6, 9, 45] (.cons 45 (.node [2, 4, 8, 10, 40] (.cons 8 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 18, 36] .nil) .nil)) (.cons 40 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 5, 6, 8, 120] (.cons 120 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 4, 6, 21, 28] .nil) (.cons 28 (.node [2, 4, 6, 14, 84] (.cons 84 (.node [2, 4, 6, 16, 48] (.cons 48 (.node [2, 6, 8, 9, 18, 24] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)) .nil))) .nil)) (.cons 18 (.node [2, 5, 6, 9, 45] (.cons 45 (.node [2, 4, 6, 15, 60] (.cons 60 (.node [2, 6, 8, 10, 15, 24] (.cons 8 (.node [2, 4, 7, 14, 28] .nil) (.cons 24 (.node [2, 4, 8, 10, 40] (.cons 40 (.node [2, 6, 7, 10, 15, 42] (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 4, 6, 16, 48] (.cons 48 (.node [2, 4, 8, 9, 72] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil)))) .nil))))

private def subTree2 : CertTree :=
  (.node [2, 3, 10, 15] (.cons 10 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 3, 8, 24] (.cons 24 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 12, 21, 28] .nil) .nil)) .nil)) .nil)) (.cons 18 (.node [2, 3, 8, 24] (.cons 8 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 12, 21, 28] .nil) .nil)) (.cons 24 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 5, 8, 12, 15, 40] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 15 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)) .nil)) .nil)))) .nil)) .nil))) .nil))) (.cons 15 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 3, 8, 24] (.cons 8 (.node [2, 3, 12, 21, 28] .nil) (.cons 24 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 3, 12, 21, 28] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 21 (.node [2, 5, 7, 14, 20, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)))) .nil)) .nil))) (.cons 18 (.node [2, 3, 8, 24] (.cons 8 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)) .nil)) (.cons 24 (.node [2, 3, 7, 42] (.cons 7 (.node [2, 3, 12, 21, 28] .nil) (.cons 42 (.node [2, 3, 12, 21, 28] (.cons 12 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 5, 7, 14, 20, 28] (.cons 28 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) (.cons 21 (.node [2, 5, 9, 10, 12, 180] (.cons 180 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 20, 30] .nil) (.cons 22 (.node [2, 5, 7, 14, 20, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) (.cons 33 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 5, 7, 14, 20, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)) .nil)))) .nil)) (.cons 28 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 5, 9, 10, 12, 180] (.cons 180 (.node [2, 3, 12, 20, 30] (.cons 20 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 9, 30, 45] .nil) .nil)) (.cons 30 (.node [2, 5, 8, 10, 20, 40] (.cons 40 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) .nil)) .nil)) .nil)) .nil)))) .nil))) .nil))) .nil))) .nil)))

private def subTree3 : CertTree :=
  (.node [2, 3, 8, 24] (.cons 8 (.node [2, 3, 10, 15] (.cons 10 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 3, 7, 42] .nil) .nil)) (.cons 18 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] .nil) (.cons 28 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) .nil)) .nil))) (.cons 15 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)) (.cons 18 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] .nil) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil))) (.cons 24 (.node [2, 3, 10, 15] (.cons 10 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] .nil) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 12, 20, 30] .nil) .nil)) .nil)) .nil))) .nil)) (.cons 18 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 3, 7, 42] (.cons 7 (.node [2, 3, 12, 21, 28] .nil) (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 20, 30] .nil) (.cons 28 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) (.cons 28 (.node [2, 4, 12, 14, 15, 35] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 15 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) (.cons 35 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)) .nil)) .nil)))) .nil))) .nil))) .nil)) .nil))) (.cons 15 (.node [2, 4, 8, 10, 40] (.cons 40 (.node [2, 3, 9, 18] (.cons 9 (.node [2, 3, 7, 42] (.cons 42 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) (.cons 18 (.node [2, 4, 8, 9, 72] (.cons 72 (.node [2, 3, 7, 42] (.cons 7 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 20, 30] .nil) .nil)) (.cons 42 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 20, 30] .nil) (.cons 28 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 12 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 9, 30, 45] .nil) .nil)) (.cons 84 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 20, 30] .nil) (.cons 22 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 20, 30] (.cons 30 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil)) .nil)))) .nil))) .nil))) .nil)) .nil))) .nil)) .nil))) .nil)) .nil))) .nil)))

private def subTree4 : CertTree :=
  (.node [2, 3, 7, 42] (.cons 7 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 12, 21, 28] .nil) .nil)) (.cons 42 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 12, 21, 28] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 21 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 11, 22, 33] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)))) (.cons 28 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 4, 12, 14, 15, 35] (.cons 12 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 11, 22, 33] .nil) .nil)) (.cons 15 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 12, 18, 36] .nil) .nil)) .nil)) .nil)) (.cons 35 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 12, 18, 36] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)))) .nil)) .nil))) .nil)))

private def subTree5 : CertTree :=
  (.node [2, 5, 8, 12, 15, 40] (.cons 12 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 11, 22, 33] .nil) .nil)) (.cons 15 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)) (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [2, 3, 14, 15, 35] (.cons 14 (.node [2, 3, 12, 21, 28] .nil) (.cons 35 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 21, 28] .nil) .nil)) .nil))) .nil)) .nil)) .nil)) .nil))))

private def subTree6 : CertTree :=
  (.node [2, 5, 8, 12, 15, 40] (.cons 12 (.node [3, 4, 5, 8, 15, 40] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 4, 5, 36, 45] .nil) .nil)) (.cons 40 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [3, 4, 5, 7, 15, 140] (.cons 140 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 4, 5, 36, 45] .nil) (.cons 33 (.node [2, 3, 18, 21, 28, 36] (.cons 36 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil))) .nil)) .nil)) .nil))) (.cons 15 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] .nil) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 18, 36] .nil) (.cons 28 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil))) .nil)) .nil)))) .nil)) (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 18, 36] .nil) .nil)) (.cons 110 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 11, 22, 33] .nil) (.cons 36 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil))) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 11, 22, 33] .nil) (.cons 36 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil))) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)) .nil))))

private def subTree7 : CertTree :=
  (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 4, 12, 14, 15, 35] (.cons 12 (.node [2, 3, 14, 15, 35] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 8, 40, 60] .nil) .nil)) (.cons 33 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [3, 4, 5, 14, 18, 30, 35, 36] (.cons 36 (.node [2, 3, 8, 40, 60] .nil) .nil)) .nil)) .nil))) (.cons 35 (.node [3, 4, 5, 8, 15, 40] (.cons 40 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [3, 4, 5, 7, 15, 140] (.cons 140 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 4, 5, 36, 45] .nil) (.cons 33 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)) .nil))) (.cons 15 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 22 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [3, 4, 5, 12, 14, 30, 35] (.cons 35 (.node [2, 4, 5, 36, 45] .nil) .nil)) (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 4, 5, 36, 45] .nil) .nil)) (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 8, 40, 60] .nil) (.cons 48 (.node [2, 4, 8, 16, 18, 144] (.cons 144 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)))) .nil)) .nil)) (.cons 35 (.node [2, 5, 8, 12, 15, 40] (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 110 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil)) (.cons 36 (.node [3, 4, 5, 12, 15, 18, 90] (.cons 90 (.node [2, 4, 8, 15, 18, 360] (.cons 360 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] .nil) (.cons 48 (.node [2, 4, 8, 16, 18, 144] (.cons 144 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 14, 21, 30, 70] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)))) .nil))

private def subTree8 : CertTree :=
  (.node [2, 3, 7, 42] (.cons 7 (.node [3, 4, 5, 9, 12, 45] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 45 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 14, 15, 35] .nil) .nil)) (.cons 28 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) .nil))) (.cons 42 (.node [3, 4, 5, 9, 12, 45] (.cons 12 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 15, 24, 30, 40] (.cons 40 (.node [2, 3, 9, 30, 45] .nil) .nil)) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [3, 4, 5, 15, 21, 24, 28, 40] (.cons 40 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) .nil))) (.cons 28 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 14, 15, 35] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 9, 30, 45] .nil) .nil)) (.cons 35 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [3, 4, 5, 7, 15, 140] (.cons 140 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 30, 45] .nil) (.cons 33 (.node [2, 3, 15, 24, 30, 40] (.cons 40 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 45 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 15, 24, 30, 40] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 15, 24, 30, 40] (.cons 40 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 15, 24, 30, 40] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [3, 4, 5, 12, 15, 24, 40] (.cons 40 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 7, 9, 12, 14, 126] (.cons 126 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 14, 15, 35] (.cons 15 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] .nil) (.cons 48 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 27, 54] .nil) (.cons 33 (.node [3, 4, 5, 12, 14, 30, 35] (.cons 35 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil))) (.cons 35 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 12, 16, 48] .nil) (.cons 110 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] .nil) (.cons 48 (.node [3, 4, 5, 12, 15, 16, 240] (.cons 240 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 27, 54] .nil) (.cons 33 (.node [2, 3, 15, 24, 30, 40] (.cons 40 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil))) .nil))) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)) .nil))) .nil))) .nil)))

private def subTree9 : CertTree :=
  (.node [3, 4, 5, 9, 12, 45] (.cons 12 (.node [3, 4, 5, 8, 15, 40] (.cons 15 (.node [2, 3, 11, 22, 33] .nil) (.cons 40 (.node [2, 3, 14, 15, 35] (.cons 35 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) .nil))) (.cons 45 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 5, 8, 12, 15, 40] (.cons 15 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 3, 14, 15, 35] (.cons 14 (.node [2, 3, 12, 21, 28] .nil) (.cons 35 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 11, 15, 110] (.cons 110 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)))

private def subTree10 : CertTree :=
  (.node [2, 4, 7, 14, 28] (.cons 14 (.node [3, 4, 5, 8, 15, 40] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) .nil))) (.cons 40 (.node [3, 4, 5, 7, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 9, 30, 45] .nil) (.cons 110 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [2, 3, 16, 21, 28, 48] (.cons 28 (.node [2, 3, 9, 30, 45] .nil) (.cons 48 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [2, 3, 16, 21, 28, 48] (.cons 28 (.node [2, 3, 9, 30, 45] .nil) (.cons 48 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil))) .nil))) .nil)) .nil))) (.cons 28 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 14, 15, 35] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 9, 30, 45] .nil) (.cons 22 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) (.cons 45 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 40, 60] .nil) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) (.cons 45 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 40, 60] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil)))) (.cons 35 (.node [3, 4, 5, 8, 15, 40] (.cons 40 (.node [3, 4, 5, 7, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 110 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) (.cons 45 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 9, 21, 126] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) (.cons 45 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil))) .nil)) .nil)))

private def subTree11 : CertTree :=
  (.node [2, 5, 8, 12, 15, 40] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 40, 60] .nil) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 40, 60] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) (.cons 110 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] .nil) (.cons 48 (.node [3, 4, 5, 12, 15, 16, 240] (.cons 240 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 28, 70] .nil) .nil)) (.cons 33 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 7, 8, 15, 28, 35, 56] .nil) .nil)) .nil))) .nil)) .nil))) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] .nil) (.cons 48 (.node [3, 4, 5, 12, 15, 16, 240] (.cons 240 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 27, 54] .nil) (.cons 33 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)))

private def subTree12 : CertTree :=
  (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 7, 9, 12, 14, 126] (.cons 126 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 14, 15, 35] (.cons 15 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [3, 4, 5, 12, 14, 30, 35] (.cons 35 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) (.cons 22 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) (.cons 48 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [3, 4, 5, 12, 14, 30, 35] (.cons 35 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 7, 12, 14, 16, 21, 112] (.cons 112 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) .nil)) .nil)) .nil))) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) (.cons 48 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [3, 4, 5, 12, 14, 30, 35] (.cons 35 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 7, 12, 14, 16, 21, 112] (.cons 112 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 12, 14, 30, 35] .nil) .nil)) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)))) (.cons 35 (.node [2, 5, 8, 12, 15, 40] (.cons 40 (.node [2, 3, 12, 15, 60] (.cons 60 (.node [2, 5, 7, 12, 15, 140] (.cons 140 (.node [2, 3, 11, 15, 110] (.cons 11 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) (.cons 110 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 9, 27, 54] .nil) (.cons 33 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 14, 21, 30, 70] .nil) .nil)) .nil))) (.cons 48 (.node [3, 4, 5, 12, 15, 16, 240] (.cons 240 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 3, 9, 27, 54] .nil) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 3, 9, 27, 54] .nil) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))

private def subTree13 : CertTree :=
  (.node [2, 3, 7, 42] (.cons 7 (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 3, 11, 22, 33] .nil) (.cons 30 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 21, 28] .nil) .nil)) .nil))) (.cons 42 (.node [2, 4, 7, 10, 140] (.cons 140 (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 10, 24, 40] .nil) .nil)) (.cons 28 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [3, 4, 5, 10, 18, 30, 36] (.cons 36 (.node [2, 3, 10, 24, 40] .nil) .nil)) (.cons 33 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 30 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] .nil) (.cons 22 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 21, 28] .nil) .nil)) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 18, 36] .nil) .nil)) .nil)) .nil)) .nil)))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 18, 36] .nil) (.cons 22 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 10, 24, 40] .nil) (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 10, 24, 40] .nil) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 4, 5, 36, 45] .nil) .nil)) (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 10, 18, 90] .nil) .nil)) .nil)) .nil))) .nil)) .nil)))) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)))

private def subTree14 : CertTree :=
  (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 4, 5, 36, 45] .nil) (.cons 33 (.node [3, 4, 5, 10, 21, 28, 30] .nil) .nil))) (.cons 30 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] .nil) (.cons 22 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 18, 36] .nil) .nil)) .nil)) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 21, 28] (.cons 28 (.node [2, 3, 12, 18, 36] .nil) .nil)) .nil)) .nil)) .nil)) .nil)))) .nil)) .nil)))

private def subTree15 : CertTree :=
  (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 4, 5, 36, 45] .nil) (.cons 22 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [3, 4, 5, 10, 21, 28, 30] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil)) .nil)) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [2, 4, 5, 36, 45] .nil) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [3, 4, 5, 10, 21, 28, 30] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)))) (.cons 28 (.node [2, 5, 8, 10, 14, 280] (.cons 280 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [3, 4, 5, 10, 18, 30, 36] (.cons 36 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil)) (.cons 22 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [3, 4, 5, 10, 18, 30, 36] .nil) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 10, 18, 90] (.cons 18 (.node [2, 4, 5, 36, 45] .nil) (.cons 90 (.node [2, 4, 8, 16, 18, 144] (.cons 144 (.node [3, 4, 5, 10, 18, 30, 36] (.cons 30 (.node [2, 4, 5, 36, 45] .nil) (.cons 36 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [3, 4, 5, 10, 18, 30, 36] .nil) .nil)) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 10, 18, 90] (.cons 18 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 4, 5, 30, 60] .nil) .nil)) (.cons 90 (.node [2, 4, 8, 16, 18, 144] (.cons 144 (.node [3, 4, 5, 10, 18, 30, 36] (.cons 30 (.node [2, 3, 8, 32, 96] (.cons 96 (.node [2, 4, 5, 36, 45] .nil) .nil)) (.cons 36 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil))) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)))) .nil)) .nil)) .nil)))

private def subTree16 : CertTree :=
  (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 21, 28] .nil) .nil)) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 4, 5, 28, 70] .nil) .nil)) .nil)) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 4, 5, 28, 70] .nil) .nil)) .nil)) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 12, 18, 36] (.cons 36 (.node [2, 3, 10, 18, 90] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [2, 5, 8, 10, 14, 280] (.cons 280 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 4, 5, 36, 45] .nil) (.cons 36 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil))) (.cons 22 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 8, 36, 72] .nil) .nil)) .nil)) .nil)) (.cons 36 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [3, 4, 5, 10, 14, 35, 60] .nil) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 5, 10, 14, 35, 60] (.cons 60 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 18, 36] (.cons 18 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 4, 5, 36, 45] .nil) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil)) .nil))) (.cons 36 (.node [2, 3, 10, 18, 90] (.cons 90 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 8, 32, 96] .nil) .nil)) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 4, 8, 16, 18, 144] (.cons 144 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [3, 4, 5, 10, 14, 35, 60] (.cons 60 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)))) .nil)) .nil)) .nil)) .nil))) .nil))

private def subTree17 : CertTree :=
  (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 11, 22, 33] (.cons 22 (.node [2, 3, 10, 24, 40] .nil) (.cons 33 (.node [2, 3, 10, 24, 40] .nil) .nil))) .nil)) (.cons 30 (.node [3, 4, 5, 9, 12, 45] (.cons 45 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 11, 22, 33] (.cons 33 (.node [2, 3, 10, 24, 40] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 11, 22, 33] .nil) .nil)) .nil))) .nil)) .nil)))

private def subTree18 : CertTree :=
  (.node [2, 4, 7, 10, 140] (.cons 140 (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 10, 24, 40] .nil) (.cons 22 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [3, 4, 5, 10, 21, 28, 30] (.cons 30 (.node [2, 3, 10, 24, 40] .nil) .nil)) .nil)) .nil)) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)))) (.cons 28 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 9, 30, 45] .nil) .nil)) (.cons 22 (.node [2, 3, 10, 24, 40] (.cons 24 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) (.cons 40 (.node [2, 3, 9, 24, 72] (.cons 72 (.node [2, 4, 7, 21, 24, 56] (.cons 56 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 10, 24, 40] (.cons 24 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) (.cons 40 (.node [2, 3, 9, 24, 72] (.cons 72 (.node [2, 4, 7, 21, 24, 56] (.cons 56 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil))) (.cons 30 (.node [3, 4, 5, 9, 12, 45] (.cons 45 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] .nil) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 28 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 12, 16, 48] .nil) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 12, 16, 48] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 10, 24, 40] .nil) .nil)) .nil))) .nil)) .nil)) .nil)))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 7, 9, 12, 14, 126] (.cons 126 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 10, 24, 40] .nil) .nil)) (.cons 22 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 48 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 10, 24, 40] (.cons 24 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 25, 100] .nil) .nil)) (.cons 40 (.node [2, 4, 7, 21, 24, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 9, 24, 72] .nil) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 10, 24, 40] (.cons 40 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 48 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 3, 10, 24, 40] (.cons 24 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 25, 100] .nil) .nil)) (.cons 40 (.node [2, 4, 7, 21, 24, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 9, 24, 72] .nil) .nil)) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))) .nil))

private def subTree19 : CertTree :=
  (.node [3, 4, 5, 10, 12, 30] (.cons 12 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 9, 30, 45] .nil) (.cons 22 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [3, 4, 5, 10, 21, 28, 30] .nil) .nil)) .nil)) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [3, 4, 5, 10, 21, 28, 30] .nil) .nil)) .nil)) .nil)) .nil)) .nil)))) (.cons 30 (.node [3, 4, 5, 9, 12, 45] (.cons 45 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] .nil) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil)) .nil)))

private def subTree20 : CertTree :=
  (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) (.cons 22 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [3, 4, 5, 10, 21, 28, 30] .nil) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [3, 4, 5, 10, 21, 28, 30] (.cons 28 (.node [2, 3, 9, 30, 45] .nil) (.cons 30 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [3, 4, 5, 10, 21, 28, 30] .nil) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 5, 21, 420] (.cons 420 (.node [3, 4, 5, 10, 21, 28, 30] (.cons 28 (.node [2, 3, 9, 30, 45] .nil) (.cons 30 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil))))

private def subTree21 : CertTree :=
  (.node [2, 5, 8, 10, 14, 280] (.cons 280 (.node [3, 4, 5, 7, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [2, 3, 9, 30, 45] .nil) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 9, 30, 45] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 22 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 45 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 3, 9, 27, 54] (.cons 27 (.node [2, 4, 5, 36, 45] .nil) (.cons 54 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil))) (.cons 45 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [3, 5, 7, 8, 10, 21, 30, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 5, 8, 10, 16, 80] (.cons 16 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] .nil) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 3, 9, 30, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [2, 5, 7, 10, 21, 105] (.cons 21 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 4, 5, 36, 45] (.cons 45 (.node [2, 3, 9, 27, 54] .nil) .nil)) (.cons 45 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) (.cons 105 (.node [2, 3, 9, 21, 126] (.cons 126 (.node [2, 4, 8, 14, 21, 168] (.cons 168 (.node [2, 3, 9, 30, 45] (.cons 30 (.node [2, 3, 9, 27, 54] (.cons 27 (.node [2, 4, 5, 36, 45] .nil) (.cons 54 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 4, 5, 36, 45] .nil) .nil)) .nil))) (.cons 45 (.node [3, 4, 5, 10, 16, 30, 48] (.cons 48 (.node [3, 5, 7, 8, 10, 21, 30, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 30, 60] .nil) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil))

private def subTree22 : CertTree :=
  (.node [3, 4, 5, 9, 12, 45] (.cons 45 (.node [3, 4, 5, 8, 12, 120] (.cons 120 (.node [2, 4, 7, 14, 28] (.cons 14 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] .nil) (.cons 28 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 3, 9, 27, 54] .nil) .nil)) .nil))) (.cons 22 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 9, 27, 54] .nil) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 28, 70] .nil) .nil)) .nil)) .nil))) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 21, 28] (.cons 21 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 9, 27, 54] .nil) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 28, 70] (.cons 70 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) .nil)) .nil))) (.cons 28 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 12, 16, 48] (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) (.cons 28 (.node [2, 3, 12, 14, 84] (.cons 84 (.node [3, 4, 7, 9, 12, 14, 126] (.cons 126 (.node [2, 5, 8, 10, 14, 280] (.cons 280 (.node [2, 5, 7, 12, 14, 420] (.cons 420 (.node [2, 3, 11, 22, 33] (.cons 11 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [2, 3, 9, 27, 54] .nil) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil)) .nil))) (.cons 22 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 3, 9, 27, 54] .nil) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) .nil))) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 33, 88] .nil) .nil)) .nil)) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [3, 4, 7, 12, 14, 16, 21, 112] (.cons 112 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 10, 14, 35, 60] .nil) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) (.cons 33 (.node [2, 3, 9, 22, 99] (.cons 99 (.node [2, 4, 5, 22, 220] (.cons 220 (.node [2, 3, 12, 16, 48] (.cons 16 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 3, 9, 27, 54] .nil) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 4, 5, 48, 60, 80] .nil) .nil)) .nil)) .nil))) (.cons 48 (.node [2, 5, 8, 10, 16, 80] (.cons 80 (.node [2, 3, 10, 16, 240] (.cons 240 (.node [3, 4, 5, 12, 14, 21, 70] (.cons 21 (.node [2, 4, 5, 25, 100] (.cons 100 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) (.cons 70 (.node [3, 4, 7, 8, 12, 21, 56] (.cons 56 (.node [2, 5, 7, 10, 21, 105] (.cons 105 (.node [3, 4, 7, 12, 14, 16, 21, 112] (.cons 112 (.node [2, 3, 9, 27, 54] (.cons 54 (.node [3, 4, 5, 10, 14, 35, 60] (.cons 60 (.node [2, 3, 8, 32, 96] .nil) .nil)) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil)) .nil))) .nil)) .nil)) .nil)))) .nil)) .nil)) .nil)) .nil)) .nil))) .nil)) .nil))

private theorem check_subTree0 :
    checkTree [2, 1] [] 2494800 subTree0 = true := by
  decide

private theorem check_subTree1 :
    checkTree [3, 1] [2] 2217600 subTree1 = true := by
  decide

private theorem check_subTree2 :
    checkTree [4, 6, 1] [3, 2] 2356200 subTree2 = true := by
  decide

private theorem check_subTree3 :
    checkTree [5, 6, 1] [4, 3, 2] 2273040 subTree3 = true := by
  decide

private theorem check_subTree4 :
    checkTree [8, 9, 10, 20, 6, 1] [5, 4, 3, 2] 2582580 subTree4 = true := by
  decide

private theorem check_subTree5 :
    checkTree [7, 24, 9, 10, 20, 6, 1] [8, 5, 4, 3, 2] 2681580 subTree5 = true := by
  decide

private theorem check_subTree6 :
    checkTree [14, 42, 24, 9, 10, 20, 6, 1] [7, 8, 5, 4, 3, 2] 2602380 subTree6 = true := by
  decide

private theorem check_subTree7 :
    checkTree [28, 42, 24, 9, 10, 20, 6, 1] [14, 7, 8, 5, 4, 3, 2] 2542980 subTree7 = true := by
  decide

private theorem check_subTree8 :
    checkTree [8, 18, 10, 20, 6, 1] [9, 5, 4, 3, 2] 2490180 subTree8 = true := by
  decide

private theorem check_subTree9 :
    checkTree [7, 72, 24, 18, 10, 20, 6, 1] [8, 9, 5, 4, 3, 2] 2612280 subTree9 = true := by
  decide

private theorem check_subTree10 :
    checkTree [12, 42, 72, 24, 18, 10, 20, 6, 1] [7, 8, 9, 5, 4, 3, 2] 2552880 subTree10 = true := by
  decide

private theorem check_subTree11 :
    checkTree [14, 120, 45, 42, 72, 24, 18, 10, 20, 6, 1] [12, 7, 8, 9, 5, 4, 3, 2] 2583900 subTree11 = true := by
  decide

private theorem check_subTree12 :
    checkTree [28, 120, 45, 42, 72, 24, 18, 10, 20, 6, 1] [14, 12, 7, 8, 9, 5, 4, 3, 2] 2524500 subTree12 = true := by
  decide

private theorem check_subTree13 :
    checkTree [8, 9, 15, 20, 6, 1] [10, 5, 4, 3, 2] 2527140 subTree13 = true := by
  decide

private theorem check_subTree14 :
    checkTree [7, 40, 24, 9, 15, 20, 6, 1] [8, 10, 5, 4, 3, 2] 2667720 subTree14 = true := by
  decide

private theorem check_subTree15 :
    checkTree [12, 140, 42, 40, 24, 9, 15, 20, 6, 1] [7, 8, 10, 5, 4, 3, 2] 2620200 subTree15 = true := by
  decide

private theorem check_subTree16 :
    checkTree [30, 140, 42, 40, 24, 9, 15, 20, 6, 1] [12, 7, 8, 10, 5, 4, 3, 2] 2537040 subTree16 = true := by
  decide

private theorem check_subTree17 :
    checkTree [7, 8, 180, 18, 15, 20, 6, 1] [9, 10, 5, 4, 3, 2] 2681580 subTree17 = true := by
  decide

private theorem check_subTree18 :
    checkTree [42, 8, 180, 18, 15, 20, 6, 1] [7, 9, 10, 5, 4, 3, 2] 2483580 subTree18 = true := by
  decide

private theorem check_subTree19 :
    checkTree [7, 72, 40, 24, 180, 18, 15, 20, 6, 1] [8, 9, 10, 5, 4, 3, 2] 2607660 subTree19 = true := by
  decide

private theorem check_subTree20 :
    checkTree [14, 12, 140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [7, 8, 9, 10, 5, 4, 3, 2] 2678940 subTree20 = true := by
  decide

private theorem check_subTree21 :
    checkTree [28, 12, 140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [14, 7, 8, 9, 10, 5, 4, 3, 2] 2619540 subTree21 = true := by
  decide

private theorem check_subTree22 :
    checkTree [30, 140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [12, 7, 8, 9, 10, 5, 4, 3, 2] 2476980 subTree22 = true := by
  decide

private def spineTree6 : CertTree :=
  .node [2, 4, 7, 14, 28] (.cons 14 subTree6 (.cons 28 subTree7 .nil))

private theorem check_spineTree6 :
    checkTree [42, 24, 9, 10, 20, 6, 1] [7, 8, 5, 4, 3, 2] 2483580 spineTree6 = true := by
  have hv : isValidRep [42, 24, 9, 10, 20, 6, 1] [2, 4, 7, 14, 28] = true := by decide
  have hf : ([2, 4, 7, 14, 28]).filter (fun d => !([7, 8, 5, 4, 3, 2]).contains d && decide (2483580 + L / d < limit)) = [14, 28] := by decide
  rw [spineTree6, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2483580 + L / 14 = 2602380 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree6, Bool.true_and]
  have hs1 : 2483580 + L / 28 = 2542980 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree7, Bool.true_and]
  rfl

private def spineTree5 : CertTree :=
  .node [2, 3, 7, 42] (.cons 7 subTree5 (.cons 42 spineTree6 .nil))

private theorem check_spineTree5 :
    checkTree [24, 9, 10, 20, 6, 1] [8, 5, 4, 3, 2] 2443980 spineTree5 = true := by
  have hv : isValidRep [24, 9, 10, 20, 6, 1] [2, 3, 7, 42] = true := by decide
  have hf : ([2, 3, 7, 42]).filter (fun d => !([8, 5, 4, 3, 2]).contains d && decide (2443980 + L / d < limit)) = [7, 42] := by decide
  rw [spineTree5, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2443980 + L / 7 = 2681580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree5, Bool.true_and]
  have hs1 : 2443980 + L / 42 = 2483580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree6, Bool.true_and]
  rfl

private def spineTree4 : CertTree :=
  .node [2, 3, 8, 24] (.cons 8 subTree4 (.cons 24 spineTree5 .nil))

private theorem check_spineTree4 :
    checkTree [9, 10, 20, 6, 1] [5, 4, 3, 2] 2374680 spineTree4 = true := by
  have hv : isValidRep [9, 10, 20, 6, 1] [2, 3, 8, 24] = true := by decide
  have hf : ([2, 3, 8, 24]).filter (fun d => !([5, 4, 3, 2]).contains d && decide (2374680 + L / d < limit)) = [8, 24] := by decide
  rw [spineTree4, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2374680 + L / 8 = 2582580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree4, Bool.true_and]
  have hs1 : 2374680 + L / 24 = 2443980 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree5, Bool.true_and]
  rfl

private def spineTree12 : CertTree :=
  .node [2, 4, 7, 14, 28] (.cons 14 subTree11 (.cons 28 subTree12 .nil))

private theorem check_spineTree12 :
    checkTree [120, 45, 42, 72, 24, 18, 10, 20, 6, 1] [12, 7, 8, 9, 5, 4, 3, 2] 2465100 spineTree12 = true := by
  have hv : isValidRep [120, 45, 42, 72, 24, 18, 10, 20, 6, 1] [2, 4, 7, 14, 28] = true := by decide
  have hf : ([2, 4, 7, 14, 28]).filter (fun d => !([12, 7, 8, 9, 5, 4, 3, 2]).contains d && decide (2465100 + L / d < limit)) = [14, 28] := by decide
  rw [spineTree12, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2465100 + L / 14 = 2583900 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree11, Bool.true_and]
  have hs1 : 2465100 + L / 28 = 2524500 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree12, Bool.true_and]
  rfl

private def spineTree11 : CertTree :=
  .node [3, 4, 5, 8, 12, 120] (.cons 120 spineTree12 .nil)

private theorem check_spineTree11 :
    checkTree [45, 42, 72, 24, 18, 10, 20, 6, 1] [12, 7, 8, 9, 5, 4, 3, 2] 2451240 spineTree11 = true := by
  have hv : isValidRep [45, 42, 72, 24, 18, 10, 20, 6, 1] [3, 4, 5, 8, 12, 120] = true := by decide
  have hf : ([3, 4, 5, 8, 12, 120]).filter (fun d => !([12, 7, 8, 9, 5, 4, 3, 2]).contains d && decide (2451240 + L / d < limit)) = [120] := by decide
  rw [spineTree11, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2451240 + L / 120 = 2465100 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree12, Bool.true_and]
  rfl

private def spineTree10 : CertTree :=
  .node [3, 4, 5, 9, 12, 45] (.cons 12 subTree10 (.cons 45 spineTree11 .nil))

private theorem check_spineTree10 :
    checkTree [42, 72, 24, 18, 10, 20, 6, 1] [7, 8, 9, 5, 4, 3, 2] 2414280 spineTree10 = true := by
  have hv : isValidRep [42, 72, 24, 18, 10, 20, 6, 1] [3, 4, 5, 9, 12, 45] = true := by decide
  have hf : ([3, 4, 5, 9, 12, 45]).filter (fun d => !([7, 8, 9, 5, 4, 3, 2]).contains d && decide (2414280 + L / d < limit)) = [12, 45] := by decide
  rw [spineTree10, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2414280 + L / 12 = 2552880 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree10, Bool.true_and]
  have hs1 : 2414280 + L / 45 = 2451240 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree11, Bool.true_and]
  rfl

private def spineTree9 : CertTree :=
  .node [2, 3, 7, 42] (.cons 7 subTree9 (.cons 42 spineTree10 .nil))

private theorem check_spineTree9 :
    checkTree [72, 24, 18, 10, 20, 6, 1] [8, 9, 5, 4, 3, 2] 2374680 spineTree9 = true := by
  have hv : isValidRep [72, 24, 18, 10, 20, 6, 1] [2, 3, 7, 42] = true := by decide
  have hf : ([2, 3, 7, 42]).filter (fun d => !([8, 9, 5, 4, 3, 2]).contains d && decide (2374680 + L / d < limit)) = [7, 42] := by decide
  rw [spineTree9, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2374680 + L / 7 = 2612280 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree9, Bool.true_and]
  have hs1 : 2374680 + L / 42 = 2414280 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree10, Bool.true_and]
  rfl

private def spineTree8 : CertTree :=
  .node [2, 4, 8, 9, 72] (.cons 72 spineTree9 .nil)

private theorem check_spineTree8 :
    checkTree [24, 18, 10, 20, 6, 1] [8, 9, 5, 4, 3, 2] 2351580 spineTree8 = true := by
  have hv : isValidRep [24, 18, 10, 20, 6, 1] [2, 4, 8, 9, 72] = true := by decide
  have hf : ([2, 4, 8, 9, 72]).filter (fun d => !([8, 9, 5, 4, 3, 2]).contains d && decide (2351580 + L / d < limit)) = [72] := by decide
  rw [spineTree8, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2351580 + L / 72 = 2374680 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree9, Bool.true_and]
  rfl

private def spineTree7 : CertTree :=
  .node [2, 3, 8, 24] (.cons 8 subTree8 (.cons 24 spineTree8 .nil))

private theorem check_spineTree7 :
    checkTree [18, 10, 20, 6, 1] [9, 5, 4, 3, 2] 2282280 spineTree7 = true := by
  have hv : isValidRep [18, 10, 20, 6, 1] [2, 3, 8, 24] = true := by decide
  have hf : ([2, 3, 8, 24]).filter (fun d => !([9, 5, 4, 3, 2]).contains d && decide (2282280 + L / d < limit)) = [8, 24] := by decide
  rw [spineTree7, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2282280 + L / 8 = 2490180 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree8, Bool.true_and]
  have hs1 : 2282280 + L / 24 = 2351580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree8, Bool.true_and]
  rfl

private def spineTree3 : CertTree :=
  .node [2, 3, 9, 18] (.cons 9 spineTree4 (.cons 18 spineTree7 .nil))

private theorem check_spineTree3 :
    checkTree [10, 20, 6, 1] [5, 4, 3, 2] 2189880 spineTree3 = true := by
  have hv : isValidRep [10, 20, 6, 1] [2, 3, 9, 18] = true := by decide
  have hf : ([2, 3, 9, 18]).filter (fun d => !([5, 4, 3, 2]).contains d && decide (2189880 + L / d < limit)) = [9, 18] := by decide
  rw [spineTree3, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2189880 + L / 9 = 2374680 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree4, Bool.true_and]
  have hs1 : 2189880 + L / 18 = 2282280 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree7, Bool.true_and]
  rfl

private def spineTree18 : CertTree :=
  .node [3, 4, 5, 10, 12, 30] (.cons 12 subTree15 (.cons 30 subTree16 .nil))

private theorem check_spineTree18 :
    checkTree [140, 42, 40, 24, 9, 15, 20, 6, 1] [7, 8, 10, 5, 4, 3, 2] 2481600 spineTree18 = true := by
  have hv : isValidRep [140, 42, 40, 24, 9, 15, 20, 6, 1] [3, 4, 5, 10, 12, 30] = true := by decide
  have hf : ([3, 4, 5, 10, 12, 30]).filter (fun d => !([7, 8, 10, 5, 4, 3, 2]).contains d && decide (2481600 + L / d < limit)) = [12, 30] := by decide
  rw [spineTree18, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2481600 + L / 12 = 2620200 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree15, Bool.true_and]
  have hs1 : 2481600 + L / 30 = 2537040 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree16, Bool.true_and]
  rfl

private def spineTree17 : CertTree :=
  .node [2, 4, 7, 10, 140] (.cons 140 spineTree18 .nil)

private theorem check_spineTree17 :
    checkTree [42, 40, 24, 9, 15, 20, 6, 1] [7, 8, 10, 5, 4, 3, 2] 2469720 spineTree17 = true := by
  have hv : isValidRep [42, 40, 24, 9, 15, 20, 6, 1] [2, 4, 7, 10, 140] = true := by decide
  have hf : ([2, 4, 7, 10, 140]).filter (fun d => !([7, 8, 10, 5, 4, 3, 2]).contains d && decide (2469720 + L / d < limit)) = [140] := by decide
  rw [spineTree17, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2469720 + L / 140 = 2481600 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree18, Bool.true_and]
  rfl

private def spineTree16 : CertTree :=
  .node [2, 3, 7, 42] (.cons 7 subTree14 (.cons 42 spineTree17 .nil))

private theorem check_spineTree16 :
    checkTree [40, 24, 9, 15, 20, 6, 1] [8, 10, 5, 4, 3, 2] 2430120 spineTree16 = true := by
  have hv : isValidRep [40, 24, 9, 15, 20, 6, 1] [2, 3, 7, 42] = true := by decide
  have hf : ([2, 3, 7, 42]).filter (fun d => !([8, 10, 5, 4, 3, 2]).contains d && decide (2430120 + L / d < limit)) = [7, 42] := by decide
  rw [spineTree16, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2430120 + L / 7 = 2667720 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree14, Bool.true_and]
  have hs1 : 2430120 + L / 42 = 2469720 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree17, Bool.true_and]
  rfl

private def spineTree15 : CertTree :=
  .node [2, 4, 8, 10, 40] (.cons 40 spineTree16 .nil)

private theorem check_spineTree15 :
    checkTree [24, 9, 15, 20, 6, 1] [8, 10, 5, 4, 3, 2] 2388540 spineTree15 = true := by
  have hv : isValidRep [24, 9, 15, 20, 6, 1] [2, 4, 8, 10, 40] = true := by decide
  have hf : ([2, 4, 8, 10, 40]).filter (fun d => !([8, 10, 5, 4, 3, 2]).contains d && decide (2388540 + L / d < limit)) = [40] := by decide
  rw [spineTree15, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2388540 + L / 40 = 2430120 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree16, Bool.true_and]
  rfl

private def spineTree14 : CertTree :=
  .node [2, 3, 8, 24] (.cons 8 subTree13 (.cons 24 spineTree15 .nil))

private theorem check_spineTree14 :
    checkTree [9, 15, 20, 6, 1] [10, 5, 4, 3, 2] 2319240 spineTree14 = true := by
  have hv : isValidRep [9, 15, 20, 6, 1] [2, 3, 8, 24] = true := by decide
  have hf : ([2, 3, 8, 24]).filter (fun d => !([10, 5, 4, 3, 2]).contains d && decide (2319240 + L / d < limit)) = [8, 24] := by decide
  rw [spineTree14, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2319240 + L / 8 = 2527140 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree13, Bool.true_and]
  have hs1 : 2319240 + L / 24 = 2388540 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree15, Bool.true_and]
  rfl

private def spineTree21 : CertTree :=
  .node [2, 3, 7, 42] (.cons 7 subTree17 (.cons 42 subTree18 .nil))

private theorem check_spineTree21 :
    checkTree [8, 180, 18, 15, 20, 6, 1] [9, 10, 5, 4, 3, 2] 2443980 spineTree21 = true := by
  have hv : isValidRep [8, 180, 18, 15, 20, 6, 1] [2, 3, 7, 42] = true := by decide
  have hf : ([2, 3, 7, 42]).filter (fun d => !([9, 10, 5, 4, 3, 2]).contains d && decide (2443980 + L / d < limit)) = [7, 42] := by decide
  rw [spineTree21, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2443980 + L / 7 = 2681580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree17, Bool.true_and]
  have hs1 : 2443980 + L / 42 = 2483580 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree18, Bool.true_and]
  rfl

private def spineTree27 : CertTree :=
  .node [2, 4, 7, 14, 28] (.cons 14 subTree20 (.cons 28 subTree21 .nil))

private theorem check_spineTree27 :
    checkTree [12, 140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [7, 8, 9, 10, 5, 4, 3, 2] 2560140 spineTree27 = true := by
  have hv : isValidRep [12, 140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [2, 4, 7, 14, 28] = true := by decide
  have hf : ([2, 4, 7, 14, 28]).filter (fun d => !([7, 8, 9, 10, 5, 4, 3, 2]).contains d && decide (2560140 + L / d < limit)) = [14, 28] := by decide
  rw [spineTree27, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2560140 + L / 14 = 2678940 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree20, Bool.true_and]
  have hs1 : 2560140 + L / 28 = 2619540 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree21, Bool.true_and]
  rfl

private def spineTree26 : CertTree :=
  .node [3, 4, 5, 10, 12, 30] (.cons 12 spineTree27 (.cons 30 subTree22 .nil))

private theorem check_spineTree26 :
    checkTree [140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [7, 8, 9, 10, 5, 4, 3, 2] 2421540 spineTree26 = true := by
  have hv : isValidRep [140, 42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [3, 4, 5, 10, 12, 30] = true := by decide
  have hf : ([3, 4, 5, 10, 12, 30]).filter (fun d => !([7, 8, 9, 10, 5, 4, 3, 2]).contains d && decide (2421540 + L / d < limit)) = [12, 30] := by decide
  rw [spineTree26, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2421540 + L / 12 = 2560140 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree27, Bool.true_and]
  have hs1 : 2421540 + L / 30 = 2476980 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree22, Bool.true_and]
  rfl

private def spineTree25 : CertTree :=
  .node [2, 4, 7, 10, 140] (.cons 140 spineTree26 .nil)

private theorem check_spineTree25 :
    checkTree [42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [7, 8, 9, 10, 5, 4, 3, 2] 2409660 spineTree25 = true := by
  have hv : isValidRep [42, 72, 40, 24, 180, 18, 15, 20, 6, 1] [2, 4, 7, 10, 140] = true := by decide
  have hf : ([2, 4, 7, 10, 140]).filter (fun d => !([7, 8, 9, 10, 5, 4, 3, 2]).contains d && decide (2409660 + L / d < limit)) = [140] := by decide
  rw [spineTree25, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2409660 + L / 140 = 2421540 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree26, Bool.true_and]
  rfl

private def spineTree24 : CertTree :=
  .node [2, 3, 7, 42] (.cons 7 subTree19 (.cons 42 spineTree25 .nil))

private theorem check_spineTree24 :
    checkTree [72, 40, 24, 180, 18, 15, 20, 6, 1] [8, 9, 10, 5, 4, 3, 2] 2370060 spineTree24 = true := by
  have hv : isValidRep [72, 40, 24, 180, 18, 15, 20, 6, 1] [2, 3, 7, 42] = true := by decide
  have hf : ([2, 3, 7, 42]).filter (fun d => !([8, 9, 10, 5, 4, 3, 2]).contains d && decide (2370060 + L / d < limit)) = [7, 42] := by decide
  rw [spineTree24, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2370060 + L / 7 = 2607660 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree19, Bool.true_and]
  have hs1 : 2370060 + L / 42 = 2409660 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree25, Bool.true_and]
  rfl

private def spineTree23 : CertTree :=
  .node [2, 4, 8, 9, 72] (.cons 72 spineTree24 .nil)

private theorem check_spineTree23 :
    checkTree [40, 24, 180, 18, 15, 20, 6, 1] [8, 9, 10, 5, 4, 3, 2] 2346960 spineTree23 = true := by
  have hv : isValidRep [40, 24, 180, 18, 15, 20, 6, 1] [2, 4, 8, 9, 72] = true := by decide
  have hf : ([2, 4, 8, 9, 72]).filter (fun d => !([8, 9, 10, 5, 4, 3, 2]).contains d && decide (2346960 + L / d < limit)) = [72] := by decide
  rw [spineTree23, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2346960 + L / 72 = 2370060 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree24, Bool.true_and]
  rfl

private def spineTree22 : CertTree :=
  .node [2, 4, 8, 10, 40] (.cons 40 spineTree23 .nil)

private theorem check_spineTree22 :
    checkTree [24, 180, 18, 15, 20, 6, 1] [8, 9, 10, 5, 4, 3, 2] 2305380 spineTree22 = true := by
  have hv : isValidRep [24, 180, 18, 15, 20, 6, 1] [2, 4, 8, 10, 40] = true := by decide
  have hf : ([2, 4, 8, 10, 40]).filter (fun d => !([8, 9, 10, 5, 4, 3, 2]).contains d && decide (2305380 + L / d < limit)) = [40] := by decide
  rw [spineTree22, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2305380 + L / 40 = 2346960 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree23, Bool.true_and]
  rfl

private def spineTree20 : CertTree :=
  .node [2, 3, 8, 24] (.cons 8 spineTree21 (.cons 24 spineTree22 .nil))

private theorem check_spineTree20 :
    checkTree [180, 18, 15, 20, 6, 1] [9, 10, 5, 4, 3, 2] 2236080 spineTree20 = true := by
  have hv : isValidRep [180, 18, 15, 20, 6, 1] [2, 3, 8, 24] = true := by decide
  have hf : ([2, 3, 8, 24]).filter (fun d => !([9, 10, 5, 4, 3, 2]).contains d && decide (2236080 + L / d < limit)) = [8, 24] := by decide
  rw [spineTree20, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2236080 + L / 8 = 2443980 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree21, Bool.true_and]
  have hs1 : 2236080 + L / 24 = 2305380 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree22, Bool.true_and]
  rfl

private def spineTree19 : CertTree :=
  .node [3, 4, 5, 9, 10, 180] (.cons 180 spineTree20 .nil)

private theorem check_spineTree19 :
    checkTree [18, 15, 20, 6, 1] [9, 10, 5, 4, 3, 2] 2226840 spineTree19 = true := by
  have hv : isValidRep [18, 15, 20, 6, 1] [3, 4, 5, 9, 10, 180] = true := by decide
  have hf : ([3, 4, 5, 9, 10, 180]).filter (fun d => !([9, 10, 5, 4, 3, 2]).contains d && decide (2226840 + L / d < limit)) = [180] := by decide
  rw [spineTree19, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2226840 + L / 180 = 2236080 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree20, Bool.true_and]
  rfl

private def spineTree13 : CertTree :=
  .node [2, 3, 9, 18] (.cons 9 spineTree14 (.cons 18 spineTree19 .nil))

private theorem check_spineTree13 :
    checkTree [15, 20, 6, 1] [10, 5, 4, 3, 2] 2134440 spineTree13 = true := by
  have hv : isValidRep [15, 20, 6, 1] [2, 3, 9, 18] = true := by decide
  have hf : ([2, 3, 9, 18]).filter (fun d => !([10, 5, 4, 3, 2]).contains d && decide (2134440 + L / d < limit)) = [9, 18] := by decide
  rw [spineTree13, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2134440 + L / 9 = 2319240 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree14, Bool.true_and]
  have hs1 : 2134440 + L / 18 = 2226840 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree19, Bool.true_and]
  rfl

private def spineTree2 : CertTree :=
  .node [2, 3, 10, 15] (.cons 10 spineTree3 (.cons 15 spineTree13 .nil))

private theorem check_spineTree2 :
    checkTree [20, 6, 1] [5, 4, 3, 2] 2023560 spineTree2 = true := by
  have hv : isValidRep [20, 6, 1] [2, 3, 10, 15] = true := by decide
  have hf : ([2, 3, 10, 15]).filter (fun d => !([5, 4, 3, 2]).contains d && decide (2023560 + L / d < limit)) = [10, 15] := by decide
  rw [spineTree2, checkTree, hv, Bool.true_and, hf]
  have hs0 : 2023560 + L / 10 = 2189880 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree3, Bool.true_and]
  have hs1 : 2023560 + L / 15 = 2134440 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_spineTree13, Bool.true_and]
  rfl

private def spineTree1 : CertTree :=
  .node [2, 4, 5, 20] (.cons 4 subTree2 (.cons 5 subTree3 (.cons 20 spineTree2 .nil)))

private theorem check_spineTree1 :
    checkTree [6, 1] [3, 2] 1940400 spineTree1 = true := by
  have hv : isValidRep [6, 1] [2, 4, 5, 20] = true := by decide
  have hf : ([2, 4, 5, 20]).filter (fun d => !([3, 2]).contains d && decide (1940400 + L / d < limit)) = [4, 5, 20] := by decide
  rw [spineTree1, checkTree, hv, Bool.true_and, hf]
  have hs0 : 1940400 + L / 4 = 2356200 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree2, Bool.true_and]
  have hs1 : 1940400 + L / 5 = 2273040 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree3, Bool.true_and]
  have hs2 : 1940400 + L / 20 = 2023560 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs2, check_spineTree2, Bool.true_and]
  rfl

private def spineTree0 : CertTree :=
  .node [2, 3, 6] (.cons 2 subTree0 (.cons 3 subTree1 (.cons 6 spineTree1 .nil)))

private theorem check_spineTree0 :
    checkTree [1] [] 1663200 spineTree0 = true := by
  have hv : isValidRep [1] [2, 3, 6] = true := by decide
  have hf : ([2, 3, 6]).filter (fun d => !([]).contains d && decide (1663200 + L / d < limit)) = [2, 3, 6] := by decide
  rw [spineTree0, checkTree, hv, Bool.true_and, hf]
  have hs0 : 1663200 + L / 2 = 2494800 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_subTree0, Bool.true_and]
  have hs1 : 1663200 + L / 3 = 2217600 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs1, check_subTree1, Bool.true_and]
  have hs2 : 1663200 + L / 6 = 1940400 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs2, check_spineTree1, Bool.true_and]
  rfl

private def certRoot : CertTree :=
  .node [1] (.cons 1 spineTree0 .nil)

private theorem certRoot_valid :
    checkTree [] [] 0 certRoot = true := by
  have hv : isValidRep [] [1] = true := by decide
  have hf : ([1]).filter (fun d => !([]).contains d && decide (0 + L / d < limit)) = [1] := by decide
  rw [certRoot, checkTree, hv, Bool.true_and, hf]
  have hs0 : 0 + L / 1 = 1663200 := by decide
  rw [checkChildren, beq_self_eq_true, Bool.true_and, hs0, check_spineTree0, Bool.true_and]
  rfl

/-! ### Main exported theorem -/

/-- Any subset `D ⊆ {1, …, 420}` with `∑_{d ∈ D} 1/d < 7/4` misses at least one
unit-fraction representation of `1` inside `{1, …, 420}`. -/
public theorem exists_unit_rep_avoiding (D : Finset ℕ)
    (hD_bound : ∑ d ∈ D, (1 : ℚ) / (d : ℚ) < (7 : ℚ) / 4) :
    ∃ R ⊆ Finset.Icc 1 420, Disjoint R D ∧ ∑ d ∈ R, (1 : ℚ) / (d : ℚ) = 1 :=
  checkTree_sound D hD_bound [] [] 0 certRoot certRoot_valid
    List.nodup_nil (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) rfl

/-- Regime I downward-closure step: if `A ⊆ {1, …, N}` (`N ≥ 420`) represents `k + 1`
with `harmonic N - (k + 1) < 7/4`, then removing a unit-fraction representation of `1`
inside `A ∩ {1, …, 420}` produces a representation of `k` inside `{1, …, N}`. -/
public theorem regimeI_downward_step (N k : ℕ) (hN : 420 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hsum : ∑ n ∈ A, (1 : ℚ) / n = ((k + 1 : ℕ) : ℚ))
    (hgap : (harmonic N : ℚ) - ((k + 1 : ℕ) : ℚ) < (7 : ℚ) / 4) :
    ∃ B ⊆ Finset.Icc 1 N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  let D : Finset ℕ := Finset.Icc 1 420 \ A
  have hD_sub : D ⊆ Finset.Icc 1 N \ A := by
    intro d hd
    rw [Finset.mem_sdiff] at hd ⊢
    exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd.1).1, le_trans (Finset.mem_Icc.mp hd.1).2 hN⟩,
      hd.2⟩
  have hH : ∑ n ∈ Finset.Icc 1 N, (1 : ℚ) / n = (harmonic N : ℚ) := by
    rw [harmonic_eq_sum_Icc]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div]
  have hD_le : ∑ d ∈ D, (1 : ℚ) / d ≤ ∑ d ∈ Finset.Icc 1 N \ A, (1 : ℚ) / d := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hD_sub ?_
    intro x _ _
    positivity
  have hdiff : ∑ d ∈ Finset.Icc 1 N \ A, (1 : ℚ) / d = (harmonic N : ℚ) - ((k + 1 : ℕ) : ℚ) := by
    rw [Finset.sum_sdiff_eq_sub hA, hH, hsum]
  have hD_bound : ∑ d ∈ D, (1 : ℚ) / d < (7 : ℚ) / 4 :=
    lt_of_le_of_lt (hD_le.trans_eq hdiff) hgap
  rcases exists_unit_rep_avoiding D hD_bound with ⟨R, hR_sub, hR_disj, hR_sum⟩
  have hR_A : R ⊆ A := by
    intro r hr
    by_contra hrA
    have hrD : r ∈ D := Finset.mem_sdiff.mpr ⟨hR_sub hr, hrA⟩
    exact Finset.disjoint_left.mp hR_disj hr hrD
  refine ⟨A \ R, Finset.sdiff_subset.trans hA, ?_⟩
  rw [Finset.sum_sdiff_eq_sub hR_A, hsum, hR_sum]
  push_cast
  ring

end Erdos308Ws53RegimeI
