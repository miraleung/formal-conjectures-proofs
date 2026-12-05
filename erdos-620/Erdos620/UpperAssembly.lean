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

public import Erdos620.Defs
public import Erdos620.GraphConst
public import Erdos620.ProbBase
public import Erdos620.IndSetCalc
public import Erdos620.Section5Base
public import Erdos620.Section5Sparse

/-!
# Final Upper-Bound Assembly for Erdős Problem 620

Assembles the Morris–Sahasrabudhe–Verstraëte [MSV26] $s = 3$ upper bound for Erdős Problem 620:
1. Swap symmetry of `msvGraph` (`msvGraph_swap`).
2. Exact pushforward from `matWeight` to `boolMatWeight` (`sum_matWeight_comp_toBool`).
3. Deterministic random-subsampling Lemma 3.5 (`card_closedOffDiag_pullback_le_of_uniform_bound`).
4. Abstract finite-$n$ existence theorem (`exists_msvGraph_small_triFree`).
5. Asymptotic parameter instantiation proving `erdos_620_upper`.
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### Part 1: Swap Symmetry of `msvGraph` -/

private lemma colorAt_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x : Fin n) :
    colorAt φB φA cB cA α x = colorAt φA φB cA cB α.swap x := by
  cases α <;> rfl

private lemma vset_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) :
    vset φB φA cB cA α = vset φA φB cA cB α.swap := by
  ext x
  simp only [vset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [colorAt_swap]

private lemma jAdj_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x y : Fin n) :
    jAdj φB φA cB cA α x y ↔ jAdj φA φB cA cB α.swap x y := by
  unfold jAdj
  rw [colorAt_swap φA φB cA cB α x, colorAt_swap φA φB cA cB α y]

private lemma Gstar_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gstar φB φA cB cA = Gstar φA φB cA cB := by
  ext x y
  simp only [Gstar_adj]
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α x y).mp h⟩
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α.swap x y).mpr (by simpa [Sum.swap_swap] using h)⟩

private lemma inD1_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    inD1 φB φA cB cA x y ↔ inD1 φA φB cA cB x y := by
  unfold inD1
  constructor
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    rw [vset_swap φA φB cA cB α] at h1 h2
    rw [vset_swap φA φB cA cB β] at h3 h4
    exact ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h),
      h1, h2, h3, h4⟩
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    refine ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h), ?_⟩
    rw [vset_swap φA φB cA cB α.swap, vset_swap φA φB cA cB β.swap,
      Sum.swap_swap, Sum.swap_swap]
    exact ⟨h1, h2, h3, h4⟩

private lemma Gprime_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gprime φB φA cB cA = Gprime φA φB cA cB := by
  ext x y
  simp [Gprime_adj, Gstar_swap, inD1_swap]

private lemma BadTri_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) :
    BadTri φB φA cB cA T ↔ BadTri φA φB cA cB T := by
  unfold BadTri
  rw [Gprime_swap]
  constructor
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap, Sum.swap_swap]
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap] at hsub

private lemma isAEdge_swap_iff_isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    isAEdge φB φA cB cA x y ↔ isBEdge φA φB cA cB x y := by
  unfold isAEdge isBEdge
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl] at hx hy
    exact ⟨j, hx, hy⟩
  · rintro ⟨j, hx, hy⟩
    refine ⟨j, ?_, ?_⟩ <;> rwa [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl]

private lemma chosenEdge_swap_of_BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)}
    (hBad : BadTri φA φB cA cB T) :
    chosenEdge φB φA cB cA T = chosenEdge φA φB cA cB T := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hBad.1.2
  have hac : a < c := lt_trans hab hbc
  have hadj_ab : (Gprime φA φB cA cB).Adj a b :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hab)
  have hadj_ac : (Gprime φA φB cA cB).Adj a c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hac)
  have hadj_bc : (Gprime φA φB cA cB).Adj b c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hbc)
  have h1 : isAEdge φB φA cB cA a b ↔ ¬ isAEdge φA φB cA cB a b :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a b).trans (isBEdge_iff_not_isAEdge hadj_ab)
  have h2 : isAEdge φB φA cB cA a c ↔ ¬ isAEdge φA φB cA cB a c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a c).trans (isBEdge_iff_not_isAEdge hadj_ac)
  have h3 : isAEdge φB φA cB cA b c ↔ ¬ isAEdge φA φB cA cB b c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB b c).trans (isBEdge_iff_not_isAEdge hadj_bc)
  have hnot_beq : ∀ x y : Bool, ((!x) == (!y)) = (x == y) := by
    intro x y; cases x <;> cases y <;> rfl
  unfold chosenEdge
  rw [hsort]
  dsimp only
  have hb1 : decide (isAEdge φB φA cB cA a b) = !decide (isAEdge φA φB cA cB a b) := by
    by_cases h : isAEdge φA φB cA cB a b <;> simp [h1, h]
  have hb2 : decide (isAEdge φB φA cB cA a c) = !decide (isAEdge φA φB cA cB a c) := by
    by_cases h : isAEdge φA φB cA cB a c <;> simp [h2, h]
  have hb3 : decide (isAEdge φB φA cB cA b c) = !decide (isAEdge φA φB cA cB b c) := by
    by_cases h : isAEdge φA φB cA cB b c <;> simp [h3, h]
  rw [hb1, hb2, hb3, hnot_beq, hnot_beq]

/-- Swapping the two families `(φA, cA)` and `(φB, cB)` leaves `msvGraph` unchanged. -/
theorem msvGraph_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    msvGraph φB φA cB cA = msvGraph φA φB cA cB := by
  ext x y
  simp only [msvGraph_adj, Gprime_swap]
  refine and_congr_right fun _ => not_congr ?_
  unfold inD2
  constructor
  · rintro ⟨T, hBad, hch⟩
    have hBad' : BadTri φA φB cA cB T := (BadTri_swap φA φB cA cB T).mp hBad
    rw [chosenEdge_swap_of_BadTri φA φB cA cB hBad'] at hch
    exact ⟨T, hBad', hch⟩
  · rintro ⟨T, hBad, hch⟩
    refine ⟨T, (BadTri_swap φA φB cA cB T).mpr hBad, ?_⟩
    rwa [chosenEdge_swap_of_BadTri φA φB cA cB hBad]

/-! ### Part 2: Exact Pushforward from `matWeight` to `boolMatWeight` -/

/-- Support indicator matrix of an `Option (Fin 3)` coloring matrix. -/
def toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : Fin m → Fin N → Bool :=
  fun i u => (c i u).isSome

/-- `activeSets c` coincides with `boolSets (toBool c)`. -/
theorem activeSets_eq_boolSets_toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) :
    activeSets c = boolSets (toBool c) := by
  funext i
  ext u
  rw [activeSets, boolSets, Finset.mem_filter, Finset.mem_filter]
  simp [toBool]

private lemma sum_optWeight_fiber (p : ℝ) (b : Bool) :
    ∑ o : Option (Fin 3), (if o.isSome = b then optWeight p o else 0) = if b then p else 1 - p := by
  cases b
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp [optWeight]
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, optWeight]
    ring

private lemma sum_rowWeight_fiber {N : ℕ} (p : ℝ) (row : Fin N → Bool) :
    ∑ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
    ∏ u : Fin N, if row u then p else 1 - p := by
  have hfactor : ∀ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
      ∏ u : Fin N, (if (r u).isSome = row u then optWeight p (r u) else 0) := by
    intro r
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      have hu : (r u).isSome = row u := congrFun h u
      simp [hu]
    · have hex : ∃ u : Fin N, (r u).isSome ≠ row u := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨u, hu⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [hu]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun u o => if o.isSome = row u then optWeight p o else 0)]
  refine Finset.prod_congr rfl fun u _ => sum_optWeight_fiber p (row u)

private lemma sum_matWeight_fiber {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) = boolMatWeight p M := by
  have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) =
      ∏ i : Fin m, (if (fun u => (c i u).isSome) = M i then rowWeight p (c i) else 0) := by
    intro c
    split_ifs with h
    · unfold matWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (fun u => (c i u).isSome) = M i := congrFun h i
      simp [hi]
    · have hex : ∃ i : Fin m, (fun u => (c i u).isSome) ≠ M i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i r => if (fun u => (r u).isSome) = M i then rowWeight p r else 0)]
  unfold boolMatWeight
  refine Finset.prod_congr rfl fun i _ => sum_rowWeight_fiber p (M i)

/-- Exact pushforward identity from `matWeight p` to `boolMatWeight p` along `toBool`. -/
theorem sum_matWeight_comp_toBool {m N : ℕ} (p : ℝ) (f : (Fin m → Fin N → Bool) → ℝ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), f (toBool c) * matWeight p c =
    ∑ M : Fin m → Fin N → Bool, f M * boolMatWeight p M := by
  have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
      f (toBool c) * matWeight p c =
      ∑ M : Fin m → Fin N → Bool, if toBool c = M then f M * matWeight p c else 0 := by
    intro c
    symm
    rw [Finset.sum_eq_single (toBool c)]
    · simp
    · intro M _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hmul : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then f M * matWeight p c else 0) =
      f M * (if toBool c = M then matWeight p c else 0) := by
    intro c; split_ifs <;> ring
  simp_rw [hmul, ← Finset.mul_sum, sum_matWeight_fiber]

/-- Indicator pushforward from `matWeight p` to `boolMatWeight p` along `toBool`. -/
theorem sum_matWeight_ite_toBool {m N : ℕ} (p : ℝ)
    (P : (Fin m → Fin N → Bool) → Prop) [DecidablePred P] :
    ∑ c : Fin m → Fin N → Option (Fin 3), (if P (toBool c) then matWeight p c else 0) =
    ∑ M : Fin m → Fin N → Bool, (if P M then boolMatWeight p M else 0) := by
  have h := sum_matWeight_comp_toBool (m := m) (N := N) p (fun M => if P M then (1 : ℝ) else 0)
  simpa using h

/-! ### Part 3: Deterministic Lemma 3.5 (Zero-Chernoff Random Subsampling) -/

/-- Deterministic Lemma 3.5: if `closedOffDiag sets T` is bounded by `c5 * |T|²` for all
`T ⊆ Fin N` with `tmin ≤ |T| ≤ tmax`, and every fiber of `φ` has size at most `6 * r`,
then for any `I₀ ⊆ Fin n` of size `k`, the pulled-back closed pairs in `I₀` satisfy
`|closedOffDiag (pullSets φ sets) I₀| ≤ 6 r k + c5 k² + (c5 + 10) (6 r k)`. -/
theorem card_closedOffDiag_pullback_le_of_uniform_bound
    {n N m r k tmin tmax : ℕ} {c5 : ℝ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hc5 : 0 ≤ c5)
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N))
    (hfib : ∀ u : Fin N, (Finset.univ.filter (fun x => φ x = u)).card ≤ 6 * r)
    (hgood : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
      ((closedOffDiag sets T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2)
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k) :
    ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      (6 * (r : ℝ)) * (k : ℝ) +
      c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
  classical
  let f : Fin N → ℕ := fun u => (I₀.filter (fun x => φ x = u)).card
  have hf_le : ∀ u : Fin N, f u ≤ 6 * r := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I₀))) (hfib u)
  have hf_sum : ∑ u : Fin N, f u = k := by
    rw [← hI₀, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset (Fin N)))
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_eq_sum_ones]
  have hrpos : (0 : ℝ) < 6 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  let q : Fin N → ℝ := fun u => (f u : ℝ) / (6 * (r : ℝ))
  have hq : ∀ u : Fin N, 0 ≤ q u ∧ q u ≤ 1 := by
    intro u
    refine ⟨div_nonneg (Nat.cast_nonneg _) hrpos.le, ?_⟩
    rw [div_le_one hrpos]
    have hle : ((f u : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) := Nat.cast_le.mpr (hf_le u)
    push_cast at hle
    exact hle
  set μ : ℝ := ∑ u : Fin N, q u
  have hμ_eq : μ = (k : ℝ) / (6 * (r : ℝ)) := by
    dsimp only [μ, q]
    rw [← Finset.sum_div]
    have hcast : (∑ u : Fin N, (f u : ℝ)) = (k : ℝ) := by exact_mod_cast hf_sum
    rw [hcast]
  have hμ_nonneg : 0 ≤ μ := by
    rw [hμ_eq]
    exact div_nonneg (Nat.cast_nonneg _) hrpos.le
  -- Bound the collision (same-fiber) term
  have hterm1 :
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (6 * (r : ℝ)) * (k : ℝ) := by
    have hnat : ∑ u : Fin N, f u * (f u - 1) ≤ (6 * r) * k := by
      calc
        ∑ u : Fin N, f u * (f u - 1)
          ≤ ∑ u : Fin N, f u * (6 * r) :=
            Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (hf_le u))
        _ = (∑ u : Fin N, f u) * (6 * r) := (Finset.sum_mul _ _ _).symm
        _ = (6 * r) * k := by rw [hf_sum, mul_comm]
    have hr' : ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (((6 * r) * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hr'
  -- Express the cross-fiber term as (6 r)^2 times the bernWeight q expectation of |closedOffDiag sets T|
  have hcross_eq :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
      (6 * (r : ℝ)) ^ 2 *
        ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) := by
    have h1 : ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
        (6 * (r : ℝ)) ^ 2 * ∑ p ∈ closedOffDiag sets Finset.univ, q p.1 * q p.2 := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [q]
      field_simp [hrpos.ne']
    rw [h1]
    congr 1
    have hpair : ∀ p ∈ closedOffDiag sets Finset.univ,
        q p.1 * q p.2 = ∑ T : Finset (Fin N), (if p.1 ∈ T ∧ p.2 ∈ T then bernWeight q T else 0) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (mem_closedOffDiag.mp hp).2.2.1
      exact (sum_bernWeight_mem_pair q p.1 p.2 hne).symm
    rw [Finset.sum_congr rfl hpair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hfilt : (closedOffDiag sets Finset.univ).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
        closedOffDiag sets T := by
      ext p
      simp only [Finset.mem_filter, mem_closedOffDiag, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Pointwise bound on |closedOffDiag sets T| for every T : Finset (Fin N)
  have hpt : ∀ T : Finset (Fin N),
      ((closedOffDiag sets T).card : ℝ) ≤
        c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2 := by
    intro T
    by_cases hmid : tmin ≤ T.card ∧ T.card ≤ tmax
    · have h1 := hgood T hmid.1 hmid.2
      have h2 : 0 ≤ 10 * ((T.card : ℝ) - μ) ^ 2 := by positivity
      linarith
    · have hdev : μ ^ 2 ≤ 4 * ((T.card : ℝ) - μ) ^ 2 := by
        rw [not_and_or, not_le, not_le] at hmid
        rcases hmid with hlt | hgt
        · have hle : (T.card : ℝ) ≤ (tmin : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hlt)
          have hgap : μ / 2 ≤ μ - (T.card : ℝ) := by linarith [htmin, hμ_eq]
          nlinarith
        · have hge : (tmax : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hgt)
          have hgap : μ / 2 ≤ (T.card : ℝ) - μ := by linarith [htmax, hμ_eq]
          nlinarith
      have hcard_le : ((closedOffDiag sets T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        have hsub : closedOffDiag sets T ⊆ T ×ˢ T := by
          intro p hp
          rw [mem_closedOffDiag] at hp
          exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
        have hnat : (closedOffDiag sets T).card ≤ T.card * T.card := by
          simpa [Finset.card_product] using Finset.card_le_card hsub
        have hr' : ((closedOffDiag sets T).card : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [sq] using hr'
      have hTsq : (T.card : ℝ) ^ 2 ≤ 2 * μ ^ 2 + 2 * ((T.card : ℝ) - μ) ^ 2 := by
        nlinarith [sq_nonneg ((T.card : ℝ) - 2 * μ)]
      have hc5_nn : 0 ≤ c5 * (T.card : ℝ) ^ 2 := by positivity
      linarith
  -- Expectation bounds under bernWeight q
  have hvar_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2 ≤ μ := by
    rw [sum_bernWeight_card_sub_sq q]
    refine Finset.sum_le_sum fun u _ => ?_
    have hqu := hq u
    nlinarith
  have hsq_le :
      ∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2 ≤ μ + μ ^ 2 := by
    have hid : ∀ T : Finset (Fin N),
        bernWeight q T * (T.card : ℝ) ^ 2 =
        bernWeight q T * ((T.card : ℝ) - μ) ^ 2 +
        2 * μ * (bernWeight q T * (T.card : ℝ)) -
        μ ^ 2 * bernWeight q T := fun T => by ring
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_bernWeight_card q, sum_bernWeight q]
    linarith
  have hexp_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) ≤
      c5 * μ ^ 2 + (c5 + 10) * μ := by
    calc
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ)
        ≤ ∑ T : Finset (Fin N),
            bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (bernWeight_nonneg hq T)
      _ = c5 * (∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2) +
          10 * (∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := by
          have hrew : ∀ T : Finset (Fin N),
              bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) =
              c5 * (bernWeight q T * (T.card : ℝ) ^ 2) +
              10 * (bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := fun T => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ c5 * (μ + μ ^ 2) + 10 * μ := by nlinarith
      _ = c5 * μ ^ 2 + (c5 + 10) * μ := by ring
  have hterm2 :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) ≤
      c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
    rw [hcross_eq]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (6 * (r : ℝ)))
    have hcalc : (6 * (r : ℝ)) ^ 2 * (c5 * μ ^ 2 + (c5 + 10) * μ) =
        c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
      rw [hμ_eq]
      field_simp [hrpos.ne']
    linarith
  have hpull : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) +
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) := by
    have hnat := card_closedOffDiag_pullback_le φ sets I₀
    have hr' : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
        (((∑ u : Fin N, f u * (f u - 1)) +
          ∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_add] using hr'
  have _ := hk
  linarith

/-! ### Part 4: Abstract Finite-$n$ Main Existence Theorem -/

/-- Bundled Section 5 pseudorandomness event on a Boolean incidence matrix `M`. -/
def GoodSec5 {m N : ℕ} (tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ)
    (δ K1 : ℝ) (M : Fin m → Fin N → Bool) : Prop :=
  (∀ i : Fin m, (boolSets M i).card ≤ Mmax) ∧
  (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
  (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
    (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
  (∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
      (boolSets M i ∩ T).card ≤ C_big * T.card) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
    Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))

/-- Upper bound on the failure probability `P(¬ GoodSec5)` under `boolMatWeight p`. -/
theorem prob_not_GoodSec5_le
    {m N tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (htmin1 : 1 ≤ tmin) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let E0 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
  let E1 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
  let E2 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Hset : Finset (Fin m), Hset.card ≤ Ymax ∧
      Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
  let E3 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ t ∈ Finset.Icc tmin tmax,
      ∃ T : Finset (Fin N), T.card = t ∧
        C_big * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C_big ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card
  let E4 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
      δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
  let E5 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
      (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
      Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Msum ∧
      C_asym * Z.card < bipEdges M Y Z
  have hcov : ∀ M : Fin m → Fin N → Bool,
      ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M →
      E0 M ∨ E1 M ∨ E2 M ∨ E3 M ∨ E4 M ∨ E5 M := by
    intro M hnot
    by_cases h0 : E0 M
    · exact Or.inl h0
    by_cases h1 : E1 M
    · exact Or.inr (Or.inl h1)
    by_cases h2 : E2 M
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : E3 M
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax := by
      intro i
      by_contra hgt
      exact h0 ⟨i, by unfold boolSets at hgt; omega⟩
    have hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0 := by
      intro u
      by_contra hgt
      exact h1 ⟨u, by unfold degIn at hgt; omega⟩
    have hP2 : ∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
        (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card := by
      intro Hset hH
      by_contra hgt
      exact h2 ⟨Hset, hH, by omega⟩
    have hP3 : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
          (boolSets M i ∩ T).card ≤ C_big * T.card := by
      intro T hlo hhi
      by_contra hgt
      have hfilt_eq : ∀ i : Fin m, boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
        intro i; ext u; simp [boolSets, and_comm]
      simp_rw [hfilt_eq] at hgt
      exact h3 ⟨T.card, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, T, rfl, by omega⟩
    by_cases h4 : E4 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    have hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) := by
      intro Y Z hdisj hsum
      by_contra hgt
      exact h4 ⟨hP1, Y, Z, hdisj, hsum, lt_of_not_ge hgt⟩
    by_cases h5 : E5 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    have hP5 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
        Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ) := by
      intro Y Z hdisj hy1 hyM hZmin hZmax
      by_contra hgt
      have hlt_nat : C_asym * Z.card < bipEdges M Y Z := by
        have hlt_r : ((C_asym * Z.card : ℕ) : ℝ) < (bipEdges M Y Z : ℝ) := by
          push_cast; exact lt_of_not_ge hgt
        exact_mod_cast hlt_r
      exact h5 ⟨hP1, hP2, Y, Z, hdisj, hy1, hyM, hZmin, hZmax, hlt_nat⟩
    exact False.elim (hnot ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩)
  have hsplit :
      ∑ M : Fin m → Fin N → Bool,
        (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
          then boolMatWeight p M else 0) ≤
      (∑ M, if E0 M then boolMatWeight p M else 0) +
      (∑ M, if E1 M then boolMatWeight p M else 0) +
      (∑ M, if E2 M then boolMatWeight p M else 0) +
      (∑ M, if E3 M then boolMatWeight p M else 0) +
      (∑ M, if E4 M then boolMatWeight p M else 0) +
      (∑ M, if E5 M then boolMatWeight p M else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    have hw : 0 ≤ boolMatWeight p M := boolMatWeight_nonneg hp0 hp1 M
    have h0 : 0 ≤ (if E0 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h1 : 0 ≤ (if E1 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if E2 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if E3 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if E4 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h5 : 0 ≤ (if E5 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    by_cases hbad : ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
    · rw [ite_eq_left hbad]
      rcases hcov M hbad with h | h | h | h | h | h
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
    · rw [ite_eq_right hbad]
      linarith
  have hB0 := prob_max_set_size_bad_le (m := m) (N := N) hp0 hp1 Mmax
  have hB1 := prob_max_deg_bad_le (m := m) (N := N) hp0 hp1 Δ0
  have hB2 := prob_few_high_deg_bad_le (m := m) (N := N) hp0 hp1 Ymax
  have hB3 :
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0) ≤
      ∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
    calc
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0)
        ≤ ∑ t ∈ Finset.Icc tmin tmax,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ T : Finset (Fin N), T.card = t ∧
                  C_big * t <
                    ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
                      C_big ≤ (T.filter (fun u => M i u = true)).card),
                      (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc tmin tmax) E3 _ (fun _ h => h)
      _ ≤ ∑ t ∈ Finset.Icc tmin tmax,
            (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
              (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
                (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := le_trans htmin1 (Finset.mem_Icc.mp ht).1
          exact prob_few_big_intersections_bad_le (m := m) (N := N) hp0 hp1 hCbig ht1
  have hB4 := prob_sparse_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Msum := Msum) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hδ hK1 hη0 hη1 hK1_ge hS_c1a hS_c1b hS_base hS_c2 hgeom hgeom2
  have hB5 := prob_asym_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Ymax := Ymax)
    (Zmin_mult := Zmin_mult) (Zmax := Msum) (C_asym := C_asym) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hη0 hη1 hZmin1 hZmin2 hCasym hA_c1a hA_c1b hA_base hA_c2a hA_c2b
    hgeom hgeom2
  linarith

private lemma exists_injOn_subset_of_le_card_image {n N k : ℕ}
    (φ : Fin n → Fin N) {S : Finset (Fin n)} (himg : k ≤ (S.image φ).card) :
    ∃ I₀ : Finset (Fin n), I₀ ⊆ S ∧ I₀.card = k ∧ Set.InjOn φ (I₀ : Set (Fin n)) := by
  classical
  rcases Finset.exists_subset_card_eq himg with ⟨U, hUsub, hUcard⟩
  let g : {u : Fin N // u ∈ U} → Fin n := fun u =>
    Classical.choose (Finset.mem_image.mp (hUsub u.2))
  have hg_mem : ∀ u : {u : Fin N // u ∈ U}, g u ∈ S := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).1
  have hg_eq : ∀ u : {u : Fin N // u ∈ U}, φ (g u) = u.1 := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).2
  have hg_inj : Function.Injective g := by
    intro u1 u2 hEq
    exact Subtype.ext ((hg_eq u1).symm.trans ((congrArg φ hEq).trans (hg_eq u2)))
  refine ⟨U.attach.image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hg_mem u
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hUcard]
  · intro x hx y hy hφ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u2, _, rfl⟩
    have hu : u1 = u2 := Subtype.ext ((hg_eq u1).symm.trans (hφ.trans (hg_eq u2)))
    rw [hu]

/-- Abstract finite-$n$ existence theorem: under the good-maps hypotheses, Section 5
pseudorandomness hypotheses, Lemma 3.5 bounds, and triangle-free union bound, there exists
a $K_4$-free graph `G` on `Fin n` with no induced triangle-free subgraph of size `≥ 4 * k`. -/
theorem exists_msvGraph_small_triFree
    {n N m r k tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N) (hm12 : 12 ≤ m)
    (htmin1 : 1 ≤ tmin) (hMmax : 1 ≤ Mmax) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hYmax : 1 ≤ Ymax) (hKint : 1 ≤ Kint)
    {p q β c5 δ K1 η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) (hc5 : 0 ≤ c5) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    -- Good-maps hypotheses
    (hn_map : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2)
    -- Lemma 3.5 & Lemma 5.1 hypotheses
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (hMsum_ge : 2 * Δ0 * tmax ≤ Msum)
    (hL51_le : ∀ t : ℕ, tmin ≤ t → t ≤ tmax →
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) ≤ c5 * (t : ℝ) ^ 2)
    (hL35_le : 2 * ((6 * (r : ℝ)) * (k : ℝ) + c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ)) ≤ β * (k : ℝ) ^ 2)
    -- Section 5 probabilistic hypotheses
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2)
    -- Section 5 total probability < 1/4
    (hSec5_lt :
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 < 1 / 4)
    -- IndSetCalc hypotheses
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2))
    (hInd_lt :
      2 * (n.choose k : ℝ) *
        (Real.exp (-(m : ℝ)) +
          12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) < 1 / 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k := by
  classical
  -- Step 1: Pick deterministic good maps φA, φB
  obtain ⟨φA, φB, hfibA, hfibB, hprojAB⟩ :=
    exists_good_maps hr hN hkN hn_map hbucket hproj
  let CMat := Fin m → Fin N → Option (Fin 3)
  let Ω := CMat × CMat
  let w : Ω → ℝ := fun ω => matWeight p ω.1 * matWeight p ω.2
  have hsumC : ∑ c : CMat, matWeight p c = 1 := sum_matWeight p m N
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (matWeight_nonneg hp0 hp1 ω.1) (matWeight_nonneg hp0 hp1 ω.2)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [w]
    simp_rw [← Finset.mul_sum, hsumC, mul_one]
    exact hsumC
  let GS := GoodSec5 (m := m) (N := N) tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1
  -- Step 2: Deterministic deduction: GS (toBool c) implies the uniform closedOffDiag bound
  have hGS_unif : ∀ c : CMat, GS (toBool c) →
      ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ((closedOffDiag (activeSets c) T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2 := by
    intro c hG T hlo hhi
    rw [activeSets_eq_boolSets_toBool]
    have hMsum_T : 2 * Δ0 * T.card ≤ Msum :=
      le_trans (Nat.mul_le_mul_left (2 * Δ0) hhi) hMsum_ge
    have h51 := card_closedOffDiag_le_of_good hMmax hCbig hYmax hδ.le hK1
      (toBool c) T hG.1 hG.2.1 (hG.2.2.2.1 T hlo hhi) hG.2.2.2.2.1 hG.2.2.2.2.2 hMsum_T
    exact h51.trans (hL51_le T.card hlo hhi)
  -- Step 3: If both cA and cB satisfy GS, then any k-set I₀ has ≤ β k² total closed pairs
  have hGS_closed : ∀ (cA cB : CMat), GS (toBool cA) → GS (toBool cB) →
      ∀ I₀ : Finset (Fin n), I₀.card = k →
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro cA cB hGA hGB I₀ hI₀
    have hk1 : 1 ≤ k := by omega
    have hA := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φA (activeSets cA) hfibA (hGS_unif cA hGA) I₀ hI₀
    have hB := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φB (activeSets cB) hfibB (hGS_unif cB hGB) I₀ hI₀
    have hun : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
        closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀).card : ℝ) +
        ((closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) := by
      have hnat := card_closedOffDiag_union_le
        (pullSets φA (activeSets cA)) (pullSets φB (activeSets cB)) I₀
      exact_mod_cast hnat
    linarith
  -- Step 4: Define the target good property and bad sub-events on Ω
  let P : Ω → Prop := fun ω =>
    ∀ S : Finset (Fin n), (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k
  let BadA (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets ω.1)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets ω.2)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let BadB (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φB φA ω.2 ω.1).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φB (activeSets ω.2)) I₀ ∪
      closedOffDiag (pullSets φA (activeSets ω.1)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let IA : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φA (I₀ : Set (Fin n)))
  let IB : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φB (I₀ : Set (Fin n)))
  have hcov : ∀ ω : Ω, ¬ P ω →
      ¬ GS (toBool ω.1) ∨ ¬ GS (toBool ω.2) ∨
      (∃ I₀ ∈ IA, BadA I₀ ω) ∨ (∃ I₀ ∈ IB, BadB I₀ ω) := by
    intro ω hnot
    by_cases hGA : GS (toBool ω.1)
    · by_cases hGB : GS (toBool ω.2)
      · unfold P at hnot
        push Not at hnot
        rcases hnot with ⟨S, hScf, hScard⟩
        rcases hprojAB S hScard with himgA | himgB
        · rcases exists_injOn_subset_of_le_card_image φA himgA with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inl ⟨I₀, ?_, ?_, hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
        · rcases exists_injOn_subset_of_le_card_image φB himgB with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inr ⟨I₀, ?_, ?_, ?_⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · rw [msvGraph_swap]
            intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
          · rw [Finset.union_comm]
            exact hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c
      · exact Or.inr (Or.inl hGB)
    · exact Or.inl hGA
  -- Step 5: Bound each of the 4 bad event probabilities
  have hm1 : 1 ≤ m := by omega
  have hSec5_prob :
      ∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0) < 1 / 4 := by
    have hpush :
        (∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0)) =
        ∑ M : Fin m → Fin N → Bool, (if ¬ GS M then boolMatWeight p M else 0) :=
      sum_matWeight_ite_toBool p (fun M => ¬ GS M)
    rw [hpush]
    exact lt_of_le_of_lt
      (prob_not_GoodSec5_le hm1 hN htmin1 hΔ hCbig hKint hp0 hp1 hδ hK1 hη0 hη1
        hK1_ge hS_c1a hS_c1b hS_base hS_c2 hZmin1 hZmin2 hCasym
        hA_c1a hA_c1b hA_base hA_c2a hA_c2b hgeom hgeom2)
      hSec5_lt
  have hBadGS_A :
      ∑ ω : Ω, (if ¬ GS (toBool ω.1) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ cA : CMat,
        ∑ cB : CMat, (if ¬ GS (toBool cA) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cA) then matWeight p cA else 0) := by
      intro cA
      by_cases h : ¬ GS (toBool cA)
      · simp_rw [ite_eq_left h]
        rw [← Finset.mul_sum, hsumC, mul_one]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  have hBadGS_B :
      ∑ ω : Ω, (if ¬ GS (toBool ω.2) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ cB : CMat,
        ∑ cA : CMat, (if ¬ GS (toBool cB) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cB) then matWeight p cB else 0) := by
      intro cB
      by_cases h : ¬ GS (toBool cB)
      · simp_rw [ite_eq_left h]
        rw [← Finset.sum_mul, hsumC, one_mul]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  set B_ind : ℝ := Real.exp (-(m : ℝ)) +
    12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)
  have hB_ind_nn : 0 ≤ B_ind :=
    add_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num)
        (pow_nonneg
          (mul_nonneg
            (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) hβ))
          _))
  have hBadA_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IA, BadA I₀ ω
      · rw [ite_eq_left h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadA I₀ ω then w ω else 0) := (ite_eq_left hBad).symm
          _ ≤ ∑ J ∈ IA, (if BadA J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadA J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φA (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ cB : CMat, ∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cB : CMat, (∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA else 0)) *
              matWeight p cB := by
            refine Finset.sum_congr rfl fun cB _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun cA _ => by split_ifs <;> ring
        _ ≤ ∑ cB : CMat, B_ind * matWeight p cB := by
            refine Finset.sum_le_sum fun cB _ => mul_le_mul_of_nonneg_right ?_
              (matWeight_nonneg hp0 hp1 cB)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φA φB cB I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.mul_sum, hsumC, mul_one]
    have hcardIA : (IA.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IA.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IA, B_ind := Finset.sum_le_sum h2
      _ = (IA.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIA hB_ind_nn
  have hBadB_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IB, BadB I₀ ω
      · rw [ite_eq_left h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadB I₀ ω then w ω else 0) := (ite_eq_left hBad).symm
          _ ≤ ∑ J ∈ IB, (if BadB J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadB J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φB (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type]
      calc
        ∑ cA : CMat, ∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cA : CMat, matWeight p cA *
              (∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cB else 0)) := by
            refine Finset.sum_congr rfl fun cA _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cB _ => by split_ifs <;> ring
        _ ≤ ∑ cA : CMat, matWeight p cA * B_ind := by
            refine Finset.sum_le_sum fun cA _ => mul_le_mul_of_nonneg_left ?_
              (matWeight_nonneg hp0 hp1 cA)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φB φA cA I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.sum_mul, hsumC, one_mul]
    have hcardIB : (IB.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IB.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IB, B_ind := Finset.sum_le_sum h2
      _ = (IB.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIB hB_ind_nn
  -- Step 6: Combine union bound and extract a good (cA, cB)
  have hlt : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ P ω), w ω < 1 := by
    rw [Finset.sum_filter]
    have hpt :
        ∑ ω : Ω, (if ¬ P ω then w ω else 0) ≤
        (∑ ω : Ω, if ¬ GS (toBool ω.1) then w ω else 0) +
        (∑ ω : Ω, if ¬ GS (toBool ω.2) then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := hw_nn ω
      have h0 : 0 ≤ (if ¬ GS (toBool ω.1) then w ω else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if ¬ GS (toBool ω.2) then w ω else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by split_ifs <;> linarith
      by_cases hnot : ¬ P ω
      · rw [ite_eq_left hnot]
        rcases hcov ω hnot with h | h | h | h
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
      · rw [ite_eq_right hnot]
        linarith
    linarith
  obtain ⟨⟨cA, cB⟩, hGood⟩ := exists_of_weighted_prob_lt_one w hw_nn hw_sum P hlt
  exact ⟨msvGraph φA φB cA cB, msvGraph_cliqueFree_four φA φB cA cB, hGood⟩

/-! ### Part 5: Asymptotic Parameter Instantiation (`erdos_620_upper`) -/

private lemma ev_log_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ε := by
    have ho := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow0 : 0 ≤ x ^ ε := Real.rpow_nonneg (by linarith) ε
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hrpow0, one_mul] at hx
    exact hx
  exact tendsto_natCast_atTop_atTop.eventually h1

private lemma ev_const_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ ε :=
  tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop C)

private lemma ev_const_le_log (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.log (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop C)

private lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hle2

private lemma pow_half_le_inv_sq_of_four_log_le {x : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hk : 4 * Real.log x ≤ (k : ℝ)) :
    (1 / 2 : ℝ) ^ k ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  calc
    (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k :=
      pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half k
    _ = Real.exp (-(k : ℝ) / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log x * (2 : ℕ))) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = 1 / x ^ 2 := by
      rw [Real.exp_neg, Real.exp_mul, Real.exp_log hx0, Real.rpow_natCast, one_div]

private lemma choose_le_two_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have hnat : n.choose k ≤ 2 ^ n := by
    calc
      n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
        by_cases hkn : k ≤ n
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast hnat

private lemma choose_le_pow_nat_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h1
  exact_mod_cast hnat

private lemma rpow_le_of_le_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private noncomputable def CpV : ℝ := (2 : ℝ) ^ (-40 : ℤ)
private noncomputable def CkV : ℝ := (2 : ℝ) ^ (45 : ℕ)
private noncomputable def CmV : ℝ := (2 : ℝ) ^ (51 : ℕ)
private noncomputable def βV : ℝ := (2 : ℝ) ^ (-14 : ℤ)
private noncomputable def c5V : ℝ := βV / 4
private noncomputable def qV : ℝ := Real.exp (-2) / 4
private def CbigV : ℕ := 1024
private def KintV : ℕ := 128
private def CasymV : ℕ := 1 + 14 * KintV

private noncomputable def rV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 8))
private noncomputable def NV (n : ℕ) : ℕ := n / rV n
private noncomputable def kV (n : ℕ) : ℕ :=
  Nat.floor (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
private noncomputable def mV (n : ℕ) : ℕ :=
  Nat.floor (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2))
private noncomputable def pV (n : ℕ) : ℝ := CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
private noncomputable def tminV (n : ℕ) : ℕ := Nat.floor ((kV n : ℝ) / (12 * (rV n : ℝ)))
private noncomputable def tmaxV (n : ℕ) : ℕ := Nat.ceil ((kV n : ℝ) / (3 * (rV n : ℝ)))
private noncomputable def MmaxV (n : ℕ) : ℕ := Nat.ceil (6 * (NV n : ℝ) * pV n)
private noncomputable def Δ0V (n : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ))
private noncomputable def K1V (n : ℕ) : ℝ := (KintV : ℝ) * (Δ0V n : ℝ)
private noncomputable def δV (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 64)
private noncomputable def YmaxV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 64))
private noncomputable def ZminV (n : ℕ) : ℕ := Δ0V n * Δ0V n + 2 * KintV * Δ0V n
private noncomputable def MsumV (n : ℕ) : ℕ := 2 * Δ0V n * tmaxV n

private structure AsympBase (n : ℕ) : Prop where
  hn2 : (2 : ℝ) ≤ (n : ℝ)
  hlog_ge : (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ)
  hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)
  hC_le : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)

private structure CoreBounds1 (n : ℕ) : Prop where
  hx1 : (1 : ℝ) ≤ (n : ℝ)
  hxpos : (0 : ℝ) < (n : ℝ)
  hL1 : (1 : ℝ) ≤ Real.log (n : ℝ)
  hLpos : (0 : ℝ) < Real.log (n : ℝ)
  hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
    (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096)
  hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ)
  hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)
  hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ)
  hr1 : 1 ≤ rV n
  hrpos : (0 : ℝ) < (rV n : ℝ)
  hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ)
  hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ)
  hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8)
  hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)
  hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ)
  hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ)
  hN1 : 1 ≤ NV n
  hN_le_x : (NV n : ℝ) ≤ (n : ℝ)
  hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk2 : 2 ≤ kV n
  hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)
  hkN : kV n ≤ NV n
  hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)
  hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ)
  hm24 : 24 ≤ mV n
  hm12 : 12 ≤ mV n
  hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)
  hm_le_x : (mV n : ℝ) ≤ (n : ℝ)
  hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ)
  hp0 : 0 ≤ pV n
  hp1 : pV n ≤ 1
  hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)
  hpk_ge : 30 ≤ pV n * (kV n : ℝ)
  hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ)

private structure CoreBounds2 (n : ℕ) : Prop where
  hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n
  hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n
  hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ)
  hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n
  hMmax1 : 1 ≤ MmaxV n
  hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8)
  hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ)
  hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)
  hΔ0_1 : 1 ≤ Δ0V n
  hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hK1_nn : 0 ≤ K1V n
  hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048)
  hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64)
  hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ)
  hYmax1 : 1 ≤ YmaxV n
  hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048)
  htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ))
  htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ)
  htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ)
  htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ)
  htmin1 : 1 ≤ tminV n
  htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048)
  hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048)

private lemma msv_core_bounds_1 {n : ℕ} (hb : AsympBase n) : CoreBounds1 n := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [hb.hn2]
  have hxpos : (0 : ℝ) < (n : ℝ) := by linarith [hb.hn2]
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := le_trans (by norm_num) hb.hlog_ge
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hL1 (by norm_num)
  have hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096) := by
    calc
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
  have hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((3 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    rw [show -(1 : ℝ) / 2048 = -((1 : ℝ) / 2048) by ring, Real.rpow_neg hxpos.le]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (80 : ℕ)) hb.hC_le
    have heq : ((2 : ℝ) ^ (80 : ℕ))⁻¹ = (2 : ℝ) ^ (-80 : ℤ) := by norm_num
    linarith
  have hx18_ge : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num))
  have hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 8) < (rV n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hr1 : 1 ≤ rV n := by
    have : (1 : ℝ) ≤ (rV n : ℝ) := by linarith
    exact_mod_cast this
  have hrpos : (0 : ℝ) < (rV n : ℝ) := by exact_mod_cast (by omega : 0 < rV n)
  have hrN_le : (rV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : rV n * NV n ≤ n := Nat.mul_div_le n (rV n)
    exact_mod_cast hnat
  have hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ) := by
    have hnat : n < rV n * (NV n + 1) := by
      have hdiv := Nat.div_add_mod n (rV n)
      have hmod := Nat.mod_lt n (by omega : 0 < rV n)
      change n < rV n * (n / rV n + 1)
      nlinarith
    have hr' : (n : ℝ) < (rV n : ℝ) * ((NV n : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := (le_div_iff₀ hrpos).mpr (by linarith)
  have hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
    calc
      (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := hN_le_div
      _ ≤ (n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
        div_le_div_of_nonneg_left hxpos.le (by positivity) hr_ge
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by rw [Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_sub hxpos]; norm_num
  have hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by
    calc
      (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := hN_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ) := by
    have h1 : (n : ℝ) / (rV n : ℝ) - 1 ≤ (NV n : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hrpos]; linarith
    have h2 : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((7 : ℝ) / 8) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
        _ ≤ (n : ℝ) / (rV n : ℝ) := div_le_div_of_nonneg_left hxpos.le hrpos hr_le
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ) := by
    have h2inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ 1 / 2 :=
      hsmall_inv.trans (by norm_num)
    calc
      (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) = (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 2048) := by
        rw [← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2inv (Real.rpow_nonneg hxpos.le _)
      _ ≤ (NV n : ℝ) := by linarith
  have hN1 : 1 ≤ NV n := by
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (NV n : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_x : (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : NV n ≤ n := Nat.div_le_self n (rV n)
    exact_mod_cast hnat
  have hCk_sqrt_ge : (2 : ℝ) ^ (45 : ℕ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [hsqrt_xL]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num)) hLhalf_ge1
    have hCk0 : (0 : ℝ) ≤ CkV := by unfold CkV; positivity
    have hCkeq : CkV = (2 : ℝ) ^ (45 : ℕ) := rfl
    nlinarith
  have hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Nat.floor_le (by unfold CkV; positivity)
  have hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    have hlt : CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (kV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbig : (32 : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      le_trans (by norm_num) hCk_sqrt_ge
    linarith
  have hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    linarith
  have hk2 : 2 ≤ kV n := by
    have : (2 : ℝ) ≤ (kV n : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := by
    calc
      (kV n : ℝ) ≤ CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rwa [← hsqrt_xL]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096)) := by
        refine mul_le_mul (le_trans (by unfold CkV; norm_num) hb.hC_le)
          (mul_le_mul_of_nonneg_left hLhalf_le (Real.rpow_nonneg hxpos.le _))
          (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2048 + 1 / 4096) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hkN : kV n ≤ NV n := by
    have h1 : (kV n : ℝ) ≤ (NV n : ℝ) :=
      hk_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hN_ge_rpow)
    exact_mod_cast h1
  have hCm_ge : (2 : ℝ) ^ (51 : ℕ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.one_le_rpow hx1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL1 (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have hCm0 : (0 : ℝ) ≤ CmV := by unfold CmV; positivity
    have hCmeq : CmV = (2 : ℝ) ^ (51 : ℕ) := rfl
    nlinarith
  have hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
    Nat.floor_le (by unfold CmV; positivity)
  have hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ) := by
    have hlt : CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) < (mV n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hm24 : 24 ≤ mV n := by
    have : (24 : ℝ) ≤ (mV n : ℝ) := by linarith
    exact_mod_cast this
  have hm12 : 12 ≤ mV n := by omega
  have hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
    calc
      (mV n : ℝ) ≤ CmV * (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
        rwa [Real.sqrt_eq_rpow] at hm_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((2 : ℝ) / 2048) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (le_trans (by unfold CmV; norm_num) hb.hC_le)
            (Real.rpow_nonneg hxpos.le _))
          hL32_le (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  have hm_le_x : (mV n : ℝ) ≤ (n : ℝ) := by
    calc
      (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := hm_le_rpow
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ) := by
    have hL32 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) =
        (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      calc
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)
          = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add hLpos]; norm_num
    have h1 : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤
        32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have : (0 : ℝ) ≤ 32 * Real.log (n : ℝ) := by positivity
      nlinarith
    have h2 : 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) =
        (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hCm_eq : CmV = 64 * CkV := by unfold CmV CkV; norm_num
      rw [hCm_eq]
      calc
        32 * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) * Real.log (n : ℝ)
          = 32 * CkV * Real.sqrt (n : ℝ) *
              ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)) := by ring
        _ = 32 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by rw [hL32]
        _ = (1 / 2 : ℝ) * (64 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by ring
    linarith
  have hp0 : 0 ≤ pV n := by unfold pV CpV; positivity
  have hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    unfold pV
    rw [hsqrt_xL, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hxpos.le, ← one_div]
    have hCp1 : CpV ≤ 1 := by unfold CpV; norm_num
    have hden : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hLhalf_ge1
    calc
      CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))
        ≤ 1 / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hCp1 (by positivity)
      _ ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hxpos _) hden
  have hp1 : pV n ≤ 1 :=
    hp_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)).trans (by simp))
  have hpk_ge : 30 ≤ pV n * (kV n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hxpos hLpos)
    have h1 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ≤
        pV n * (kV n : ℝ) := mul_le_mul_of_nonneg_left hk_ge_31 hp0
    have h2 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) = 31 := by
      unfold pV CpV CkV
      field_simp [hsq_pos.ne']
      norm_num
    linarith
  have hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ) := by
    have h1 : (mV n : ℝ) * pV n ≤
        (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n :=
      mul_le_mul_of_nonneg_right hm_le hp0
    have hLdiv : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
        Real.log (n : ℝ) := by
      rw [← Real.rpow_sub hLpos]; norm_num
    have h2 : (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n =
        2048 * Real.log (n : ℝ) := by
      unfold pV
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hsqx : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      have hLh : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hCmCp : CmV * CpV = 2048 := by unfold CmV CpV; norm_num
      calc
        CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) *
            (CpV / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))
          = (CmV * CpV) * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2048 * 1 * Real.log (n : ℝ) := by rw [hCmCp, div_self hsqx, hLdiv]
        _ = 2048 * Real.log (n : ℝ) := by ring
    linarith
  exact ⟨hx1, hxpos, hL1, hLpos, hsqrt_xL, hLhalf_ge1, hLhalf_le, hL32_le, hsmall_inv,
    hr_le, hr_ge, hr1, hrpos, hrN_ge, hN_le_div, hN_le, hN_le_rpow, hN_ge, hN_ge_rpow, hN1,
    hN_le_x, hk_le, hk_ge_31, hk_ge_half, hk2, hk_le_rpow, hkN, hm_le, hm_ge, hm24, hm12,
    hm_le_rpow, hm_le_x, hm_ge_32kL, hp0, hp1, hp_le_rpow, hpk_ge, hmp_le⟩

private lemma msv_core_bounds_2 {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    CoreBounds2 n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
        (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) ≤ (NV n : ℝ) * pV n := by
      refine mul_le_mul c1.hN_ge_rpow ?_ (by unfold CpV; positivity) (Nat.cast_nonneg _)
      unfold pV
      rw [c1.hsqrt_xL]
      exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left c1.hLhalf_le (Real.rpow_nonneg hxpos.le _))
    have hCp_ge : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ CpV := by
      have h : (2 : ℝ) ^ (-80 : ℤ) ≤ CpV := by unfold CpV; norm_num
      exact c1.hsmall_inv.trans h
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
          (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
      calc
        (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048 - 1 / 2048 - 1 / 2 - 1 / 4096) :=
            rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2048) /
                ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hCp_ge (by positivity))
              (Real.rpow_nonneg hxpos.le _)
    linarith
  have hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n :=
    le_trans (Real.one_le_rpow hx1 (by norm_num)) hNp_ge
  have hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ) := Nat.le_ceil _
  have hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n := by
    have hlt : (MmaxV n : ℝ) < 6 * (NV n : ℝ) * pV n + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hp0; positivity)
    linarith
  have hMmax1 : 1 ≤ MmaxV n := by
    have : (1 : ℝ) ≤ (MmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have hNp_le : (NV n : ℝ) * pV n ≤ 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (NV n : ℝ) * pV n ≤
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul c1.hN_le ?_ c1.hp0 (by positivity)
        unfold pV; rw [c1.hsqrt_xL]
        exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (Real.rpow_pos_of_pos hxpos _)
          (le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1)
      have h2 : (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) =
          2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
        have hsub : (n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        calc
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2))
            = 2 * CpV * ((n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [hsub]
      linarith
    have h14Cp : 14 * CpV ≤ 1 := by unfold CpV; norm_num
    have hx38_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := Nat.le_ceil _
  have hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := by
    have hlt : (Δ0V n : ℝ) < (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hLpos; positivity)
    linarith [c1.hL1]
  have hΔ0_1 : 1 ≤ Δ0V n := by
    have : (1 : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c1.hL1]
    exact_mod_cast this
  have hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := hΔ0_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by norm_num) hb.hC_le) hb.hlog_le c1.hLpos.le (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hK1_nn : 0 ≤ K1V n := by unfold K1V; positivity
  have hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
    unfold K1V
    calc
      (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 64) < (YmaxV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hYmax1 : 1 ≤ YmaxV n := by
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (YmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    have hZcast : (ZminV n : ℝ) = (Δ0V n : ℝ) * (Δ0V n : ℝ) + 2 * (KintV : ℝ) * (Δ0V n : ℝ) := by
      unfold ZminV; push_cast; ring
    rw [hZcast]
    have h1 : (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      calc
        (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul hΔ0_rpow hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((4 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2 : 2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
      calc
        2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
            (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h3 : (n : ℝ) ^ ((4 : ℝ) / 2048) + (n : ℝ) ^ ((3 : ℝ) / 2048) ≤
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      linarith [rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 2048 ≤ 4 / 2048)]
    have h4 : 2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
      calc
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((4 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    linarith
  have htmin_le : (tminV n : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := Nat.floor_le (by positivity)
  have htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ)) := by
    have : 2 * ((kV n : ℝ) / (12 * (rV n : ℝ))) = (kV n : ℝ) / (6 * (rV n : ℝ)) := by ring
    linarith
  have htmax_ge : (kV n : ℝ) / (3 * (rV n : ℝ)) ≤ (tmaxV n : ℝ) := Nat.le_ceil _
  have htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ) := by
    have hnn : 0 ≤ (kV n : ℝ) / (rV n : ℝ) := by positivity
    have h1 : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 = (1 / 4 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by
      ring
    have h2 : (kV n : ℝ) / (3 * (rV n : ℝ)) = (1 / 3 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by ring
    linarith
  have hkr_ge : (1 / 2 : ℝ) * CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (rV n : ℝ) ≤
      (kV n : ℝ) / (rV n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [c1.hk_ge_half]) c1.hrpos.le
  have hkr_ge_x38 : 24 * (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (kV n : ℝ) / (rV n : ℝ) := by
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((3 : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) c1.hrpos c1.hr_le
    have h2 : 24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) ≤
        (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by
      have hnum : 24 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have h1' : (24 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2' : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1
        nlinarith [Real.rpow_nonneg hxpos.le ((1 : ℝ) / 2)]
      calc
        24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) = (24 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) / (rV n : ℝ) :=
          div_le_div_of_nonneg_right hnum c1.hrpos.le
    rw [← c1.hsqrt_xL] at h2
    linarith
  have htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ) := by
    have hlt : (kV n : ℝ) / (12 * (rV n : ℝ)) < (tminV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (12 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 12 := by ring
      linarith
    have : ((kV n : ℝ) / (12 * (rV n : ℝ))) / 2 = (kV n : ℝ) / (24 * (rV n : ℝ)) := by ring
    linarith
  have htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ) := by
    have : (kV n : ℝ) / (24 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 24 := by ring
    linarith
  have htmin1 : 1 ≤ tminV n := by
    have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
    have : (1 : ℝ) ≤ (tminV n : ℝ) := by linarith
    exact_mod_cast this
  have htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
    have hlt : (tmaxV n : ℝ) < (kV n : ℝ) / (3 * (rV n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hkr_le : (kV n : ℝ) / (rV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      calc
        (kV n : ℝ) / (rV n : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
            div_le_div₀ (by positivity) c1.hk_le_rpow (by positivity) c1.hr_ge
        _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_sub hxpos]; ring_nf
    have h1 : (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (3 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 3 := by ring
      linarith
    calc
      (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := h1
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
    have hcast : (MsumV n : ℝ) = 2 * (Δ0V n : ℝ) * (tmaxV n : ℝ) := by
      unfold MsumV; push_cast; ring
    rw [hcast]
    calc
      2 * (Δ0V n : ℝ) * (tmaxV n : ℝ)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) *
            (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
          refine mul_le_mul
            (mul_le_mul (le_trans (by norm_num) hb.hC_le) hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
            htmax_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  exact ⟨hNp_ge, hNp_ge1, hMmax_ge, hMmax_le, hMmax1, hMmax_le_x38, hΔ0_ge, hΔ0_le, hΔ0_1,
    hΔ0_rpow, hK1_nn, hK1_rpow, hYmax_le, hYmax_ge, hYmax1, hZmin_rpow, htmin_cond, htmax_cond,
    htmin_ge_kr, htmin_ge_x38, htmin1, htmax_le_rpow, hMsum_rpow⟩

private lemma msv_good_maps_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) ∧
    (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 ∧
    (n.choose (4 * kV n) : ℝ) *
      ((NV n |>.choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn_map : Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) := by
    have hr_le_x : 3 * (rV n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have h2 : 12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) := by
        calc
          12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
          _ = (n : ℝ) ^ ((1 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith [c1.hr_le]
    have he_275 : Real.exp 1 ≤ (11 : ℝ) / 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have hmul : Real.exp 1 * (n : ℝ) ≤ (11 : ℝ) / 4 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right he_275 hxpos.le
    linarith [c1.hrN_ge]
  have hbucket : (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 := by
    have h4L : 4 * Real.log (n : ℝ) ≤ ((6 * rV n : ℕ) : ℝ) := by
      push_cast
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have h3 : (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        have h4 : (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
        linarith
      linarith [c1.hr_ge]
    have hpow := pow_half_le_inv_sq_of_four_log_le hx1 h4L
    have hx_big : (8 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := le_trans hb.hC_le (by
        calc (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
      linarith
    calc
      (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul c1.hN_le_x hpow (by positivity) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hproj :
      (n.choose (4 * kV n) : ℝ) *
        (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
    have hN1 := c1.hN1
    have hk2 := c1.hk2
    have hNpos : (0 : ℝ) < (NV n : ℝ) := by exact_mod_cast (by omega : 0 < NV n)
    have hkpos : (0 : ℝ) < (kV n : ℝ) := by exact_mod_cast (by omega : 0 < kV n)
    have h1 : (n.choose (4 * kV n) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) := by
      refine (choose_le_mul_div_pow n (4 * kV n) (by omega)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ (4 * kV n)
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) hkpos (by linarith)
    have h2 : ((NV n).choose (kV n) : ℝ) ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n :=
      choose_le_mul_div_pow (NV n) (kV n) (by omega)
    have h3 : ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) ≤
        (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
      calc
        ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)
          ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              (((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul, mul_comm 4 (kV n)]
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n :=
            (mul_pow _ _ (kV n)).symm
        _ = (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
            congr 1; field_simp [hNpos.ne', hkpos.ne']
    have hbase : (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6 ≤ 1 / 2 := by
      have he6 : (Real.exp 1) ^ 6 ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        le_trans (by
          have : (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 6
          linarith) hb.hC_le
      have hk2_rpow : (kV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
        calc
          (kV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hk_le_rpow 2
          _ = (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hN6_ge : (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) ≤ (NV n : ℝ) ^ 6 := by
        calc
          (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) = ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (NV n : ℝ) ^ 6 := pow_le_pow_left₀ (Real.rpow_nonneg hxpos.le _) c1.hN_ge_rpow 6
      calc
        (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) /
              (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hxpos _) hN6_ge
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_right he6 (by positivity)) hk2_rpow
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4 + 11 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ 1 / 2 := c1.hsmall_inv.trans (by norm_num)
    calc
      (n.choose (4 * kV n) : ℝ) *
          (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2
        ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) *
            ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h3 2) (by positivity) (by positivity)
      _ = ((Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6) ^ kV n := by
          have hA : (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) =
              ((Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul]
          have hB : ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 =
              ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ 2) ^ kV n := by
            rw [← pow_mul, mul_comm (kV n) 2, pow_mul]
          rw [hA, hB, ← mul_pow]
          congr 1
          field_simp [hNpos.ne', hkpos.ne']
      _ ≤ (1 / 2 : ℝ) ^ kV n := pow_le_pow_left₀ (by positivity) hbase (kV n)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
      _ < 1 / 2 := by norm_num
  exact ⟨hn_map, hbucket, hproj⟩

private lemma msv_lemma51_35_bounds {n : ℕ} (c1 : CoreBounds1 n) (c2 : CoreBounds2 n) :
    (∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2) ∧
    (2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2) := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hp0 := c1.hp0
  have hMmaxΔ_over_tmin : (MmaxV n : ℝ) * (Δ0V n : ℝ) / (tminV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) := by
    have htmin1 := c2.htmin1
    have htmin_pos : (0 : ℝ) < (tminV n : ℝ) := by exact_mod_cast (by omega : 0 < tminV n)
    have hNp_sharp : (NV n : ℝ) * pV n ≤
        CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
      have h1 : (NV n : ℝ) * pV n ≤
          ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right c1.hN_le_div c1.hp0
      have h2 : ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hxpos.le
        have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
        have hLhne : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [c1.hrpos.ne', hsqne, hLhne]
        rw [sq, hsq]; ring
      linarith
    have htmin_sharp :
        (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) ≤
        (tminV n : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) / (24 * (rV n : ℝ)) ≤
          (kV n : ℝ) / (24 * (rV n : ℝ)) :=
        div_le_div_of_nonneg_right c1.hk_ge_half (by positivity)
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))] at h1
      have h2 : (1 / 2 : ℝ) * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) /
          (24 * (rV n : ℝ)) =
          (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
        ring
      linarith [c2.htmin_ge_kr]
    have hnum_le : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤
        7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      have hLmul : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        calc
          Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
            = (Real.log (n : ℝ)) ^ (1 : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one]
          _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_sub hLpos]; norm_num
      calc
        (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (7 * ((NV n : ℝ) * pV n)) * ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul (by linarith [c2.hMmax_le]) c2.hΔ0_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (7 * (CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))) *
              ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNp_sharp (by norm_num)) (by positivity)
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by rw [hLmul]
    rw [div_le_iff₀ htmin_pos]
    have hcoeff : 7 * (2 : ℝ) ^ (15 : ℕ) * CpV ≤ (2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV) := by
      unfold CpV CkV; norm_num
    calc
      (MmaxV n : ℝ) * (Δ0V n : ℝ)
        ≤ 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := hnum_le
      _ ≤ ((2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV)) * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
          have hnn : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
            positivity
          have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
          simpa [mul_assoc, mul_div_assoc] using hmul
      _ = (2 : ℝ) ^ (-60 : ℤ) *
            ((1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) := by
          ring
      _ ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
          mul_le_mul_of_nonneg_left htmin_sharp (by positivity)
  have hL51_le : ∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2 := by
    intro t htlo _
    have ht_ge_tmin : (tminV n : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr htlo
    have ht_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (t : ℝ) := le_trans c2.htmin_ge_x38 ht_ge_tmin
    have hMΔ_t : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
      have htmin1 := c2.htmin1
      have h1 : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast (by omega : 0 < tminV n))).mp hMmaxΔ_over_tmin
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) by positivity]
    have hΔ0_ge1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ht2_nn : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg (t : ℝ)
    have hCbig_nn : (0 : ℝ) ≤ (CbigV : ℝ) := Nat.cast_nonneg _
    have hp1 : (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := by
      have hM : (MmaxV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
        have : (MmaxV n : ℝ) ≤ (MmaxV n : ℝ) * (Δ0V n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hΔ0_ge1
        linarith
      have hCb : (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-49 : ℤ) := by unfold CbigV; norm_num
      calc
        (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hCbig_nn) ht_nn
        _ = ((CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCb ht2_nn
    have hΔ_over_t : (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := c2.hΔ0_rpow
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hK1Δ_over_t : K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hxm14 : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ (-80 : ℤ) :=
      (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hδΔ2 : δV n * (Δ0V n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      calc
        (n : ℝ) ^ (-(1 : ℝ) / 64) * (Δ0V n : ℝ) ^ 2
          ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) * ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 64 + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
    have hδΔ : δV n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      have hδ0 : 0 ≤ δV n := by unfold δV; positivity
      have hΔle : (Δ0V n : ℝ) ≤ (Δ0V n : ℝ) ^ 2 := by nlinarith [hΔ0_ge1]
      exact (mul_le_mul_of_nonneg_left hΔle hδ0).trans hδΔ2
    have hδ_le : δV n ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      exact (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hK1Δ_Y : K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ) ≤ (2 : ℝ) ^ (-79 : ℤ) := by
      calc
        K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)
          ≤ ((n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048)) /
              ((n : ℝ) ^ ((1 : ℝ) / 64) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
              (by positivity) c2.hYmax_ge
        _ = 2 * (n : ℝ) ^ ((5 : ℝ) / 2048 - 1 / 64) := by
            rw [← Real.rpow_add hxpos, div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc,
              ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_left (rpow_le_of_le_exp hx1 (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 : ℝ) ^ (-80 : ℤ) := by linarith [c1.hsmall_inv]
        _ = (2 : ℝ) ^ (-79 : ℤ) := by norm_num
    have hMZY : (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      have hY2 : (YmaxV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 64) := by
        calc
          (YmaxV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 2
          _ = (n : ℝ) ^ ((2 : ℝ) / 64) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have ht2 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (t : ℝ) ^ 2 := by
        calc
          (n : ℝ) ^ ((3 : ℝ) / 4) = ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_x38 2
      calc
        (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 64)) :=
            mul_le_mul c2.hMmax_le_x38
              (mul_le_mul c2.hZmin_rpow hY2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 5 / 2048 + 2 / 64) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul c1.hsmall_inv ht2 (by positivity) (by positivity)
    have hK1Δ_t : K1V n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hK1Δ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hΔ_t : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hΔ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hK1_le_t : K1V n ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      (le_mul_of_one_le_right c2.hK1_nn hΔ0_ge1).trans hK1Δ_t
    have h4a : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ))
          = (CasymV : ℝ) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ (CasymV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (Nat.cast_nonneg _)) ht_nn
        _ = (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h6 : 64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          = (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by
            unfold K1V; ring
        _ ≤ (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (by positivity)) ht_nn
        _ = 64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4d : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) ≤
        4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ))
          = (4 * (CbigV : ℝ)) * (K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (4 * (CbigV : ℝ)) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK1Δ_Y (by positivity)) ht2_nn
    have h3a : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2
          = 4 * (δV n * (Δ0V n : ℝ) ^ 2) * (t : ℝ) ^ 2 := by ring
        _ ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ2 (by norm_num)) ht2_nn
    have h3b : 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)
          = 4 * (K1V n * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ 4 * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1Δ_t (by norm_num)) ht_nn
        _ = 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4c : δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * (δV n * (Δ0V n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 * (CbigV : ℝ)) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ (by positivity)) ht2_nn
    have h4e : K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * K1V n * (t : ℝ) := by ring
        _ ≤ (2 * (CbigV : ℝ)) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_le_t (by positivity)) ht_nn
        _ = 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h5 : 16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2
          = (16 * (CbigV : ℝ) ^ 2) * δV n * (t : ℝ) ^ 2 := by ring
        _ ≤ (16 * (CbigV : ℝ) ^ 2) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by positivity)) ht2_nn
    have hp2 : (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ≤
        (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_t hCbig_nn) ht_nn
        _ = (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have hnum_sum :
        (2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ c5V := by
      unfold CbigV CasymV KintV c5V βV; norm_num
    have h3_comb : (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 +
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
      have hadd : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤
          (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by linarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hadd (sq_nonneg (CbigV : ℝ))
    have h4_in : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
        (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      have h4ab : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
        have hlin : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
            (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) =
            (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) +
            (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) := by ring
        have hrhs : 4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 +
              (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2) := by ring
        linarith
      have h4de : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by
        have hlin : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
            2 * (CbigV : ℝ) * (t : ℝ)) =
            K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) +
            K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) := by ring
        have hrhs : (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
        rw [hlin, hrhs]
        exact add_le_add h4d h4e
      have hrhs : (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 =
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by ring
      rw [hrhs]
      exact add_le_add (add_le_add h4ab h4c) h4de
    have h4_comb : 2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) ≤
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h4_in (by positivity : 0 ≤ 2 * (CbigV : ℝ))
    have hcomb := mul_le_mul_of_nonneg_right hnum_sum ht2_nn
    have hcomb_eq :
        ((2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 =
        (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    rw [hcomb_eq] at hcomb
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp1 hp2) h3_comb) h4_comb) h5) h6).trans hcomb
  have hL35_le : 2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2 := by
    have hrk : (rV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) := by
      have hk_ge_x12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (kV n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [c1.hsqrt_xL]; exact le_mul_of_one_le_right (by positivity) c1.hLhalf_ge1
        nlinarith [c1.hk_ge_half]
      calc
        (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := c1.hr_le
        _ = (n : ℝ) ^ (-(3 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (kV n : ℝ) :=
            mul_le_mul (rpow_le_of_le_exp hx1 (by norm_num)) hk_ge_x12 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (kV n : ℝ) := mul_le_mul_of_nonneg_right c1.hsmall_inv (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hcoeff : 2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V) ≤ βV := by
      unfold c5V βV; norm_num
    have hc5_11_nn : 0 ≤ 12 * (c5V + 11) := by unfold c5V βV; norm_num
    have hrk_k : (rV n : ℝ) * (kV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hrk (Nat.cast_nonneg (α := ℝ) (kV n))
      simpa [sq, mul_assoc] using this
    calc
      2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
          (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ))
        = (12 * (c5V + 11)) * ((rV n : ℝ) * (kV n : ℝ)) + 2 * c5V * (kV n : ℝ) ^ 2 := by ring
      _ ≤ (12 * (c5V + 11)) * ((2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2) +
            2 * c5V * (kV n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hrk_k hc5_11_nn) le_rfl
      _ = (2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V)) * (kV n : ℝ) ^ 2 := by ring
      _ ≤ βV * (kV n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  exact ⟨hL51_le, hL35_le⟩
private structure SparseAsymHyp (n : ℕ) : Prop where
  hδ0 : 0 < δV n
  hη1 : δV n < 1
  hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
  hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n
  hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c1b : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ))
  hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n
  hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2
  hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ)
  hgeom2 : (δV n) ^ KintV ≤ 1 / 2

private lemma msv_sparse_asym_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) : SparseAsymHyp n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hδ0 : 0 < δV n := by unfold δV; exact Real.rpow_pos_of_pos hxpos _
  have hη1 : δV n < 1 := by
    unfold δV
    calc
      (n : ℝ) ^ (-(1 : ℝ) / 64) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ < 1 := by norm_num
  have hm_1_128 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hm_1_256 : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hN_1_128 : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := by
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hN_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hmN_1_256 : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := by
    have hmN_le : (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by
      calc
        (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
          mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hmN_le (by positivity)
      _ = (n : ℝ) ^ (((11 : ℝ) / 8 + 4 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hN_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((15 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsqrt_eN_ge : (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ Real.exp 1 * (NV n : ℝ) :=
      c1.hN_ge_rpow.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
    calc
      (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) = Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := Real.sqrt_le_sqrt h1
  have h_eN_le : Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by
    calc
      Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
        mul_le_mul (le_trans he_lt3.le (le_trans (by norm_num) hb.hC_le)) c1.hN_le_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hsqrt_eN_le : Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
    calc
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048)) :=
        Real.sqrt_le_sqrt h_eN_le
      _ = (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
  have hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) :=
    c2.hMsum_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hsqrt_eN_ge)
  have hS_base :
      (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) := by
    have hfac : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) / δV n := by
      rw [one_le_div hδ0]
      have h1 : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) := by
        have hΔ1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
        have hK1' : (1 : ℝ) ≤ (KintV : ℝ) := by unfold KintV; norm_num
        nlinarith
      linarith [hη1]
    exact hA_base.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hfac))
  have hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n := by
    have hrad : Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by
      have h2 : (Δ0V n : ℝ) * (KintV : ℝ) / δV n ≤ (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
        have hδ_inv : (1 : ℝ) / δV n = (n : ℝ) ^ ((1 : ℝ) / 64) := by
          unfold δV
          rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hxpos.le, one_div, inv_inv]
        calc
          (Δ0V n : ℝ) * (KintV : ℝ) / δV n = ((Δ0V n : ℝ) * (KintV : ℝ)) * (1 / δV n) := by ring
          _ ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048)) * (n : ℝ) ^ ((1 : ℝ) / 64) := by
            rw [hδ_inv]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul c2.hΔ0_rpow (le_trans (by unfold KintV; norm_num) hb.hC_le)
                (by positivity) (by positivity))
              (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      calc
        Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) :=
            mul_le_mul h_eN_le h2 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hsq : Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) ≤
        (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := by
      calc
        Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
          ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048)) := Real.sqrt_le_sqrt hrad
        _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) * ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / 64))) *
          pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 hsq (Real.sqrt_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_256 c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1b :
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hmN_1_256 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((12 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) *
            (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul hm_1_256 hsqrt_eN_le (Real.sqrt_nonneg _) (by positivity))
              c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 2048) + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n := by
    have hY1 : (1 : ℝ) ≤ (YmaxV n : ℝ) := by exact_mod_cast c2.hYmax1
    have hle : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤
        (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n := by
      have hnn : 0 ≤ (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n := by
        have := c1.hp0; positivity
      nlinarith
    exact hle.trans hA_c2a
  have hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2 := by
    unfold δV
    calc
      (Δ0V n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64)
        ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
      _ = (n : ℝ) ^ ((4 : ℝ) / 2048 - 1 / 64) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ ≤ 1 / 2 := by norm_num
  have hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    calc
      (δV n) ^ KintV = (n : ℝ) ^ (-(2 : ℝ)) := by
        unfold δV KintV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
  have hgeom2 : (δV n) ^ KintV ≤ 1 / 2 := hηKint.trans (by norm_num)
  exact ⟨hδ0, hη1, hS_c1a, hS_c1b, hS_base, hS_c2, hA_c1a, hA_c1b, hA_base, hA_c2a, hA_c2b,
    hgeom, hηKint, hgeom2⟩

private lemma msv_sec5_prob_lt {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) (sa : SparseAsymHyp n) :
    (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n +
    (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n +
    (∑ h ∈ Finset.Icc 8 (YmaxV n),
      ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) +
    (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
      ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) +
    16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
    8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 4 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hx_ge_2_80 : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := by
    calc
      (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) := hb.hC_le
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hT0 : (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (NV n) (MmaxV n) c2.hMmax1
    have hbase : Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n ≤ 1 / 2 := by
      have hM1 := c2.hMmax1
      have hMpos : (0 : ℝ) < (MmaxV n : ℝ) := by exact_mod_cast (by omega : 0 < MmaxV n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      nlinarith [c2.hMmax_ge, he_lt3, c2.hNp_ge1]
    have h4L : 4 * Real.log (n : ℝ) ≤ (MmaxV n : ℝ) := by
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        calc
          4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (by positivity)
          _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := rpow_le_of_le_exp hx1 (by norm_num)
      linarith [c2.hMmax_ge, c2.hNp_ge]
    calc
      (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n
        ≤ (mV n : ℝ) * ((Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ)) ^ MmaxV n * (pV n) ^ MmaxV n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (mV n : ℝ) * (Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n) ^ MmaxV n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ MmaxV n :=
          mul_le_mul c1.hm_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT1 : (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (mV n) (Δ0V n) c2.hΔ0_1
    have hbase : Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n ≤ 1 / 2 := by
      have hΔ1 := c2.hΔ0_1
      have hΔpos : (0 : ℝ) < (Δ0V n : ℝ) := by exact_mod_cast (by omega : 0 < Δ0V n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔpos]
      have h1 : Real.exp 1 * ((mV n : ℝ) * pV n) ≤ 3 * (2048 * Real.log (n : ℝ)) :=
        mul_le_mul he_lt3.le c1.hmp_le (by have := c1.hp0; positivity) (by norm_num)
      have h2 : Real.exp 1 * (mV n : ℝ) * pV n = Real.exp 1 * ((mV n : ℝ) * pV n) := by ring
      linarith [c2.hΔ0_ge]
    have h4L : 4 * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c2.hΔ0_ge]
    calc
      (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n
        ≤ (NV n : ℝ) * ((Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ)) ^ Δ0V n * (pV n) ^ Δ0V n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (NV n : ℝ) * (Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n) ^ Δ0V n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ Δ0V n :=
          mul_le_mul c1.hN_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT2 :
      (∑ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) < 1 / 24 := by
    have hbase : (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8 ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      have hY8 : (YmaxV n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
        calc
          (YmaxV n : ℝ) ^ 8 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 8 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 8
          _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hp8 : (pV n) ^ 8 ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
        calc
          (pV n) ^ 8 ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 8 := pow_le_pow_left₀ c1.hp0 c1.hp_le_rpow 8
          _ = (n : ℝ) ^ (-(4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      calc
        (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) *
              (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(4 : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity))
                hY8 (by positivity) (by positivity))
              hp8 (by have := c1.hp0; positivity) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048 + ((7 : ℝ) / 8 + 1 / 2048) + 1 / 8 + (-(4 : ℝ))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm : ∀ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      intro h hh
      have hhY : h ≤ YmaxV n := (Finset.mem_Icc.mp hh).2
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have h1 : ((mV n).choose h : ℝ) ≤ (mV n : ℝ) ^ (h + 1) :=
        (choose_le_pow_nat_real (mV n) h).trans (pow_le_pow_right₀ hm1_r (Nat.le_succ h))
      have h2 : ((NV n).choose (h + 1) : ℝ) ≤ (NV n : ℝ) ^ (h + 1) :=
        choose_le_pow_nat_real (NV n) (h + 1)
      have h3 : (h.choose 8 : ℝ) ≤ (YmaxV n : ℝ) ^ 8 :=
        (choose_le_pow_nat_real h 8).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hhY) 8)
      calc
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
          ≤ (mV n : ℝ) ^ (h + 1) * (NV n : ℝ) ^ (h + 1) * ((YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) :=
            mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
              (pow_le_pow_left₀ (by have := c1.hp0; positivity)
                (mul_le_mul_of_nonneg_right h3 (pow_nonneg c1.hp0 _)) (h + 1))
              (by have := c1.hp0; positivity) (by positivity)
        _ = ((mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) := by
            simp only [mul_pow]; ring
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ (h + 1) :=
            pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase (h + 1)
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ 1 :=
            pow_le_pow_of_le_one (by positivity)
              ((rpow_le_of_le_exp hx1 (by norm_num : -(2 : ℝ) ≤ 0)).trans (by simp)) (by omega)
        _ = (n : ℝ) ^ (-(2 : ℝ)) := pow_one _
    have hcard : ((Finset.Icc 8 (YmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc 8 (YmaxV n)).card ≤ YmaxV n := by simp
      exact (Nat.cast_le.mpr hnat).trans
        (c2.hYmax_le.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (1 : ℝ) / 64 ≤ 1)).trans (by rw [Real.rpow_one])))
    calc
      ∑ h ∈ Finset.Icc 8 (YmaxV n),
          ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
            ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
        ≤ ∑ _h ∈ Finset.Icc 8 (YmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 8 (YmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT3 :
      (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) < 1 / 24 := by
    have hbase_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := by
      intro t ht
      have htle : (t : ℝ) ≤ (tmaxV n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2
      have hc : 2 * Real.exp 1 / (CbigV : ℝ) ≤ 1 := by
        have : (CbigV : ℝ) = 1024 := by unfold CbigV; norm_num
        rw [this]; linarith [he_lt3]
      calc
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))
          = (2 * Real.exp 1 / (CbigV : ℝ)) * ((t : ℝ) * pV n) := by ring
        _ ≤ 1 * ((tmaxV n : ℝ) * pV n) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_right htle c1.hp0)
              (by have := c1.hp0; positivity) (by norm_num)
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [one_mul]; exact mul_le_mul c2.htmax_le_rpow c1.hp_le_rpow c1.hp0 (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048 + (-(1 : ℝ) / 2)) := (Real.rpow_add hxpos _ _).symm
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
        (n : ℝ) ^ (-(2 : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans c2.htmin1 (Finset.mem_Icc.mp ht).1
      have htle_x : (t : ℝ) ≤ (n : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2).trans
          (c2.htmax_le_rpow.trans
            ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
              (by rw [Real.rpow_one])))
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have hinner : ∀ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
          (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
        intro d hd
        have hdt : d ≤ t := (Finset.mem_Icc.mp hd).2
        have h1 : ((mV n).choose d : ℝ) ≤ (n : ℝ) ^ t :=
          (choose_le_pow_nat_real (mV n) d).trans
            ((pow_le_pow_right₀ hm1_r hdt).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hm_le_x t))
        have h2 : ((CbigV * t).choose d : ℝ) ≤ (2 : ℝ) ^ (CbigV * t) :=
          choose_le_two_pow_real (CbigV * t) d
        have h3 : (2 : ℝ) ^ (CbigV * t) * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
            ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
          rw [← mul_pow]
          calc
            (2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))) ^ (CbigV * t)
              ≤ ((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ (CbigV * t) :=
                pow_le_pow_left₀ (by have := c1.hp0; positivity) (hbase_t t ht) (CbigV * t)
            _ = (((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ CbigV) ^ t := pow_mul _ CbigV t
            _ = ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
                congr 1; unfold CbigV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
        rw [mul_assoc]
        exact mul_le_mul h1
          ((mul_le_mul_of_nonneg_right h2 (by have := c1.hp0; positivity)).trans h3)
          (by have := c1.hp0; positivity) (by positivity)
      have hNch : ((NV n).choose t : ℝ) ≤ (n : ℝ) ^ t :=
        (choose_le_pow_nat_real (NV n) t).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hN_le_x t)
      have hcard_d : ((Finset.Icc 1 t).card : ℝ) ≤ (n : ℝ) := by
        have hnat : (Finset.Icc 1 t).card = t := by simp
        rw [hnat]; exact htle_x
      calc
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
          ≤ (n : ℝ) ^ t * ∑ _d ∈ Finset.Icc 1 t, ((n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) :=
            mul_le_mul hNch (Finset.sum_le_sum hinner)
              (Finset.sum_nonneg fun _ _ => by have := c1.hp0; positivity) (by positivity)
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ t * (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ t := by
            congr 1
            rw [← mul_pow, ← mul_pow]
            congr 1
            calc
              (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(64 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(64 : ℝ)) := by
                  rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(62 : ℝ)) := by
                  rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ 1 :=
            mul_le_mul hcard_d
              (pow_le_pow_of_le_one (by positivity)
                ((rpow_le_of_le_exp hx1 (by norm_num : -(62 : ℝ) ≤ 0)).trans (by simp)) ht1)
              (by positivity) hxpos.le
        _ = (n : ℝ) ^ (-(61 : ℝ)) := by
            rw [pow_one]
            calc
              (n : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) := by
                rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(61 : ℝ)) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hcard_t : ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc (tminV n) (tmaxV n)).card ≤ tmaxV n := by
        have := c2.htmin1; simp; omega
      exact (Nat.cast_le.mpr hnat).trans
        (c2.htmax_le_rpow.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
            (by rw [Real.rpow_one])))
    calc
      ∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
          ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
        ≤ ∑ _t ∈ Finset.Icc (tminV n) (tmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm_t
      _ = ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard_t (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT45 :
      16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
      8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 12 := by
    have h1 : (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2 :=
      mul_le_mul sa.hgeom (pow_le_pow_left₀ (pow_nonneg sa.hδ0.le _) sa.hηKint 2)
        (by positivity) (by norm_num)
    have h2 : 24 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2) < 1 / 12 := by norm_num
    linarith
  linarith

private lemma msv_ind_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    3 * (1 - pV n / 3) ^ kV n ≤ qV ∧
    4 * qV ≤ Real.exp (-2) ∧
    2 * (n.choose (kV n) : ℝ) *
      (Real.exp (-(mV n : ℝ)) +
        12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
  have hxpos := c1.hxpos
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hmiss : 3 * (1 - pV n / 3) ^ kV n ≤ qV := by
    have h1 : (1 - pV n / 3) ^ kV n ≤ Real.exp (-(pV n * (kV n : ℝ) / 3)) := by
      calc
        (1 - pV n / 3) ^ kV n ≤ (Real.exp (-(pV n / 3))) ^ kV n :=
          pow_le_pow_left₀ (by linarith [c1.hp1]) (one_sub_le_exp_neg (pV n / 3)) (kV n)
        _ = Real.exp (-(pV n * (kV n : ℝ) / 3)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-(pV n * (kV n : ℝ) / 3)) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith [c1.hpk_ge])
    have h3 : 3 * Real.exp (-10) ≤ Real.exp (-2) / 4 := by
      have he8 : (12 : ℝ) ≤ Real.exp 8 := by
        calc
          (12 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he_gt2.le 8
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      have hmul : Real.exp (-10) * Real.exp 8 = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos _
      nlinarith
    unfold qV
    linarith
  have hq_exp : 4 * qV ≤ Real.exp (-2) := by unfold qV; linarith
  have hInd_lt :
      2 * (n.choose (kV n) : ℝ) *
        (Real.exp (-(mV n : ℝ)) +
          12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
    have hnk : (n.choose (kV n) : ℝ) ≤ Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
      calc
        (n.choose (kV n) : ℝ) ≤ (n : ℝ) ^ kV n := choose_le_pow_nat_real n (kV n)
        _ = Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hxpos, Real.rpow_natCast]
    have hk2 := c1.hk2
    have hkL : (2 : ℝ) ^ (80 : ℕ) ≤ (kV n : ℝ) * Real.log (n : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (kV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ kV n)
      nlinarith [hb.hlog_ge]
    have hpart1 : 2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ)) < 1 / 4 := by
      calc
        2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ))
          ≤ 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) * Real.exp (-(mV n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk (by norm_num)) (Real.exp_pos _).le
        _ = 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ) - (mV n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (-3) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [c1.hm_ge_32kL])) (by norm_num)
        _ < 1 / 4 := by
            have he3 : (8 : ℝ) < Real.exp 3 := by
              calc
                (8 : ℝ) = 2 ^ 3 := by norm_num
                _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 3)⁻¹ < 1 / 8 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he3
            linarith
    have hpart2 :
        2 * (n.choose (kV n) : ℝ) *
          (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 4 := by
      have hm24 := c1.hm24
      have hm12_ge : (mV n : ℝ) / 24 ≤ ((mV n / 12 : ℕ) : ℝ) := by
        have hnat : mV n ≤ 24 * (mV n / 12) := by omega
        have hr' : (mV n : ℝ) ≤ 24 * ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hm12_pos : (0 : ℝ) < ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mV n / 12)
      have hm_div : (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) ≤ 24 :=
        (div_le_iff₀ hm12_pos).mpr (by linarith)
      have hbase_nn : 0 ≤ Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by unfold βV; norm_num)
      have hbase_le :
          Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ Real.exp (-3) := by
        have h1 : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ 3 * 24 * (6 * βV) := by
          have : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) =
              Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) := by ring
          rw [this]
          have h2 : Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) ≤ 3 * 24 :=
            mul_le_mul he_lt3.le hm_div (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (by norm_num)
          have hβ0 : 0 ≤ 6 * βV := by unfold βV; norm_num
          nlinarith
        have h3 : 3 * 24 * (6 * βV) ≤ Real.exp (-3) := by
          have he3 : Real.exp 3 ≤ 27 := by
            calc
              Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 3
              _ = 27 := by norm_num
          rw [Real.exp_neg]
          have hinv : (27 : ℝ)⁻¹ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) he3
          have hnum : 3 * 24 * (6 * βV) ≤ (27 : ℝ)⁻¹ := by unfold βV; norm_num
          linarith
        linarith
      have hpow_le : (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12) ≤
          Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) := by
        calc
          (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)
            ≤ (Real.exp (-3)) ^ (mV n / 12) :=
              pow_le_pow_left₀ hbase_nn hbase_le (mV n / 12)
          _ = Real.exp (-(3 * ((mV n / 12 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith [hm12_ge, c1.hm_ge_32kL])
      calc
        2 * (n.choose (kV n) : ℝ) *
            (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12))
          ≤ 24 * (Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ)))) := by
            have hmul := mul_le_mul hnk hpow_le (pow_nonneg hbase_nn _) (Real.exp_pos _).le
            linarith
        _ = 24 * Real.exp (-(3 * (kV n : ℝ) * Real.log (n : ℝ))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ 24 * Real.exp (-7) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ < 1 / 4 := by
            have he7 : (128 : ℝ) < Real.exp 7 := by
              calc
                (128 : ℝ) = 2 ^ 7 := by norm_num
                _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 7)⁻¹ < 1 / 128 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he7
            linarith
    linarith
  exact ⟨hmiss, hq_exp, hInd_lt⟩

/-- Main asymptotic theorem: Morris–Sahasrabudhe–Verstraëte [MSV26] $s = 3$ upper bound for
Erdős Problem 620. There exists $C > 0$ such that for all sufficiently large $n$, there is a
$K_4$-free graph on $n$ vertices with no induced triangle-free subgraph on more than
$C \sqrt{n \log n}$ vertices. -/
theorem erdos_620_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 →
          (S.card : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  refine ⟨4 * CkV, by unfold CkV; positivity, ?_⟩
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ) :=
    ev_const_le_log ((2 : ℝ) ^ (80 : ℕ))
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_log_le_rpow (by norm_num)
  have hev4 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_const_le_rpow ((2 : ℝ) ^ (80 : ℕ)) (by norm_num)
  filter_upwards [hev1, hev2, hev3, hev4] with n hn2 hlog_ge hlog_le hC_le
  have hb : AsympBase n := ⟨hn2, hlog_ge, hlog_le, hC_le⟩
  have c1 := msv_core_bounds_1 hb
  have c2 := msv_core_bounds_2 hb c1
  have ⟨hn_map, hbucket, hproj⟩ := msv_good_maps_bounds hb c1
  have ⟨hL51_le, hL35_le⟩ := msv_lemma51_35_bounds c1 c2
  have sa := msv_sparse_asym_bounds hb c1 c2
  have hSec5_lt := msv_sec5_prob_lt hb c1 c2 sa
  have ⟨hmiss, hq_exp, hInd_lt⟩ := msv_ind_bounds hb c1
  have hq0 : 0 ≤ qV := by unfold qV; positivity
  have hq1 : qV ≤ 1 := by
    unfold qV
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨G, hK4, hTri⟩ := exists_msvGraph_small_triFree
    c1.hr1 c1.hN1 c1.hk2 c1.hkN c1.hm12 c2.htmin1 c2.hMmax1 c2.hΔ0_1
    (by unfold CbigV; norm_num) c2.hYmax1 (by unfold KintV; norm_num)
    c1.hp0 c1.hp1 hq0 hq1 (by unfold βV; positivity) (by unfold c5V βV; positivity)
    sa.hδ0 c2.hK1_nn sa.hδ0 sa.hη1
    hn_map hbucket hproj
    c2.htmin_cond c2.htmax_cond le_rfl hL51_le hL35_le
    le_rfl sa.hS_c1a sa.hS_c1b sa.hS_base sa.hS_c2
    (by unfold ZminV; omega) (by unfold ZminV; omega)
    (by unfold CasymV; omega)
    sa.hA_c1a sa.hA_c1b sa.hA_base sa.hA_c2a sa.hA_c2b sa.hgeom sa.hgeom2 hSec5_lt
    hmiss hq_exp hInd_lt
  refine ⟨G, hK4, fun S hScf => ?_⟩
  have hSlt : S.card < 4 * kV n := hTri S hScf
  have hS_le : (S.card : ℝ) ≤ 4 * (kV n : ℝ) := by
    have : S.card ≤ 4 * kV n := Nat.le_of_lt hSlt
    exact_mod_cast this
  nlinarith [c1.hk_le]

end Erdos620.Upper
