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

public import Constant6a.Ws48Defs
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Finset.Powerset

/-!
# Finite-Set Entropy and Conditionally IID Coupling for WS48

Purely finite-sum proof of Liu's conditionally IID coupling entropy criterion specialized
to the independent + Example 5 two-protocol combination with $\ell_0 = 7/10$,
$c_0 = 1531/4000$, $m_0 = 2469/4000$, $\alpha_0 = 2000/2469$, $\beta_0 = 469/2469$.
-/

@[expose] public section

open Finset

namespace Ws48

/-! ### Elementary identities for `Real.negMulLog`, `H`, and `f0` -/

lemma negMulLog_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.negMulLog]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.negMulLog]
  simp only [Real.negMulLog, Real.log_mul ha'.ne' hb'.ne']
  ring

lemma negMulLog_split {p q : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.negMulLog (p * q) + Real.negMulLog (p * (1 - q)) = Real.negMulLog p + p * H q := by
  rw [negMulLog_mul_nonneg hp hq0, negMulLog_mul_nonneg hp (by linarith)]
  simp only [H, Real.negMulLog]
  ring

lemma f0_zero : f0 0 = 0 := by simp [f0]

lemma f0_one : f0 1 = 0 := by simp [f0]

lemma f0_add_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + f0 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold f0 ell0
  constructor <;> nlinarith

lemma f0_sub_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - f0 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold f0 ell0
  constructor <;> nlinarith

/-! ### Finset powerset sum splitting -/

lemma sum_powerset_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (F : Finset ℕ → ℝ) :
    ∑ Z ∈ (insert a S).powerset, F Z = ∑ X ∈ S.powerset, (F X + F (insert a X)) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro X hX hXimg
    rw [Finset.mem_powerset] at hX
    rw [Finset.mem_image] at hXimg
    rcases hXimg with ⟨Y, _, rfl⟩
    exact ha (hX (Finset.mem_insert_self a Y))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
    have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
    have := congrArg (fun T => T.erase a) hXY
    simpa [Finset.erase_insert haX, Finset.erase_insert haY] using this
  rw [Finset.sum_image hinj, Finset.sum_add_distrib]

lemma sum_powerset_insert_not_mem_self {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (F : Finset ℕ → ℝ) :
    ∑ Z ∈ (insert a S).powerset with a ∉ Z, F Z = ∑ X ∈ S.powerset, F X := by
  have hfilt : (insert a S).powerset.filter (fun Z => a ∉ Z) = S.powerset := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_insert_iff]
    constructor
    · rintro ⟨hsub, haZ⟩
      simpa [Finset.erase_eq_of_notMem haZ] using hsub
    · intro hsub
      exact ⟨by simpa [Finset.erase_eq_of_notMem (fun h => ha (hsub h))] using hsub,
        fun h => ha (hsub h)⟩
  rw [hfilt]

lemma sum_powerset_insert_not_mem_other {a b : ℕ} {S : Finset ℕ} (ha : a ∉ S) (hb : b ∈ S)
    (F : Finset ℕ → ℝ) :
    ∑ Z ∈ (insert a S).powerset with b ∉ Z, F Z =
      ∑ X ∈ S.powerset with b ∉ X, (F X + F (insert a X)) := by
  have hba : b ≠ a := fun h => ha (h ▸ hb)
  rw [Finset.sum_filter, sum_powerset_insert ha (fun Z => if b ∉ Z then F Z else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hbX : b ∈ X
  · have hbIns : b ∈ insert a X := Finset.mem_insert_of_mem hbX
    simp [hbX, hbIns]
  · have hbIns : b ∉ insert a X := by simp [hba, hbX]
    simp [hbX, hbIns]

/-! ### Finite Shannon entropy, chain rule, and Gibbs' inequality -/

/-- Shannon entropy (in nats) of a distribution `p` on `S.powerset`. -/
noncomputable def shEnt (S : Finset ℕ) (p : Finset ℕ → ℝ) : ℝ :=
  ∑ X ∈ S.powerset, Real.negMulLog (p X)

lemma shEnt_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (p' : Finset ℕ → ℝ)
    (hp'_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ p' Z) :
    let p : Finset ℕ → ℝ := fun X => p' X + p' (insert a X)
    let q : Finset ℕ → ℝ := fun X => if p X = 0 then 1 else p' X / p X
    shEnt (insert a S) p' = shEnt S p + ∑ X ∈ S.powerset, p X * H (q X) := by
  intro p q
  unfold shEnt
  rw [sum_powerset_insert ha (fun Z => Real.negMulLog (p' Z)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hX1 : X ∈ (insert a S).powerset :=
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
  have hX2 : insert a X ∈ (insert a S).powerset :=
    Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
  have hp1 : 0 ≤ p' X := hp'_nn X hX1
  have hp2 : 0 ≤ p' (insert a X) := hp'_nn (insert a X) hX2
  have hp0 : 0 ≤ p X := add_nonneg hp1 hp2
  by_cases hpz : p X = 0
  · have h1 : p' X = 0 := by linarith
    have h2 : p' (insert a X) = 0 := by linarith
    simp [hpz, h1, h2]
  · have hq0 : 0 ≤ q X := by
      simp only [q, hpz, ↓reduceIte]
      exact div_nonneg hp1 hp0
    have hq1 : q X ≤ 1 := by
      simp only [q, hpz, ↓reduceIte]
      rw [div_le_one (lt_of_le_of_ne hp0 (Ne.symm hpz))]
      linarith
    have hm1 : p X * q X = p' X := by
      simp only [q, hpz, ↓reduceIte]
      exact mul_div_cancel₀ _ hpz
    have hm2 : p X * (1 - q X) = p' (insert a X) := by
      have : p X * (1 - q X) = p X - p X * q X := by ring
      rw [this, hm1]
      dsimp only [p]
      ring
    rw [← hm1, ← hm2]
    exact negMulLog_split hp0 hq0 hq1

lemma shEnt_le_log_card {S : Finset ℕ} {A : Finset (Finset ℕ)} {p : Finset ℕ → ℝ}
    (hAS : A ⊆ S.powerset) (hA : A.Nonempty)
    (hp_nn : ∀ X ∈ S.powerset, 0 ≤ p X)
    (hp_sum : ∑ X ∈ S.powerset, p X = 1)
    (hp_supp : ∀ X ∈ S.powerset, X ∉ A → p X = 0) :
    shEnt S p ≤ Real.log (A.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsumA : ∑ X ∈ A, p X = 1 := by
    rw [← hp_sum]
    exact Finset.sum_subset hAS fun X hX hXA => hp_supp X hX hXA
  have hshA : shEnt S p = ∑ X ∈ A, Real.negMulLog (p X) := by
    unfold shEnt
    symm
    refine Finset.sum_subset hAS fun X hX hXA => ?_
    rw [hp_supp X hX hXA, Real.negMulLog_zero]
  rw [hshA]
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.negMulLog :=
    Real.strictConcaveOn_negMulLog.concaveOn
  have hjensen := hconc.le_map_sum (t := A) (w := fun _ => (1 : ℝ) / (A.card : ℝ)) (p := p)
    (fun _ _ => by positivity)
    (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hcard_pos.ne')
    (fun X hX => hp_nn X (hAS hX))
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsumA, mul_one] at hjensen
  have hval : Real.negMulLog (1 / (A.card : ℝ)) = (1 / (A.card : ℝ)) * Real.log (A.card : ℝ) := by
    simp only [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hval] at hjensen
  have hinv_pos : (0 : ℝ) < 1 / (A.card : ℝ) := by positivity
  exact le_of_mul_le_mul_left hjensen hinv_pos

lemma shEnt_unif {S : Finset ℕ} {A : Finset (Finset ℕ)}
    (hAS : A ⊆ S.powerset) (hA : A.Nonempty) :
    shEnt S (fun X => if X ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) = Real.log (A.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  unfold shEnt
  have hsub : ∑ X ∈ A, Real.negMulLog ((1 : ℝ) / (A.card : ℝ)) =
      ∑ X ∈ S.powerset, Real.negMulLog (if X ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) := by
    rw [← Finset.sum_subset hAS]
    · refine Finset.sum_congr rfl fun X hX => by simp [hX]
    · intro X _ hXA
      simp [hXA]
  rw [← hsub, Finset.sum_const, nsmul_eq_mul]
  simp only [Real.negMulLog, one_div, Real.log_inv]
  field_simp [hcard_pos.ne']

/-! ### General Jensen step for union pushforward entropies -/

lemma shEnt_union_step {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (Q ρ : Finset ℕ → Finset ℕ → ℝ) (R' : Finset ℕ → ℝ)
    (hQ_nn : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset, 0 ≤ Q X Y)
    (hρ_Icc : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset, ρ X Y ∈ Set.Icc (0 : ℝ) 1)
    (hR'_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ R' Z)
    (hR_marg : ∀ Z ∈ S.powerset,
      R' Z + R' (insert a Z) =
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then Q X Y else 0)
    (hR_zero : ∀ Z ∈ S.powerset,
      R' Z = ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then Q X Y * ρ X Y else 0) :
    let R : Finset ℕ → ℝ := fun Z =>
      ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then Q X Y else 0
    shEnt S R + ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, Q X Y * H (ρ X Y) ≤
      shEnt (insert a S) R' := by
  intro R
  have hchain := shEnt_insert ha R' hR'_nn
  dsimp only at hchain
  rw [hchain]
  have hsh_eq : shEnt S (fun X => R' X + R' (insert a X)) = shEnt S R := by
    unfold shEnt
    exact Finset.sum_congr rfl fun Z hZ => by dsimp only; rw [hR_marg Z hZ]
  rw [hsh_eq]
  refine add_le_add le_rfl ?_
  have hswap : ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, Q X Y * H (ρ X Y) =
      ∑ Z ∈ S.powerset, ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
        if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hXY : X ∪ Y ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hX)
        (Finset.mem_powerset.mp hY))
    simp [hXY]
  rw [hswap]
  refine Finset.sum_le_sum fun Z hZ => ?_
  have hRm : R' Z + R' (insert a Z) = R Z := hR_marg Z hZ
  simp only [hRm]
  have hRZ_nn : 0 ≤ R Z := by
    refine Finset.sum_nonneg fun X hX => Finset.sum_nonneg fun Y hY => ?_
    split_ifs
    · exact hQ_nn X hX Y hY
    · exact le_rfl
  by_cases hRZ : R Z = 0
  · have hQzero : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset, X ∪ Y = Z → Q X Y = 0 := by
      have h1 : ∀ X ∈ S.powerset,
          (∑ Y ∈ S.powerset, if X ∪ Y = Z then Q X Y else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun X hX => Finset.sum_nonneg fun Y hY => by
          split_ifs
          · exact hQ_nn X hX Y hY
          · exact le_rfl)).mp hRZ
      intro X hX Y hY hXY
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun Y' hY' => by
        split_ifs
        · exact hQ_nn X hX Y' hY'
        · exact le_rfl)).mp (h1 X hX) Y hY
      simpa [hXY] using h2
    have hlhs : (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
        if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun X hX => Finset.sum_eq_zero fun Y hY => ?_
      split_ifs with hXY
      · rw [hQzero X hX Y hY hXY, zero_mul]
      · rfl
    rw [hlhs, hRZ, zero_mul]
  · have hRZ_pos : 0 < R Z := lt_of_le_of_ne hRZ_nn (Ne.symm hRZ)
    let P := S.powerset ×ˢ S.powerset
    let w : Finset ℕ × Finset ℕ → ℝ :=
      fun xy => (if xy.1 ∪ xy.2 = Z then Q xy.1 xy.2 else 0) / R Z
    have hw_nn : ∀ xy ∈ P, 0 ≤ w xy := by
      intro xy hxy
      rcases Finset.mem_product.mp hxy with ⟨hX, hY⟩
      dsimp only [w]
      refine div_nonneg ?_ hRZ_nn
      split_ifs
      · exact hQ_nn xy.1 hX xy.2 hY
      · exact le_rfl
    have hw_sum : ∑ xy ∈ P, w xy = 1 := by
      dsimp only [w, P]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [Finset.sum_product]
      exact div_self hRZ
    have hρ_mem : ∀ xy ∈ P, ρ xy.1 xy.2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro xy hxy
      rcases Finset.mem_product.mp hxy with ⟨hX, hY⟩
      exact hρ_Icc xy.1 hX xy.2 hY
    have hjensen := concaveOn_H.le_map_sum hw_nn hw_sum hρ_mem
    simp only [smul_eq_mul] at hjensen
    have hmean : ∑ xy ∈ P, w xy * ρ xy.1 xy.2 = R' Z / R Z := by
      dsimp only [w, P]
      rw [Finset.sum_product]
      have hterm : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset,
          (if X ∪ Y = Z then Q X Y else 0) / R Z * ρ X Y =
            (if X ∪ Y = Z then Q X Y * ρ X Y else 0) / R Z := by
        intro X _ Y _
        split_ifs <;> ring
      calc ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (if X ∪ Y = Z then Q X Y else 0) / R Z * ρ X Y
          = ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (if X ∪ Y = Z then Q X Y * ρ X Y else 0) / R Z :=
            Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => hterm X hX Y hY
        _ = (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              if X ∪ Y = Z then Q X Y * ρ X Y else 0) / R Z := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = R' Z / R Z := by rw [← hR_zero Z hZ]
    have hlhs_eq : ∑ xy ∈ P, w xy * H (ρ xy.1 xy.2) =
        (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
          if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0) / R Z := by
      dsimp only [w, P]
      rw [Finset.sum_product]
      have hterm : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset,
          (if X ∪ Y = Z then Q X Y else 0) / R Z * H (ρ X Y) =
            (if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0) / R Z := by
        intro X _ Y _
        split_ifs <;> ring
      calc ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (if X ∪ Y = Z then Q X Y else 0) / R Z * H (ρ X Y)
          = ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0) / R Z :=
            Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => hterm X hX Y hY
        _ = (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              if X ∪ Y = Z then Q X Y * H (ρ X Y) else 0) / R Z := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hmean, hlhs_eq] at hjensen
    simp only [hRZ, ↓reduceIte]
    have := mul_le_mul_of_nonneg_left hjensen hRZ_nn
    rwa [mul_div_cancel₀ _ hRZ] at this

/-! ### Conditionally IID couplings and list Cauchy–Schwarz -/

/-- A finite mixture of conditionally IID distributions on `S.powerset` with marginal `p`. -/
structure CondIID (S : Finset ℕ) (p : Finset ℕ → ℝ) where
  L : List (ℝ × (Finset ℕ → ℝ))
  hlam : ∀ c ∈ L, 0 ≤ c.1
  hlam_sum : (L.map Prod.fst).sum = 1
  hmu_nn : ∀ c ∈ L, ∀ X ∈ S.powerset, 0 ≤ c.2 X
  hmu_sum : ∀ c ∈ L, ∑ X ∈ S.powerset, c.2 X = 1
  hmu_supp : ∀ c ∈ L, ∀ X ∈ S.powerset, p X = 0 → c.2 X = 0
  hmarg : ∀ X ∈ S.powerset, (L.map (fun c => c.1 * c.2 X)).sum = p X

/-- Joint distribution `Q(X, Y) = ∑_k λ_k μ_k(X) μ_k(Y)` of a conditionally IID coupling. -/
noncomputable def CondIID.joint {S : Finset ℕ} {p : Finset ℕ → ℝ}
    (C : CondIID S p) (X Y : Finset ℕ) : ℝ :=
  (C.L.map (fun c => c.1 * c.2 X * c.2 Y)).sum

/-- Union pushforward `R(Z) = ∑_{X ∪ Y = Z} Q(X, Y)` of a conditionally IID coupling. -/
noncomputable def CondIID.unionDist {S : Finset ℕ} {p : Finset ℕ → ℝ}
    (C : CondIID S p) (Z : Finset ℕ) : ℝ :=
  ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then C.joint X Y else 0

/-- Union pushforward of the independent coupling `p ⊗ p`. -/
noncomputable def indUnionDist (S : Finset ℕ) (p : Finset ℕ → ℝ) (Z : Finset ℕ) : ℝ :=
  ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then p X * p Y else 0

lemma CondIID.joint_nonneg {S : Finset ℕ} {p : Finset ℕ → ℝ} (C : CondIID S p)
    {X Y : Finset ℕ} (hX : X ∈ S.powerset) (hY : Y ∈ S.powerset) :
    0 ≤ C.joint X Y := by
  unfold CondIID.joint
  refine List.sum_nonneg ?_
  intro r hr
  rw [List.mem_map] at hr
  rcases hr with ⟨c, hc, rfl⟩
  exact mul_nonneg (mul_nonneg (C.hlam c hc) (C.hmu_nn c hc X hX)) (C.hmu_nn c hc Y hY)

lemma CondIID.unionDist_nonneg {S : Finset ℕ} {p : Finset ℕ → ℝ} (C : CondIID S p)
    (Z : Finset ℕ) : 0 ≤ C.unionDist Z := by
  unfold CondIID.unionDist
  refine Finset.sum_nonneg fun X hX => Finset.sum_nonneg fun Y hY => ?_
  split_ifs
  · exact C.joint_nonneg hX hY
  · exact le_rfl

lemma list_sum_finset_sum {α β : Type*} (L : List α) (s : Finset β) (f : α → β → ℝ) :
    ∑ b ∈ s, (L.map (fun a => f a b)).sum = (L.map (fun a => ∑ b ∈ s, f a b)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma CondIID.unionDist_sum {S : Finset ℕ} {p : Finset ℕ → ℝ} (C : CondIID S p) :
    ∑ Z ∈ S.powerset, C.unionDist Z = 1 := by
  unfold CondIID.unionDist
  rw [Finset.sum_comm]
  have hcollapse : ∑ X ∈ S.powerset, ∑ Z ∈ S.powerset, ∑ Y ∈ S.powerset,
      (if X ∪ Y = Z then C.joint X Y else 0) =
      ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y := by
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hXY : X ∪ Y ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hX)
        (Finset.mem_powerset.mp hY))
    simp [hXY]
  rw [hcollapse]
  unfold CondIID.joint
  have h1 : ∀ X ∈ S.powerset, ∑ Y ∈ S.powerset, (C.L.map (fun c => c.1 * c.2 X * c.2 Y)).sum =
      (C.L.map (fun c => c.1 * c.2 X)).sum := by
    intro X _
    rw [list_sum_finset_sum]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [← Finset.mul_sum, C.hmu_sum c hc, mul_one]
  rw [Finset.sum_congr rfl h1, list_sum_finset_sum]
  have h2 : C.L.map (fun c => ∑ X ∈ S.powerset, c.1 * c.2 X) = C.L.map Prod.fst := by
    refine List.map_congr_left fun c hc => ?_
    rw [← Finset.mul_sum, C.hmu_sum c hc, mul_one]
  rw [h2, C.hlam_sum]

lemma CondIID.unionDist_supp_uc {S : Finset ℕ} {p : Finset ℕ → ℝ} (C : CondIID S p)
    {A : Finset (Finset ℕ)}
    (huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hp_supp : ∀ X ∈ S.powerset, X ∉ A → p X = 0)
    {Z : Finset ℕ} (hZA : Z ∉ A) :
    C.unionDist Z = 0 := by
  unfold CondIID.unionDist
  refine Finset.sum_eq_zero fun X hX => Finset.sum_eq_zero fun Y hY => ?_
  split_ifs with hXY
  · unfold CondIID.joint
    refine List.sum_eq_zero ?_
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨c, hc, rfl⟩
    by_cases hXA : X ∈ A
    · have hYA : Y ∉ A := fun hYA => hZA (hXY ▸ huc X hXA Y hYA)
      rw [C.hmu_supp c hc Y hY (hp_supp Y hY hYA), mul_zero]
    · rw [C.hmu_supp c hc X hX (hp_supp X hX hXA), mul_zero, zero_mul]
  · rfl

/-- The independent coupling `[(1, p)]` as a `CondIID S p`. -/
noncomputable def CondIID.ind (S : Finset ℕ) (p : Finset ℕ → ℝ)
    (hp_nn : ∀ X ∈ S.powerset, 0 ≤ p X) (hp_sum : ∑ X ∈ S.powerset, p X = 1) :
    CondIID S p where
  L := [(1, p)]
  hlam := by simp
  hlam_sum := by simp
  hmu_nn := by
    intro c hc X hX
    simp only [List.mem_singleton] at hc
    subst hc
    exact hp_nn X hX
  hmu_sum := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hp_sum
  hmu_supp := by
    intro c hc X _ hpz
    simp only [List.mem_singleton] at hc
    subst hc
    exact hpz
  hmarg := by simp

lemma CondIID.ind_unionDist (S : Finset ℕ) (p : Finset ℕ → ℝ)
    (hp_nn : ∀ X ∈ S.powerset, 0 ≤ p X) (hp_sum : ∑ X ∈ S.powerset, p X = 1) (Z : Finset ℕ) :
    (CondIID.ind S p hp_nn hp_sum).unionDist Z = indUnionDist S p Z := by
  simp [CondIID.unionDist, CondIID.joint, CondIID.ind, indUnionDist]

/-! ### List Cauchy–Schwarz inequality -/

lemma list_weighted_var_expand (L : List (ℝ × ℝ)) (M : ℝ) :
    (L.map (fun x => x.1 * (x.2 - M) ^ 2)).sum =
      (L.map (fun x => x.1 * x.2 ^ 2)).sum - 2 * M * (L.map (fun x => x.1 * x.2)).sum +
        M ^ 2 * (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma list_sq_sum_le (L : List (ℝ × ℝ))
    (h1 : ∀ x ∈ L, 0 ≤ x.1) (hsum : (L.map Prod.fst).sum = 1) :
    ((L.map (fun x => x.1 * x.2)).sum) ^ 2 ≤ (L.map (fun x => x.1 * x.2 ^ 2)).sum := by
  set M := (L.map (fun x => x.1 * x.2)).sum
  have hvar : 0 ≤ (L.map (fun x => x.1 * (x.2 - M) ^ 2)).sum := by
    refine List.sum_nonneg ?_
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨x, hx, rfl⟩
    exact mul_nonneg (h1 x hx) (sq_nonneg _)
  rw [list_weighted_var_expand, hsum] at hvar
  nlinarith

/-! ### One-coordinate Example 5 extension of a `CondIID` coupling -/

/-- Extended component distribution on `(insert a S).powerset` for coin sign `sgn ∈ {1, -1}`. -/
noncomputable def extMu (a : ℕ) (q : Finset ℕ → ℝ) (sgn : ℝ) (mu : Finset ℕ → ℝ)
    (X : Finset ℕ) : ℝ :=
  if a ∉ X then mu X * (q X + sgn * f0 (q X))
  else mu (X.erase a) * (1 - q (X.erase a) - sgn * f0 (q (X.erase a)))

lemma extMu_not_mem {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (q : Finset ℕ → ℝ) (sgn : ℝ)
    (mu : Finset ℕ → ℝ) {X : Finset ℕ} (hX : X ∈ S.powerset) :
    extMu a q sgn mu X = mu X * (q X + sgn * f0 (q X)) := by
  have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
  simp [extMu, haX]

lemma extMu_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (q : Finset ℕ → ℝ) (sgn : ℝ)
    (mu : Finset ℕ → ℝ) {X : Finset ℕ} (hX : X ∈ S.powerset) :
    extMu a q sgn mu (insert a X) = mu X * (1 - q X - sgn * f0 (q X)) := by
  have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
  simp [extMu, Finset.erase_insert haX]

lemma extMu_sum_pair {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (q : Finset ℕ → ℝ) (sgn : ℝ)
    (mu : Finset ℕ → ℝ) {X : Finset ℕ} (hX : X ∈ S.powerset) :
    extMu a q sgn mu X + extMu a q sgn mu (insert a X) = mu X := by
  rw [extMu_not_mem ha q sgn mu hX, extMu_insert ha q sgn mu hX]
  ring

lemma list_map_flatMap_pair {α β : Type*} (L : List α) (g₁ g₂ : α → β) (h : β → ℝ) :
    ((L.flatMap (fun x => [g₁ x, g₂ x])).map h).sum =
      (L.map (fun x => h (g₁ x) + h (g₂ x))).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih]

/-- Extend a `CondIID S p` coupling by one coordinate `a ∉ S` using the Example 5 coin flip. -/
noncomputable def CondIID.extend {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (p' : Finset ℕ → ℝ)
    (hp'_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ p' Z)
    (C : CondIID S (fun X => p' X + p' (insert a X))) :
    CondIID (insert a S) p' :=
  let p : Finset ℕ → ℝ := fun X => p' X + p' (insert a X)
  let q : Finset ℕ → ℝ := fun X => if p X = 0 then 1 else p' X / p X
  { L := C.L.flatMap (fun c => [(c.1 / 2, extMu a q 1 c.2), (c.1 / 2, extMu a q (-1) c.2)])
    hlam := by
      intro c' hc'
      rw [List.mem_flatMap] at hc'
      rcases hc' with ⟨c, hc, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> linarith [C.hlam c hc]
    hlam_sum := by
      rw [list_map_flatMap_pair]
      have : C.L.map (fun c => c.1 / 2 + c.1 / 2) = C.L.map Prod.fst :=
        List.map_congr_left fun c _ => by ring
      rw [this, C.hlam_sum]
    hmu_nn := by
      intro c' hc' Z hZ
      rw [List.mem_flatMap] at hc'
      rcases hc' with ⟨c, hc, hmem⟩
      have hsub : Z ⊆ insert a S := Finset.mem_powerset.mp hZ
      by_cases haZ : a ∈ Z
      · set X := Z.erase a
        have hX : X ∈ S.powerset := Finset.mem_powerset.mpr (Finset.subset_insert_iff.mp hsub)
        have hZ_eq : insert a X = Z := Finset.insert_erase haZ
        have hX1 : X ∈ (insert a S).powerset :=
          Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
        have hX2 : insert a X ∈ (insert a S).powerset := hZ_eq.symm ▸ hZ
        have hp1 : 0 ≤ p' X := hp'_nn X hX1
        have hp2 : 0 ≤ p' (insert a X) := hp'_nn (insert a X) hX2
        have hq_Icc : q X ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [q]
          split_ifs with hpz
          · exact ⟨by norm_num, le_rfl⟩
          · have hp_pos : 0 < p X := lt_of_le_of_ne (add_nonneg hp1 hp2) (Ne.symm hpz)
            exact ⟨div_nonneg hp1 hp_pos.le, (div_le_one hp_pos).mpr (by dsimp only [p]; linarith)⟩
        rw [← hZ_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · dsimp only
          rw [extMu_insert ha q 1 c.2 hX]
          have hb := (f0_add_mem_Icc hq_Icc.1 hq_Icc.2).2
          exact mul_nonneg (C.hmu_nn c hc X hX) (by linarith)
        · dsimp only
          rw [extMu_insert ha q (-1) c.2 hX]
          have hb := (f0_sub_mem_Icc hq_Icc.1 hq_Icc.2).2
          exact mul_nonneg (C.hmu_nn c hc X hX) (by linarith)
      · have hX : Z ∈ S.powerset := by
          rw [Finset.mem_powerset]
          simpa [Finset.erase_eq_of_notMem haZ] using Finset.subset_insert_iff.mp hsub
        have hX2 : insert a Z ∈ (insert a S).powerset :=
          Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
        have hp1 : 0 ≤ p' Z := hp'_nn Z hZ
        have hp2 : 0 ≤ p' (insert a Z) := hp'_nn (insert a Z) hX2
        have hq_Icc : q Z ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [q]
          split_ifs with hpz
          · exact ⟨by norm_num, le_rfl⟩
          · have hp_pos : 0 < p Z := lt_of_le_of_ne (add_nonneg hp1 hp2) (Ne.symm hpz)
            exact ⟨div_nonneg hp1 hp_pos.le, (div_le_one hp_pos).mpr (by dsimp only [p]; linarith)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · dsimp only
          rw [extMu_not_mem ha q 1 c.2 hX]
          have hb := (f0_add_mem_Icc hq_Icc.1 hq_Icc.2).1
          exact mul_nonneg (C.hmu_nn c hc Z hX) (by linarith)
        · dsimp only
          rw [extMu_not_mem ha q (-1) c.2 hX]
          have hb := (f0_sub_mem_Icc hq_Icc.1 hq_Icc.2).1
          exact mul_nonneg (C.hmu_nn c hc Z hX) (by linarith)
    hmu_sum := by
      intro c' hc'
      rw [List.mem_flatMap] at hc'
      rcases hc' with ⟨c, hc, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [sum_powerset_insert ha]
        calc ∑ X ∈ S.powerset, (extMu a q 1 c.2 X + extMu a q 1 c.2 (insert a X))
            = ∑ X ∈ S.powerset, c.2 X :=
              Finset.sum_congr rfl fun X hX => extMu_sum_pair ha q 1 c.2 hX
          _ = 1 := C.hmu_sum c hc
      · rw [sum_powerset_insert ha]
        calc ∑ X ∈ S.powerset, (extMu a q (-1) c.2 X + extMu a q (-1) c.2 (insert a X))
            = ∑ X ∈ S.powerset, c.2 X :=
              Finset.sum_congr rfl fun X hX => extMu_sum_pair ha q (-1) c.2 hX
          _ = 1 := C.hmu_sum c hc
    hmu_supp := by
      intro c' hc' Z hZ hp'Z
      rw [List.mem_flatMap] at hc'
      rcases hc' with ⟨c, hc, hmem⟩
      have hsub : Z ⊆ insert a S := Finset.mem_powerset.mp hZ
      by_cases haZ : a ∈ Z
      · set X := Z.erase a
        have hX : X ∈ S.powerset := Finset.mem_powerset.mpr (Finset.subset_insert_iff.mp hsub)
        have hZ_eq : insert a X = Z := Finset.insert_erase haZ
        rw [← hZ_eq] at hp'Z ⊢
        by_cases hpX : p X = 0
        · have hmu0 : c.2 X = 0 := C.hmu_supp c hc X hX hpX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [extMu_insert ha q _ c.2 hX, hmu0]
        · have hq1 : q X = 1 := by
            dsimp only [q]
            rw [ite_eq_right hpX]
            have : p X = p' X := by dsimp only [p]; linarith
            rw [this, div_self (this ▸ hpX)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [extMu_insert ha q _ c.2 hX, hq1, f0_one]
      · have hX : Z ∈ S.powerset := by
          rw [Finset.mem_powerset]
          simpa [Finset.erase_eq_of_notMem haZ] using Finset.subset_insert_iff.mp hsub
        by_cases hpZ : p Z = 0
        · have hmu0 : c.2 Z = 0 := C.hmu_supp c hc Z hX hpZ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [extMu_not_mem ha q _ c.2 hX, hmu0]
        · have hq0 : q Z = 0 := by
            dsimp only [q]
            rw [ite_eq_right hpZ, hp'Z, zero_div]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [extMu_not_mem ha q _ c.2 hX, hq0, f0_zero]
    hmarg := by
      intro Z hZ
      rw [list_map_flatMap_pair]
      have hsub : Z ⊆ insert a S := Finset.mem_powerset.mp hZ
      by_cases haZ : a ∈ Z
      · set X := Z.erase a
        have hX : X ∈ S.powerset := Finset.mem_powerset.mpr (Finset.subset_insert_iff.mp hsub)
        have hZ_eq : insert a X = Z := Finset.insert_erase haZ
        have hX1 : X ∈ (insert a S).powerset :=
          Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
        have hX2 : insert a X ∈ (insert a S).powerset := hZ_eq.symm ▸ hZ
        rw [← hZ_eq]
        have hmap : C.L.map (fun c =>
            c.1 / 2 * extMu a q 1 c.2 (insert a X) + c.1 / 2 * extMu a q (-1) c.2 (insert a X)) =
            C.L.map (fun c => (c.1 * c.2 X) * (1 - q X)) := by
          refine List.map_congr_left fun c _ => ?_
          rw [extMu_insert ha q 1 c.2 hX, extMu_insert ha q (-1) c.2 hX]
          ring
        rw [hmap]
        have hmul : (C.L.map (fun c => (c.1 * c.2 X) * (1 - q X))).sum =
            (C.L.map (fun c => c.1 * c.2 X)).sum * (1 - q X) := by
          rw [← List.sum_map_mul_right]
        rw [hmul, C.hmarg X hX]
        dsimp only [q]
        split_ifs with hpz
        · have hp1 := hp'_nn X hX1
          have hp2 := hp'_nn (insert a X) hX2
          dsimp only [p] at hpz
          linarith
        · have h1 : p X * (1 - p' X / p X) = p X - p X * (p' X / p X) := by ring
          rw [h1, mul_div_cancel₀ _ hpz]
          dsimp only [p]
          ring
      · have hX : Z ∈ S.powerset := by
          rw [Finset.mem_powerset]
          simpa [Finset.erase_eq_of_notMem haZ] using Finset.subset_insert_iff.mp hsub
        have hX2 : insert a Z ∈ (insert a S).powerset :=
          Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
        have hmap : C.L.map (fun c =>
            c.1 / 2 * extMu a q 1 c.2 Z + c.1 / 2 * extMu a q (-1) c.2 Z) =
            C.L.map (fun c => (c.1 * c.2 Z) * q Z) := by
          refine List.map_congr_left fun c _ => ?_
          rw [extMu_not_mem ha q 1 c.2 hX, extMu_not_mem ha q (-1) c.2 hX]
          ring
        rw [hmap]
        have hmul : (C.L.map (fun c => (c.1 * c.2 Z) * q Z)).sum =
            (C.L.map (fun c => c.1 * c.2 Z)).sum * q Z := by
          rw [← List.sum_map_mul_right]
        rw [hmul, C.hmarg Z hX]
        dsimp only [q]
        split_ifs with hpz
        · have hp1 := hp'_nn Z hZ
          have hp2 := hp'_nn (insert a Z) hX2
          dsimp only [p] at hpz
          linarith
        · exact mul_div_cancel₀ _ hpz }

lemma CondIID.extend_joint_not_mem {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (p' : Finset ℕ → ℝ) (hp'_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ p' Z)
    (C : CondIID S (fun X => p' X + p' (insert a X)))
    {X Y : Finset ℕ} (hX : X ∈ S.powerset) (hY : Y ∈ S.powerset) :
    let q : Finset ℕ → ℝ := fun T => if p' T + p' (insert a T) = 0 then 1
      else p' T / (p' T + p' (insert a T))
    (C.extend ha p' hp'_nn).joint X Y = C.joint X Y * r0 (q X) (q Y) := by
  intro q
  unfold CondIID.joint CondIID.extend
  dsimp only
  rw [list_map_flatMap_pair]
  have hmap : C.L.map (fun c =>
      c.1 / 2 * extMu a q 1 c.2 X * extMu a q 1 c.2 Y +
        c.1 / 2 * extMu a q (-1) c.2 X * extMu a q (-1) c.2 Y) =
      C.L.map (fun c => (c.1 * c.2 X * c.2 Y) * r0 (q X) (q Y)) := by
    refine List.map_congr_left fun c _ => ?_
    rw [extMu_not_mem ha q 1 c.2 hX, extMu_not_mem ha q 1 c.2 hY,
      extMu_not_mem ha q (-1) c.2 hX, extMu_not_mem ha q (-1) c.2 hY, r0_eq_add_f0]
    ring
  rw [hmap, ← List.sum_map_mul_right]

lemma CondIID.extend_joint_marg {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (p' : Finset ℕ → ℝ) (hp'_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ p' Z)
    (C : CondIID S (fun X => p' X + p' (insert a X)))
    {X Y : Finset ℕ} (hX : X ∈ S.powerset) (hY : Y ∈ S.powerset) :
    let C' := C.extend ha p' hp'_nn
    C'.joint X Y + C'.joint X (insert a Y) + C'.joint (insert a X) Y +
        C'.joint (insert a X) (insert a Y) = C.joint X Y := by
  intro C'
  set q : Finset ℕ → ℝ := fun T => if p' T + p' (insert a T) = 0 then 1
    else p' T / (p' T + p' (insert a T))
  have hL : ∀ L : List (ℝ × (Finset ℕ → ℝ)),
      (L.map (fun c => c.1 * c.2 X * c.2 Y)).sum +
      (L.map (fun c => c.1 * c.2 X * c.2 (insert a Y))).sum +
      (L.map (fun c => c.1 * c.2 (insert a X) * c.2 Y)).sum +
      (L.map (fun c => c.1 * c.2 (insert a X) * c.2 (insert a Y))).sum =
      (L.map (fun c => c.1 * (c.2 X + c.2 (insert a X)) * (c.2 Y + c.2 (insert a Y)))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith
  unfold CondIID.joint
  rw [hL]
  dsimp only [C', CondIID.extend]
  rw [list_map_flatMap_pair]
  have hmap : C.L.map (fun c =>
      c.1 / 2 * (extMu a q 1 c.2 X + extMu a q 1 c.2 (insert a X)) *
        (extMu a q 1 c.2 Y + extMu a q 1 c.2 (insert a Y)) +
      c.1 / 2 * (extMu a q (-1) c.2 X + extMu a q (-1) c.2 (insert a X)) *
        (extMu a q (-1) c.2 Y + extMu a q (-1) c.2 (insert a Y))) =
      C.L.map (fun c => c.1 * c.2 X * c.2 Y) := by
    refine List.map_congr_left fun c _ => ?_
    rw [extMu_sum_pair ha q 1 c.2 hX, extMu_sum_pair ha q 1 c.2 hY,
      extMu_sum_pair ha q (-1) c.2 hX, extMu_sum_pair ha q (-1) c.2 hY]
    ring
  rw [hmap]

lemma union_split_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (Q' : Finset ℕ → Finset ℕ → ℝ) {Z : Finset ℕ} (hZ : Z ∈ S.powerset) :
    (∑ X' ∈ (insert a S).powerset, ∑ Y' ∈ (insert a S).powerset,
        if X' ∪ Y' = Z then Q' X' Y' else 0) =
      ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then Q' X Y else 0 := by
  have haZ : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
  rw [sum_powerset_insert ha]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sum_powerset_insert ha, sum_powerset_insert ha]
  have hzero : ∀ Y ∈ S.powerset,
      (if X ∪ insert a Y = Z then Q' X (insert a Y) else 0) = 0 ∧
      (if insert a X ∪ Y = Z then Q' (insert a X) Y else 0) = 0 ∧
      (if insert a X ∪ insert a Y = Z then Q' (insert a X) (insert a Y) else 0) = 0 := by
    intro Y _
    refine ⟨?_, ?_, ?_⟩
    · rw [ite_eq_right]; intro h; exact haZ (h ▸ Finset.mem_union_right _ (Finset.mem_insert_self a Y))
    · rw [ite_eq_right]; intro h; exact haZ (h ▸ Finset.mem_union_left _ (Finset.mem_insert_self a X))
    · rw [ite_eq_right]; intro h; exact haZ (h ▸ Finset.mem_union_left _ (Finset.mem_insert_self a X))
  have h2 : (∑ Y ∈ S.powerset,
      ((if insert a X ∪ Y = Z then Q' (insert a X) Y else 0) +
       (if insert a X ∪ insert a Y = Z then Q' (insert a X) (insert a Y) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun Y hY => ?_
    rcases hzero Y hY with ⟨_, h2, h3⟩
    rw [h2, h3, add_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun Y hY => ?_
  rcases hzero Y hY with ⟨h1, _, _⟩
  rw [h1, add_zero]

lemma union_split_insert_pair {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (Q' : Finset ℕ → Finset ℕ → ℝ) {Z : Finset ℕ} (hZ : Z ∈ S.powerset) :
    (∑ X' ∈ (insert a S).powerset, ∑ Y' ∈ (insert a S).powerset,
        if X' ∪ Y' = Z then Q' X' Y' else 0) +
    (∑ X' ∈ (insert a S).powerset, ∑ Y' ∈ (insert a S).powerset,
        if X' ∪ Y' = insert a Z then Q' X' Y' else 0) =
    ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
      if X ∪ Y = Z then
        Q' X Y + Q' X (insert a Y) + Q' (insert a X) Y + Q' (insert a X) (insert a Y)
      else 0 := by
  have haZ : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
  rw [union_split_insert ha Q' hZ]
  have hIns : (∑ X' ∈ (insert a S).powerset, ∑ Y' ∈ (insert a S).powerset,
      if X' ∪ Y' = insert a Z then Q' X' Y' else 0) =
      ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
        if X ∪ Y = Z then
          Q' X (insert a Y) + Q' (insert a X) Y + Q' (insert a X) (insert a Y)
        else 0 := by
    rw [sum_powerset_insert ha]
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [sum_powerset_insert ha, sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
    have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
    have haXY : a ∉ X ∪ Y := by simp [haX, haY]
    have h0 : ¬ (X ∪ Y = insert a Z) := fun h => haXY (h ▸ Finset.mem_insert_self a Z)
    have heq1 : (X ∪ insert a Y = insert a Z) ↔ (X ∪ Y = Z) := by
      rw [Finset.union_insert]
      exact ⟨fun h => by
          have := congrArg (fun T => T.erase a) h
          simpa [Finset.erase_insert haXY, Finset.erase_insert haZ] using this,
        fun h => by rw [h]⟩
    have heq2 : (insert a X ∪ Y = insert a Z) ↔ (X ∪ Y = Z) := by
      rw [Finset.insert_union]
      exact ⟨fun h => by
          have := congrArg (fun T => T.erase a) h
          simpa [Finset.erase_insert haXY, Finset.erase_insert haZ] using this,
        fun h => by rw [h]⟩
    have heq3 : (insert a X ∪ insert a Y = insert a Z) ↔ (X ∪ Y = Z) := by
      rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      exact ⟨fun h => by
          have := congrArg (fun T => T.erase a) h
          simpa [Finset.erase_insert haXY, Finset.erase_insert haZ] using this,
        fun h => by rw [h]⟩
    rw [ite_eq_right h0, zero_add]
    by_cases hXY : X ∪ Y = Z
    · rw [ite_eq_left (heq1.mpr hXY), ite_eq_left (heq2.mpr hXY), ite_eq_left (heq3.mpr hXY), ite_eq_left hXY]
      ring
    · rw [ite_eq_right (mt heq1.mp hXY), ite_eq_right (mt heq2.mp hXY), ite_eq_right (mt heq3.mp hXY), ite_eq_right hXY]
      ring
  rw [hIns, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs <;> ring

/-! ### Inductive entropy theorem -/

theorem exists_condIID_entropy_bound
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      H (g0 x) * H (g0 y) ≤ H (r0 x y) ^ 2)
    (hS : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * H y + y * H x) / m0 ≤
        2 * alpha0 * H (x * y) + 2 * beta0 * Real.sqrt (H (g0 x) * H (g0 y)))
    (S : Finset ℕ) :
    ∀ (p : Finset ℕ → ℝ)
      (_hp_nn : ∀ X ∈ S.powerset, 0 ≤ p X)
      (_hp_sum : ∑ X ∈ S.powerset, p X = 1)
      (m_min : ℝ)
      (_hmargin : ∀ a ∈ S, m_min ≤ ∑ X ∈ S.powerset with a ∉ X, p X),
    ∃ C : CondIID S p,
      (m_min / m0) * shEnt S p ≤
        alpha0 * shEnt S (indUnionDist S p) + beta0 * shEnt S C.unionDist := by
  induction S using Finset.induction_on with
  | empty =>
    intro p hp_nn hp_sum m_min _
    refine ⟨CondIID.ind ∅ p hp_nn hp_sum, ?_⟩
    have hp0 : p ∅ = 1 := by simpa using hp_sum
    have hsh : shEnt ∅ p = 0 := by simp [shEnt, hp0]
    have hsh_ind : shEnt ∅ (indUnionDist ∅ p) = 0 := by
      simp [shEnt, indUnionDist, hp0]
    have hsh_ex5 : shEnt ∅ (CondIID.ind ∅ p hp_nn hp_sum).unionDist = 0 := by
      simp [shEnt, CondIID.ind_unionDist, indUnionDist, hp0]
    rw [hsh, hsh_ind, hsh_ex5]
    simp
  | @insert a S ha ih =>
    intro p' hp'_nn hp'_sum m_min hmargin
    set p : Finset ℕ → ℝ := fun X => p' X + p' (insert a X)
    set q : Finset ℕ → ℝ := fun X => if p X = 0 then 1 else p' X / p X
    have hp_nn : ∀ X ∈ S.powerset, 0 ≤ p X := by
      intro X hX
      have hX1 : X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
      have hX2 : insert a X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
      exact add_nonneg (hp'_nn X hX1) (hp'_nn (insert a X) hX2)
    have hp_sum : ∑ X ∈ S.powerset, p X = 1 := by
      rw [← hp'_sum, sum_powerset_insert ha]
    have hq_Icc : ∀ X ∈ S.powerset, q X ∈ Set.Icc (0 : ℝ) 1 := by
      intro X hX
      have hX1 : X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
      have hX2 : insert a X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
      dsimp only [q]
      split_ifs with hpz
      · exact ⟨by norm_num, le_rfl⟩
      · have hp_pos : 0 < p X := lt_of_le_of_ne (hp_nn X hX) (Ne.symm hpz)
        exact ⟨div_nonneg (hp'_nn X hX1) hp_pos.le,
          (div_le_one hp_pos).mpr (by dsimp only [p]; linarith [hp'_nn (insert a X) hX2])⟩
    have hp_mul_q : ∀ X ∈ S.powerset, p X * q X = p' X := by
      intro X hX
      have hX1 : X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans (Finset.subset_insert a S))
      have hX2 : insert a X ∈ (insert a S).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hX))
      dsimp only [q]
      split_ifs with hpz
      · have : p' X = 0 := by dsimp only [p] at hpz; linarith [hp'_nn X hX1, hp'_nn (insert a X) hX2]
        simp [hpz, this]
      · exact mul_div_cancel₀ _ hpz
    have hmargin_S : ∀ b ∈ S, m_min ≤ ∑ X ∈ S.powerset with b ∉ X, p X := by
      intro b hb
      rw [← sum_powerset_insert_not_mem_other ha hb p']
      exact hmargin b (Finset.mem_insert_of_mem hb)
    rcases ih p hp_nn hp_sum m_min hmargin_S with ⟨C, hIH⟩
    let C' : CondIID (insert a S) p' := C.extend ha p' hp'_nn
    refine ⟨C', ?_⟩
    -- Step 1: Chain rule for p'
    have hchain_p : shEnt (insert a S) p' = shEnt S p + ∑ X ∈ S.powerset, p X * H (q X) :=
      shEnt_insert ha p' hp'_nn
    -- Step 2: Lower bound on shEnt (insert a S) (indUnionDist (insert a S) p')
    have hind_nn : ∀ Z ∈ (insert a S).powerset, 0 ≤ indUnionDist (insert a S) p' Z := by
      intro Z _
      rw [← CondIID.ind_unionDist (insert a S) p' hp'_nn hp'_sum Z]
      exact (CondIID.ind (insert a S) p' hp'_nn hp'_sum).unionDist_nonneg Z
    have hind_marg : ∀ Z ∈ S.powerset,
        indUnionDist (insert a S) p' Z + indUnionDist (insert a S) p' (insert a Z) =
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then p X * p Y else 0 := by
      intro Z hZ
      unfold indUnionDist
      rw [union_split_insert_pair ha (fun X Y => p' X * p' Y) hZ]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
      split_ifs
      · dsimp only [p]; ring
      · rfl
    have hind_zero : ∀ Z ∈ S.powerset,
        indUnionDist (insert a S) p' Z =
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            if X ∪ Y = Z then (p X * p Y) * (q X * q Y) else 0 := by
      intro Z hZ
      unfold indUnionDist
      rw [union_split_insert ha (fun X Y => p' X * p' Y) hZ]
      refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
      split_ifs
      · rw [← hp_mul_q X hX, ← hp_mul_q Y hY]; ring
      · rfl
    have hstep_ind :
        shEnt S (indUnionDist S p) +
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, (p X * p Y) * H (q X * q Y) ≤
        shEnt (insert a S) (indUnionDist (insert a S) p') :=
      shEnt_union_step ha (fun X Y => p X * p Y) (fun X Y => q X * q Y)
        (indUnionDist (insert a S) p')
        (fun X hX Y hY => mul_nonneg (hp_nn X hX) (hp_nn Y hY))
        (fun X hX Y hY => ⟨mul_nonneg (hq_Icc X hX).1 (hq_Icc Y hY).1,
          (mul_le_mul_of_nonneg_right (hq_Icc X hX).2 (hq_Icc Y hY).1).trans (by linarith [(hq_Icc Y hY).2])⟩)
        hind_nn hind_marg hind_zero
    -- Step 3: Lower bound on shEnt (insert a S) C'.unionDist
    have hex5_marg : ∀ Z ∈ S.powerset,
        C'.unionDist Z + C'.unionDist (insert a Z) =
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, if X ∪ Y = Z then C.joint X Y else 0 := by
      intro Z hZ
      unfold CondIID.unionDist
      rw [union_split_insert_pair ha C'.joint hZ]
      refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
      split_ifs
      · exact C.extend_joint_marg ha p' hp'_nn hX hY
      · rfl
    have hex5_zero : ∀ Z ∈ S.powerset,
        C'.unionDist Z =
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            if X ∪ Y = Z then C.joint X Y * r0 (q X) (q Y) else 0 := by
      intro Z hZ
      unfold CondIID.unionDist
      rw [union_split_insert ha C'.joint hZ]
      refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
      split_ifs
      · exact C.extend_joint_not_mem ha p' hp'_nn hX hY
      · rfl
    have hstep_ex5 :
        shEnt S C.unionDist +
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y * H (r0 (q X) (q Y)) ≤
        shEnt (insert a S) C'.unionDist :=
      shEnt_union_step ha C.joint (fun X Y => r0 (q X) (q Y)) C'.unionDist
        (fun X hX Y hY => C.joint_nonneg hX hY)
        (fun X hX Y hY => r0_mem_Icc (hq_Icc X hX).1 (hq_Icc X hX).2
          (hq_Icc Y hY).1 (hq_Icc Y hY).2)
        (fun Z _ => C'.unionDist_nonneg Z)
        hex5_marg hex5_zero
    -- Step 4: Apply hR and list Cauchy-Schwarz to the Example 5 increment
    set s : Finset ℕ → ℝ := fun X => Real.sqrt (H (g0 (q X)))
    have hR_step :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y * (s X * s Y) ≤
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y * H (r0 (q X) (q Y)) := by
      refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => ?_
      refine mul_le_mul_of_nonneg_left ?_ (C.joint_nonneg hX hY)
      have hr0_Icc := r0_mem_Icc (hq_Icc X hX).1 (hq_Icc X hX).2 (hq_Icc Y hY).1 (hq_Icc Y hY).2
      have hHr0_nn : 0 ≤ H (r0 (q X) (q Y)) := H_nonneg hr0_Icc.1 hr0_Icc.2
      have hgX_Icc := g0_mem_Icc (hq_Icc X hX).1 (hq_Icc X hX).2
      have hgY_Icc := g0_mem_Icc (hq_Icc Y hY).1 (hq_Icc Y hY).2
      have hsq : Real.sqrt (H (g0 (q X)) * H (g0 (q Y))) ≤ H (r0 (q X) (q Y)) := by
        rw [Real.sqrt_le_left hHr0_nn]
        exact hR (q X) (hq_Icc X hX) (q Y) (hq_Icc Y hY)
      rwa [Real.sqrt_mul (H_nonneg hgX_Icc.1 hgX_Icc.2)] at hsq
    have hCS_lhs :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y * (s X * s Y) =
          (C.L.map (fun c => c.1 * (∑ X ∈ S.powerset, c.2 X * s X) ^ 2)).sum := by
      unfold CondIID.joint
      have h1 : ∀ X ∈ S.powerset,
          ∑ Y ∈ S.powerset, (C.L.map (fun c => c.1 * c.2 X * c.2 Y)).sum * (s X * s Y) =
            (C.L.map (fun c => (c.1 * c.2 X * s X) * (∑ Y ∈ S.powerset, c.2 Y * s Y))).sum := by
        intro X _
        have hmul : ∀ Y ∈ S.powerset,
            (C.L.map (fun c => c.1 * c.2 X * c.2 Y)).sum * (s X * s Y) =
              (C.L.map (fun c => (c.1 * c.2 X * s X) * (c.2 Y * s Y))).sum := by
          intro Y _
          rw [← List.sum_map_mul_right]
          congr 1
          refine List.map_congr_left fun c _ => ?_
          ring
        rw [Finset.sum_congr rfl hmul, list_sum_finset_sum]
        congr 1
        refine List.map_congr_left fun c _ => ?_
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, list_sum_finset_sum]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [← Finset.sum_mul]
      have hfac : ∑ X ∈ S.powerset, c.1 * c.2 X * s X =
          c.1 * ∑ X ∈ S.powerset, c.2 X * s X := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => by ring
      rw [hfac]
      ring
    have hCS_mean :
        (C.L.map (fun c => c.1 * ∑ X ∈ S.powerset, c.2 X * s X)).sum =
          ∑ X ∈ S.powerset, p X * s X := by
      have h1 : C.L.map (fun c => c.1 * ∑ X ∈ S.powerset, c.2 X * s X) =
          C.L.map (fun c => ∑ X ∈ S.powerset, c.1 * c.2 X * s X) := by
        refine List.map_congr_left fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => by ring
      rw [h1, ← list_sum_finset_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [← C.hmarg X hX, ← List.sum_map_mul_right]
    have hCS_ineq :
        (∑ X ∈ S.powerset, p X * s X) ^ 2 ≤
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, C.joint X Y * (s X * s Y) := by
      rw [hCS_lhs, ← hCS_mean]
      have hcs := list_sq_sum_le
        (C.L.map (fun c => (c.1, ∑ X ∈ S.powerset, c.2 X * s X)))
        (by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨c, hc, rfl⟩
          exact C.hlam c hc)
        (by
          rw [List.map_map]
          exact C.hlam_sum)
      simpa [List.map_map, Function.comp_def] using hcs
    have hsq_expand :
        (∑ X ∈ S.powerset, p X * s X) ^ 2 =
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            (p X * p Y) * Real.sqrt (H (g0 (q X)) * H (g0 (q Y))) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hgX_Icc := g0_mem_Icc (hq_Icc X hX).1 (hq_Icc X hX).2
      rw [Real.sqrt_mul (H_nonneg hgX_Icc.1 hgX_Icc.2)]
      dsimp only [s]
      ring
    have hex5_inc :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            (p X * p Y) * Real.sqrt (H (g0 (q X)) * H (g0 (q Y))) ≤
          shEnt (insert a S) C'.unionDist - shEnt S C.unionDist := by
      linarith
    have hind_inc :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, (p X * p Y) * H (q X * q Y) ≤
          shEnt (insert a S) (indUnionDist (insert a S) p') - shEnt S (indUnionDist S p) := by
      linarith
    -- Step 5: Combine via hS
    have hcomb_S :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            (p X * p Y) * ((q X * H (q Y) + q Y * H (q X)) / m0) ≤
          2 * alpha0 * (shEnt (insert a S) (indUnionDist (insert a S) p') -
              shEnt S (indUnionDist S p)) +
          2 * beta0 * (shEnt (insert a S) C'.unionDist - shEnt S C.unionDist) := by
      have hsum_hS :
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (p X * p Y) * ((q X * H (q Y) + q Y * H (q X)) / m0) ≤
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (p X * p Y) * (2 * alpha0 * H (q X * q Y) +
                2 * beta0 * Real.sqrt (H (g0 (q X)) * H (g0 (q Y)))) := by
        refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => ?_
        exact mul_le_mul_of_nonneg_left
          (hS (q X) (hq_Icc X hX) (q Y) (hq_Icc Y hY))
          (mul_nonneg (hp_nn X hX) (hp_nn Y hY))
      have hrhs_split :
          ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (p X * p Y) * (2 * alpha0 * H (q X * q Y) +
                2 * beta0 * Real.sqrt (H (g0 (q X)) * H (g0 (q Y)))) =
          2 * alpha0 * (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset, (p X * p Y) * H (q X * q Y)) +
          2 * beta0 * (∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (p X * p Y) * Real.sqrt (H (g0 (q X)) * H (g0 (q Y)))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
        · refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
      rw [hrhs_split] at hsum_hS
      have hα_nn : 0 ≤ 2 * alpha0 := by linarith [alpha0_pos]
      have hβ_nn : 0 ≤ 2 * beta0 := by linarith [beta0_pos]
      have h1 := mul_le_mul_of_nonneg_left hind_inc hα_nn
      have h2 := mul_le_mul_of_nonneg_left hex5_inc hβ_nn
      linarith
    -- Step 6: Evaluate LHS of hcomb_S and apply the marginal lower bound at a
    have hlhs_eval :
        ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
            (p X * p Y) * ((q X * H (q Y) + q Y * H (q X)) / m0) =
          2 * ((∑ X ∈ S.powerset, p' X) / m0) * (∑ X ∈ S.powerset, p X * H (q X)) := by
      have hterm : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset,
          (p X * p Y) * ((q X * H (q Y) + q Y * H (q X)) / m0) =
            (p' X / m0) * (p Y * H (q Y)) + (p X * H (q X)) * (p' Y / m0) := by
        intro X hX Y hY
        rw [← hp_mul_q X hX, ← hp_mul_q Y hY]
        ring
      calc ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              (p X * p Y) * ((q X * H (q Y) + q Y * H (q X)) / m0)
          = ∑ X ∈ S.powerset, ∑ Y ∈ S.powerset,
              ((p' X / m0) * (p Y * H (q Y)) + (p X * H (q X)) * (p' Y / m0)) :=
            Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => hterm X hX Y hY
        _ = (∑ X ∈ S.powerset, p' X / m0) * (∑ Y ∈ S.powerset, p Y * H (q Y)) +
            (∑ X ∈ S.powerset, p X * H (q X)) * (∑ Y ∈ S.powerset, p' Y / m0) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = 2 * ((∑ X ∈ S.powerset, p' X) / m0) * (∑ X ∈ S.powerset, p X * H (q X)) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            ring
    have hm_a : m_min ≤ ∑ X ∈ S.powerset, p' X := by
      rw [← sum_powerset_insert_not_mem_self ha p']
      exact hmargin a (Finset.mem_insert_self a S)
    have hHsum_nn : 0 ≤ ∑ X ∈ S.powerset, p X * H (q X) :=
      Finset.sum_nonneg fun X hX =>
        mul_nonneg (hp_nn X hX) (H_nonneg (hq_Icc X hX).1 (hq_Icc X hX).2)
    have hdiv_le : m_min / m0 ≤ (∑ X ∈ S.powerset, p' X) / m0 :=
      div_le_div_of_nonneg_right hm_a m0_pos.le
    have hinc_lower :
        2 * (m_min / m0) * (∑ X ∈ S.powerset, p X * H (q X)) ≤
          2 * alpha0 * (shEnt (insert a S) (indUnionDist (insert a S) p') -
              shEnt S (indUnionDist S p)) +
          2 * beta0 * (shEnt (insert a S) C'.unionDist - shEnt S C.unionDist) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 2)) hHsum_nn
      linarith [hcomb_S, hlhs_eval]
    rw [hchain_p]
    linarith [hIH, hinc_lower]

/-! ### Main union-closed frequency theorem -/

/-- Every union-closed family `A ≠ {∅}` of finite subsets of `ℕ` contains an element
appearing in at least a `c0 = 1531/4000` fraction of its sets, conditional on the two
pointwise entropy inequalities `hR` and `hS`. -/
theorem exists_elem_freq_ge_c0
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      H (g0 x) * H (g0 y) ≤ H (r0 x y) ^ 2)
    (hS : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * H y + y * H x) / m0 ≤
        2 * alpha0 * H (x * y) + 2 * beta0 * Real.sqrt (H (g0 x) * H (g0 y)))
    (A : Finset (Finset ℕ)) (hA : A ≠ {∅})
    (huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i, c0 * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ) := by
  by_cases hA_empty : A = ∅
  · refine ⟨0, ?_⟩
    simp [hA_empty]
  by_cases hcard1 : A.card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨X₀, rfl⟩
    have hX₀_ne : X₀ ≠ ∅ := fun h => hA (by simp [h])
    rcases Finset.nonempty_iff_ne_empty.mpr hX₀_ne with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hfilt : ({X₀} : Finset (Finset ℕ)).filter (fun x => i ∈ x) = {X₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hi
    rw [hfilt]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    unfold c0
    norm_num
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hcard2 : 2 ≤ A.card := by
    have hpos : 0 < A.card := hA_ne.card_pos
    omega
  set U : Finset ℕ := A.biUnion id
  have hAU : A ⊆ U.powerset := by
    intro X hX
    rw [Finset.mem_powerset]
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩
  have hU_ne : U.Nonempty := by
    by_contra hU_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hU_empty
    have hsub : A ⊆ {∅} := by
      intro X hX
      rw [Finset.mem_singleton]
      have hXU : X ⊆ U := Finset.mem_powerset.mp (hAU hX)
      rw [hU_empty, Finset.subset_empty] at hXU
      exact hXU
    have hle : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  by_contra hcontra
  push Not at hcontra
  set p_unif : Finset ℕ → ℝ := fun X => if X ∈ A then (1 : ℝ) / (A.card : ℝ) else 0
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hp_nn : ∀ X ∈ U.powerset, 0 ≤ p_unif X := by
    intro X _
    dsimp only [p_unif]
    split_ifs <;> positivity
  have hp_sum : ∑ X ∈ U.powerset, p_unif X = 1 := by
    have hsub : ∑ X ∈ A, (1 : ℝ) / (A.card : ℝ) = ∑ X ∈ U.powerset, p_unif X := by
      rw [← Finset.sum_subset hAU]
      · refine Finset.sum_congr rfl fun X hX => by simp [p_unif, hX]
      · intro X _ hXA; simp [p_unif, hXA]
    rw [← hsub, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hp_supp : ∀ X ∈ U.powerset, X ∉ A → p_unif X = 0 := by
    intro X _ hXA
    simp [p_unif, hXA]
  have hgt_m0 : ∀ a ∈ U, m0 < ∑ X ∈ U.powerset with a ∉ X, p_unif X := by
    intro a _
    have hfilt_eq : ∑ X ∈ U.powerset with a ∉ X, p_unif X =
        ((A.filter (fun x => a ∉ x)).card : ℝ) / (A.card : ℝ) := by
      have hsub : A.filter (fun x => a ∉ x) ⊆ U.powerset.filter (fun x => a ∉ x) :=
        Finset.filter_subset_filter _ hAU
      have hsum_eq : ∑ X ∈ A.filter (fun x => a ∉ x), (1 : ℝ) / (A.card : ℝ) =
          ∑ X ∈ U.powerset with a ∉ X, p_unif X := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun X hX => by
            simp [p_unif, (Finset.mem_filter.mp hX).1]
        · intro X hX hXnot
          have hXA : X ∉ A := fun hXA => hXnot (Finset.mem_filter.mpr ⟨hXA, (Finset.mem_filter.mp hX).2⟩)
          simp [p_unif, hXA]
      rw [← hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hfilt_eq, lt_div_iff₀ hcard_pos]
    have hpart : (A.filter (fun x => a ∈ x)).card + (A.filter (fun x => a ∉ x)).card = A.card := by
      have hdisj : Disjoint (A.filter (fun x => a ∈ x)) (A.filter (fun x => a ∉ x)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hpartR : ((A.filter (fun x => a ∈ x)).card : ℝ) +
        ((A.filter (fun x => a ∉ x)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpart
    have ha_lt := hcontra a
    have hm0A : m0 * (A.card : ℝ) = (A.card : ℝ) - c0 * (A.card : ℝ) := by
      rw [m0_eq]; ring
    linarith
  set m_min : ℝ := U.inf' hU_ne (fun a => ∑ X ∈ U.powerset with a ∉ X, p_unif X)
  have hm_gt : m0 < m_min := (Finset.lt_inf'_iff hU_ne).mpr hgt_m0
  have hmargin : ∀ a ∈ U, m_min ≤ ∑ X ∈ U.powerset with a ∉ X, p_unif X :=
    fun a ha => Finset.inf'_le _ ha
  rcases exists_condIID_entropy_bound hR hS U p_unif hp_nn hp_sum m_min hmargin with ⟨C, hbound⟩
  -- Upper bound both union pushforward entropies via Gibbs' inequality
  have hind_le : shEnt U (indUnionDist U p_unif) ≤ Real.log (A.card : ℝ) := by
    let C_ind := CondIID.ind U p_unif hp_nn hp_sum
    have heq : indUnionDist U p_unif = C_ind.unionDist := by
      ext Z; exact (CondIID.ind_unionDist U p_unif hp_nn hp_sum Z).symm
    rw [heq]
    exact shEnt_le_log_card hAU hA_ne (fun Z _ => C_ind.unionDist_nonneg Z)
      C_ind.unionDist_sum (fun Z _ hZA => C_ind.unionDist_supp_uc huc hp_supp hZA)
  have hex5_le : shEnt U C.unionDist ≤ Real.log (A.card : ℝ) :=
    shEnt_le_log_card hAU hA_ne (fun Z _ => C.unionDist_nonneg Z)
      C.unionDist_sum (fun Z _ hZA => C.unionDist_supp_uc huc hp_supp hZA)
  have hupper : alpha0 * shEnt U (indUnionDist U p_unif) + beta0 * shEnt U C.unionDist ≤
      Real.log (A.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hind_le alpha0_pos.le
    have h2 := mul_le_mul_of_nonneg_left hex5_le beta0_pos.le
    have h3 : alpha0 * Real.log (A.card : ℝ) + beta0 * Real.log (A.card : ℝ) =
        Real.log (A.card : ℝ) := by
      rw [← add_mul, alpha0_add_beta0, one_mul]
    linarith
  have hsh_unif : shEnt U p_unif = Real.log (A.card : ℝ) := shEnt_unif hAU hA_ne
  have hlog_pos : 0 < Real.log (A.card : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard2
    linarith
  have hratio_gt : 1 < m_min / m0 := (one_lt_div m0_pos).mpr hm_gt
  have hstrict : Real.log (A.card : ℝ) < (m_min / m0) * Real.log (A.card : ℝ) := by
    nlinarith
  rw [hsh_unif] at hbound
  linarith

end Ws48
