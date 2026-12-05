/-
Copyright 2026 Mira Leung.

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

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proof of Improved Upper Bound for Erdős Problem 160

Constructs an explicit 7-coloring of $\mathbb{Z}/19\mathbb{Z}$ in which every nontrivial
4-term arithmetic progression uses at least 3 distinct colors, lifts it digitwise in base 19
via the 19-adic valuation of the common difference, and deduces
$h(n) \le 7 \cdot n^{\log 7 / \log 19} = o(n^{2/3})$ since $7^3 = 343 < 361 = 19^2$.
-/

@[expose] public section

section APDefs

variable {α : Type*} [AddCommMonoid α]

/-- A set `s` is an arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- A set `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end APDefs

namespace Erdos160

/--
Let $h(n)$ be the smallest $k$ such that $\{1,\ldots,n\}$ can be coloured with $k$ colours
so that every four-term arithmetic progression must contain at least three distinct colours.
-/
noncomputable def erdos_160.h (n : ℕ) : ℕ :=
    sInf {k | ∃ (colouring : Finset.Icc 1 n → Fin k), ∀ (progression : Set ℕ),
    (progression ⊆ Finset.Icc 1 n ∧ progression.IsAPOfLength 4) →
    3 ≤ (colouring '' {k | (k : ℕ) ∈ progression}).ncard}

/-- Concrete upper-bound witness $n^{\log 7 / \log 19} = o(n^{2/3})$. -/
noncomputable def erdos_160.better_upper.answer : ℕ → ℝ :=
  fun n => (n : ℝ) ^ (Real.log 7 / Real.log 19)

end Erdos160

namespace Erdos160.Internal

open Filter Real

/-- An explicit 7-coloring of $\mathbb{Z}/19\mathbb{Z}$ in which every nontrivial 4-term
arithmetic progression uses at least 3 distinct colors. Since $7^3 = 343 < 361 = 19^2$,
lifting this coloring digitwise in base 19 yields an $O(n^{\log 7 / \log 19}) = o(n^{2/3})$
upper bound on `erdos_160.h n`. -/
private def baseColor (x : Fin 19) : Fin 7 :=
  match x.val with
  | 0 => 6 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 2
  | 5 => 4 | 6 => 6 | 7 => 0 | 8 => 0 | 9 => 3
  | 10 => 1 | 11 => 5 | 12 => 0 | 13 => 1 | 14 => 4
  | 15 => 5 | 16 => 5 | 17 => 6 | _ => 4

private def hasThreeDistinct (c0 c1 c2 c3 : Fin 7) : Bool :=
  (c0 != c1 && c0 != c2 && c1 != c2) ||
  (c0 != c1 && c0 != c3 && c1 != c3) ||
  (c0 != c2 && c0 != c3 && c2 != c3) ||
  (c1 != c2 && c1 != c3 && c2 != c3)

private theorem baseColor_hasThreeDistinct :
    ∀ a d : Fin 19, d.val ≠ 0 →
      hasThreeDistinct
        (baseColor a)
        (baseColor ⟨(a.val + d.val) % 19, Nat.mod_lt _ (by omega)⟩)
        (baseColor ⟨(a.val + 2 * d.val) % 19, Nat.mod_lt _ (by omega)⟩)
        (baseColor ⟨(a.val + 3 * d.val) % 19, Nat.mod_lt _ (by omega)⟩) = true := by
  decide

private theorem ncard_ge_three_of_triple {α : Type*} {S : Set α} (hfin : S.Finite)
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.ncard := by
  have hsub : ({x, y, z} : Set α) ⊆ S := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hcard : ({x, y, z} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz])]
    rw [Set.ncard_insert_of_notMem (by simp [hyz])]
    simp
  simpa [hcard] using Set.ncard_le_ncard hsub hfin

private theorem ncard_ge_three_of_hasThreeDistinct {α : Type*} {S : Set α} (hfin : S.Finite)
    (proj : α → Fin 7) {x0 x1 x2 x3 : α}
    (hx0 : x0 ∈ S) (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hx3 : x3 ∈ S)
    (h : hasThreeDistinct (proj x0) (proj x1) (proj x2) (proj x3) = true) :
    3 ≤ S.ncard := by
  have ne_of_proj : ∀ {u v : α}, (proj u != proj v) = true → u ≠ v := by
    intro u v huv heq
    subst heq
    simp at huv
  simp only [hasThreeDistinct, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((⟨⟨h01, h02⟩, h12⟩ | ⟨⟨h01, h03⟩, h13⟩) | ⟨⟨h02, h03⟩, h23⟩) | ⟨⟨h12, h13⟩, h23⟩)
  · exact ncard_ge_three_of_triple hfin hx0 hx1 hx2
      (ne_of_proj h01) (ne_of_proj h02) (ne_of_proj h12)
  · exact ncard_ge_three_of_triple hfin hx0 hx1 hx3
      (ne_of_proj h01) (ne_of_proj h03) (ne_of_proj h13)
  · exact ncard_ge_three_of_triple hfin hx0 hx2 hx3
      (ne_of_proj h02) (ne_of_proj h03) (ne_of_proj h23)
  · exact ncard_ge_three_of_triple hfin hx1 hx2 hx3
      (ne_of_proj h12) (ne_of_proj h13) (ne_of_proj h23)

private theorem exists_pow_dvd_not_dvd (d : ℕ) (hd : 0 < d) :
    ∃ j : ℕ, 19 ^ j ∣ d ∧ ¬ (19 ^ (j + 1) ∣ d) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine ⟨padicValNat 19 d, pow_padicValNat_dvd, ?_⟩
  intro hdvd
  have hle := padicValNat_dvd_iff_le hd.ne' |>.mp hdvd
  omega

private theorem h_le_seven_pow {n L : ℕ} (hn : n < 19 ^ L) :
    erdos_160.h n ≤ 7 ^ L := by
  unfold erdos_160.h
  apply Nat.sInf_le
  let e : (Fin L → Fin 7) ≃ Fin (7 ^ L) :=
    Fintype.equivFinOfCardEq (by simp)
  let digitColor : ℕ → Fin L → Fin 7 :=
    fun x j => baseColor ⟨(x / 19 ^ j.val) % 19, Nat.mod_lt _ (by omega)⟩
  refine ⟨fun x => e (digitColor x.val), ?_⟩
  intro progression ⟨hsub, hap⟩
  obtain ⟨a, d, hcard, hEq⟩ := hap
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hprog_sub : progression ⊆ {a} := by
      intro x hx
      rw [hEq] at hx
      rcases hx with ⟨m, _, rfl⟩
      simp [hd_eq]
    have hle : ENat.card progression ≤ ENat.card ({a} : Set ℕ) :=
      ENat.card_le_card_of_injective (Set.inclusion_injective hprog_sub)
    have hsing : ENat.card ({a} : Set ℕ) = 1 := by simp
    rw [hcard, hsing] at hle
    exact absurd hle (by decide)
  have hmem : ∀ i : ℕ, i < 4 → a + i * d ∈ progression := by
    intro i hi
    rw [hEq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have hmem_Icc : ∀ i : ℕ, i < 4 → a + i * d ∈ Finset.Icc 1 n := by
    intro i hi
    exact hsub (hmem i hi)
  have hd_lt : d < 19 ^ L := by
    have h1 := (Finset.mem_Icc.mp (hmem_Icc 1 (by omega))).2
    omega
  obtain ⟨j, hj_dvd, hj_ndvd⟩ := exists_pow_dvd_not_dvd d hd_pos
  have hj_lt : j < L := by
    have hpow_le : 19 ^ j ≤ d := Nat.le_of_dvd hd_pos hj_dvd
    have hpow_lt : 19 ^ j < 19 ^ L := lt_of_le_of_lt hpow_le hd_lt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 19)).mp hpow_lt
  obtain ⟨d', hd_eq⟩ := hj_dvd
  have hd'_mod : d' % 19 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    apply hj_ndvd
    refine ⟨q, ?_⟩
    rw [hd_eq, hq, pow_succ]
    ring
  let x : Fin 4 → Finset.Icc 1 n := fun i => ⟨a + i.val * d, hmem_Icc i.val i.isLt⟩
  have hx_mem : ∀ i : Fin 4,
      e (digitColor (x i).val) ∈
        (fun y : Finset.Icc 1 n => e (digitColor y.val)) '' {k | (k : ℕ) ∈ progression} := by
    intro i
    exact ⟨x i, hmem i.val i.isLt, rfl⟩
  let a' : Fin 19 := ⟨(a / 19 ^ j) % 19, Nat.mod_lt _ (by omega)⟩
  let s : Fin 19 := ⟨d' % 19, Nat.mod_lt _ (by omega)⟩
  have hdigit : ∀ i : Fin 4,
      digitColor (x i).val ⟨j, hj_lt⟩ =
        baseColor ⟨(a'.val + i.val * s.val) % 19, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    dsimp [digitColor, x, a', s]
    congr 1
    apply Fin.ext
    dsimp
    have hdiv : (a + i.val * d) / 19 ^ j = a / 19 ^ j + i.val * d' := by
      have hpos : 0 < 19 ^ j := by positivity
      have hrew : a + i.val * d = a + 19 ^ j * (i.val * d') := by
        rw [hd_eq]; ring
      rw [hrew, Nat.add_mul_div_left _ _ hpos]
    rw [hdiv]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hthree := baseColor_hasThreeDistinct a' s hd'_mod
  have h0_fin : (⟨(a'.val + (0 : Fin 4).val * s.val) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) =
      a' := Fin.ext (by simp [Nat.mod_eq_of_lt a'.isLt])
  have h1_fin : (⟨(a'.val + (1 : Fin 4).val * s.val) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) =
      ⟨(a'.val + s.val) % 19, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp)
  have h2_fin : (⟨(a'.val + (2 : Fin 4).val * s.val) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) =
      ⟨(a'.val + 2 * s.val) % 19, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp)
  have h3_fin : (⟨(a'.val + (3 : Fin 4).val * s.val) % 19, Nat.mod_lt _ (by omega)⟩ : Fin 19) =
      ⟨(a'.val + 3 * s.val) % 19, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp)
  have hproj : hasThreeDistinct
      ((e.symm (e (digitColor (x 0).val))) ⟨j, hj_lt⟩)
      ((e.symm (e (digitColor (x 1).val))) ⟨j, hj_lt⟩)
      ((e.symm (e (digitColor (x 2).val))) ⟨j, hj_lt⟩)
      ((e.symm (e (digitColor (x 3).val))) ⟨j, hj_lt⟩) = true := by
    simp only [Equiv.symm_apply_apply]
    rw [hdigit 0, hdigit 1, hdigit 2, hdigit 3, h0_fin, h1_fin, h2_fin, h3_fin]
    exact hthree
  exact ncard_ge_three_of_hasThreeDistinct (Set.toFinite _)
    (fun c => (e.symm c) ⟨j, hj_lt⟩)
    (hx_mem 0) (hx_mem 1) (hx_mem 2) (hx_mem 3) hproj

private theorem seven_pow_eq_nineteen_pow_rpow (k : ℕ) :
    (7 : ℝ) ^ k = ((19 : ℝ) ^ k) ^ (Real.log 7 / Real.log 19) := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have h19 : (0 : ℝ) < 19 := by norm_num
  have hlog19 : Real.log 19 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (pow_pos h19 k), Real.log_pow]
  have hmul : (k : ℝ) * Real.log 19 * (Real.log 7 / Real.log 19) = (k : ℝ) * Real.log 7 := by
    field_simp [hlog19]
  rw [hmul, Real.exp_nat_mul, Real.exp_log h7]

private theorem h_le_seven_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    (erdos_160.h n : ℝ) ≤ 7 * (n : ℝ) ^ (Real.log 7 / Real.log 19) := by
  set k := Nat.log 19 n
  have hlt : n < 19 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : 19 ^ k ≤ n := Nat.pow_log_le_self 19 (by omega)
  have hh : erdos_160.h n ≤ 7 ^ (k + 1) := h_le_seven_pow hlt
  have hcast : (erdos_160.h n : ℝ) ≤ (7 : ℝ) ^ (k + 1) := by exact_mod_cast hh
  have hexp_nonneg : 0 ≤ Real.log 7 / Real.log 19 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hpow_le_n : ((19 : ℝ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hle
  have hrpow : ((19 : ℝ) ^ k) ^ (Real.log 7 / Real.log 19) ≤
      (n : ℝ) ^ (Real.log 7 / Real.log 19) :=
    Real.rpow_le_rpow (by positivity) hpow_le_n hexp_nonneg
  calc
    (erdos_160.h n : ℝ) ≤ (7 : ℝ) ^ (k + 1) := hcast
    _ = 7 * (7 : ℝ) ^ k := by rw [pow_succ']
    _ = 7 * ((19 : ℝ) ^ k) ^ (Real.log 7 / Real.log 19) := by
      rw [seven_pow_eq_nineteen_pow_rpow]
    _ ≤ 7 * (n : ℝ) ^ (Real.log 7 / Real.log 19) := by linarith

private theorem log7_div_log19_lt_two_thirds :
    Real.log 7 / Real.log 19 < (2 : ℝ) / 3 := by
  have hlog19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog19 (by norm_num : (0 : ℝ) < 3)]
  have h1 : Real.log 7 * 3 = Real.log ((7 : ℝ) ^ 3) := by
    rw [Real.log_pow]; ring
  have h2 : 2 * Real.log 19 = Real.log ((19 : ℝ) ^ 2) := by
    rw [Real.log_pow]; ring
  rw [h1, h2]
  exact Real.log_lt_log (by positivity) (by norm_num)

theorem h_isBigO_answer :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (Real.log 7 / Real.log 19) := by
  refine Asymptotics.IsBigO.of_bound 7 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnonneg_h : 0 ≤ (erdos_160.h n : ℝ) := Nat.cast_nonneg _
  have hnonneg_r : 0 ≤ (n : ℝ) ^ (Real.log 7 / Real.log 19) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg hnonneg_h, Real.norm_of_nonneg hnonneg_r]
  exact h_le_seven_mul_rpow hn

theorem answer_isLittleO_two_thirds :
    (fun n : ℕ => (n : ℝ) ^ (Real.log 7 / Real.log 19)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hpos_diff : 0 < (2 : ℝ) / 3 - Real.log 7 / Real.log 19 :=
      sub_pos.mpr log7_div_log19_lt_two_thirds
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((2 : ℝ) / 3 - Real.log 7 / Real.log 19)))
        atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hpos_diff).comp tendsto_natCast_atTop_atTop
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [neg_sub, Real.rpow_sub hpos]
  · filter_upwards [eventually_ge_atTop 1] with n hn hzero
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact absurd hzero (ne_of_gt (Real.rpow_pos_of_pos hpos _))

end Erdos160.Internal
