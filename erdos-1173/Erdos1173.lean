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

public import Mathlib

@[expose] public section

namespace Cardinal

/-- The **Generalized Continuum Hypothesis**: for every ordinal `o`,
$2^{\aleph_o} = \aleph_{o+1}$. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

end

/-!
# Erdős Problem 1173

*Reference:* [erdosproblems.com/1173](https://www.erdosproblems.com/1173)
-/

section Erdos1173Helpers


open Cardinal Ordinal

open scoped Cardinal Ordinal

namespace Erdos1173Private

private abbrev ω₀ : Ordinal.{0} := ω

private abbrev M : Type := (ω_ ω₀).ToType

private abbrev X : Type := ℕ → M

private lemma mk_M : #M = ℵ_ ω₀ := by
  rw [mk_toType, Ordinal.card_omega]

private lemma mk_omega_succ : #(ω_ (ω₀ + 1)).ToType = ℵ_ (ω₀ + 1) := by
  rw [mk_toType, Ordinal.card_omega]

private instance : Nonempty M :=
  Cardinal.mk_ne_zero_iff.mp (by
    rw [mk_M]
    exact (Cardinal.aleph_pos ω₀).ne')

private lemma aleph_nat_lt_aleph_omega (n : ℕ) : ℵ_ (n : Ordinal) < ℵ_ ω₀ :=
  Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

private lemma exists_lt_omega_nat_ord {o : Ordinal} (ho : o < ω_ ω₀) :
    ∃ n : ℕ, o < ω_ (n : Ordinal) := by
  have hlim : ω_ ω₀ = ⨆ a : Set.Iio ω₀, ω_ a.1 :=
    Ordinal.isNormal_omega.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0
  rw [hlim] at ho
  obtain ⟨⟨a, ha⟩, hoa⟩ := Ordinal.lt_iSup_iff.mp ho
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  exact ⟨n, hoa⟩

private lemma exists_lt_omega_nat (m : M) :
    ∃ n : ℕ, (Ordinal.ToType.toOrd m : Ordinal) < ω_ (n : Ordinal) :=
  exists_lt_omega_nat_ord (Ordinal.ToType.toOrd m).2

private noncomputable def depth (m : M) : ℕ :=
  Nat.find (exists_lt_omega_nat m)

private lemma depth_spec (m : M) :
    (Ordinal.ToType.toOrd m : Ordinal) < ω_ ((depth m : ℕ) : Ordinal) :=
  Nat.find_spec (exists_lt_omega_nat m)

private lemma card_depth_lt (N : ℕ) :
    #{m : M | depth m < N} ≤ ℵ_ (N : Ordinal) := by
  have hinj : {m : M | depth m < N} ↪ (ω_ (N : Ordinal)).ToType :=
    { toFun := fun m => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd m.1 : Ordinal),
        (depth_spec m.1).trans (Ordinal.omega_lt_omega.mpr (Nat.cast_lt.mpr m.2))⟩
      inj' := fun a b hab => by
        apply Subtype.ext
        have h1 : (Ordinal.ToType.toOrd a.1 : Ordinal) = (Ordinal.ToType.toOrd b.1 : Ordinal) := by
          have h := congrArg (fun x => (Ordinal.ToType.mk.symm x : Ordinal)) hab
          dsimp only at h
          rw [Ordinal.ToType.mk.symm_apply_apply, Ordinal.ToType.mk.symm_apply_apply] at h
          exact h
        exact Ordinal.ToType.mk.symm.injective (Subtype.ext h1) }
  calc #{m : M | depth m < N}
      ≤ #((ω_ (N : Ordinal)).ToType) := Cardinal.mk_le_of_injective hinj.injective
    _ = ℵ_ (N : Ordinal) := by rw [mk_toType, Ordinal.card_omega]

private lemma aleph_omega_lt_card_X : ℵ_ ω₀ < #X := by
  by_contra! hle
  rw [← mk_M] at hle
  have hXne : Nonempty X := ⟨fun _ => Classical.arbitrary M⟩
  have hle' : Cardinal.lift.{0, 0} #X ≤ Cardinal.lift.{0, 0} #M := by
    simpa only [Cardinal.lift_id] using hle
  obtain ⟨f⟩ := Cardinal.lift_mk_le.mp hle'
  let g : M → X := Function.invFun f
  have hg : Function.Surjective g :=
    (Function.leftInverse_invFun f.injective).surjective
  have havoid : ∀ n : ℕ, ∃ y : M,
      ∀ m : M, (Ordinal.ToType.toOrd m).1 < ω_ (n : Ordinal) → g m n ≠ y := by
    intro n
    let S : Set M := Set.range fun i : (ω_ (n : Ordinal)).ToType =>
      g (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd i).1,
        Set.mem_Iio.mpr ((Ordinal.ToType.toOrd i).2.trans
          (Ordinal.omega_lt_omega.mpr (Ordinal.natCast_lt_omega0 n)))⟩) n
    have hS : #S < #M := by
      calc #S ≤ #((ω_ (n : Ordinal)).ToType) := Cardinal.mk_range_le
        _ = ℵ_ (n : Ordinal) := by rw [mk_toType, Ordinal.card_omega]
        _ < ℵ_ ω₀ := aleph_nat_lt_aleph_omega n
        _ = #M := mk_M.symm
    have hne : S ≠ Set.univ := by
      intro h
      rw [h, Cardinal.mk_univ] at hS
      exact lt_irrefl _ hS
    have ⟨y, hy⟩ : ∃ y : M, y ∉ S := by
      by_contra! h
      apply hne
      ext x
      simp [h x]
    refine ⟨y, fun m hm hgm => hy ?_⟩
    let i : (ω_ (n : Ordinal)).ToType := Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd m).1, hm⟩
    refine ⟨i, ?_⟩
    have hi : (Ordinal.ToType.toOrd i).1 = (Ordinal.ToType.toOrd m).1 :=
      congrArg Subtype.val
        (Ordinal.ToType.mk.symm_apply_apply ⟨(Ordinal.ToType.toOrd m).1, hm⟩)
    have hm' : Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd i).1,
        Set.mem_Iio.mpr ((Ordinal.ToType.toOrd i).2.trans
          (Ordinal.omega_lt_omega.mpr (Ordinal.natCast_lt_omega0 n)))⟩ = m := by
      have hsub : (⟨(Ordinal.ToType.toOrd i).1,
          Set.mem_Iio.mpr ((Ordinal.ToType.toOrd i).2.trans
            (Ordinal.omega_lt_omega.mpr (Ordinal.natCast_lt_omega0 n)))⟩ :
          Set.Iio (ω_ ω₀)) = Ordinal.ToType.toOrd m :=
        Subtype.ext hi
      rw [hsub]
      exact Ordinal.ToType.mk.apply_symm_apply m
    dsimp only
    rw [hm', hgm]
  choose z hz using havoid
  obtain ⟨m, hm⟩ := hg z
  obtain ⟨n, hn⟩ := exists_lt_omega_nat m
  exact hz n m hn (congrFun hm n)

private lemma card_X_le (hGCH : GCH) : #X ≤ ℵ_ (ω₀ + 1) := by
  have h1 : #X = (ℵ_ ω₀) ^ ℵ₀ := by
    simp [X]
  have h2 : (ℵ_ ω₀) ^ ℵ₀ ≤ (2 ^ ℵ_ ω₀) ^ ℵ₀ :=
    Cardinal.power_le_power_right (Cardinal.cantor (ℵ_ ω₀)).le
  have h3 : (2 ^ ℵ_ ω₀) ^ ℵ₀ = (2 : Cardinal.{0}) ^ ℵ_ ω₀ := by
    rw [← Cardinal.power_mul,
      Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph ω₀) (Cardinal.aleph0_le_aleph ω₀)
        Cardinal.aleph0_ne_zero]
  have h4 : (2 : Cardinal.{0}) ^ ℵ_ ω₀ = ℵ_ (ω₀ + 1) := by
    simpa [Order.succ_eq_add_one] using hGCH ω₀
  calc #X = (ℵ_ ω₀) ^ ℵ₀ := h1
    _ ≤ (2 ^ ℵ_ ω₀) ^ ℵ₀ := h2
    _ = 2 ^ ℵ_ ω₀ := h3
    _ = ℵ_ (ω₀ + 1) := h4

private lemma card_X_eq (hGCH : GCH) : #X = ℵ_ (ω₀ + 1) := by
  apply le_antisymm (card_X_le hGCH)
  have hsucc : Order.succ (ℵ_ ω₀) ≤ #X := Order.succ_le_of_lt aleph_omega_lt_card_X
  simpa [Cardinal.succ_aleph, Order.succ_eq_add_one] using hsucc

private lemma surj_small_subsets (hGCH : GCH) :
    ∃ enum : (ω_ (ω₀ + 1)).ToType → Set X,
      ∀ A : Set X, #A ≤ ℵ_ ω₀ → ∃ ξ, enum ξ = A := by
  have hXne : Nonempty X := ⟨fun _ => Classical.arbitrary M⟩
  have hopt_ne : Nonempty (M → Option X) := ⟨fun _ => none⟩
  have hcard_opt : #(M → Option X) ≤ #((ω_ (ω₀ + 1)).ToType) := by
    have hX1 : #(Option X) = ℵ_ (ω₀ + 1) := by
      rw [Cardinal.mk_option, card_X_eq hGCH,
        Cardinal.add_one_eq (Cardinal.aleph0_le_aleph (ω₀ + 1))]
    have hle : (ℵ_ (ω₀ + 1)) ^ (ℵ_ ω₀) ≤ (2 : Cardinal.{0}) ^ ℵ_ ω₀ := by
      have hgch : (ℵ_ (ω₀ + 1) : Cardinal.{0}) = 2 ^ ℵ_ ω₀ := by
        simpa [Order.succ_eq_add_one] using (hGCH ω₀).symm
      rw [hgch, ← Cardinal.power_mul,
        Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph ω₀)]
    calc #(M → Option X) = (#(Option X)) ^ #M := by simp
      _ = (ℵ_ (ω₀ + 1)) ^ ℵ_ ω₀ := by rw [hX1, mk_M]
      _ ≤ 2 ^ ℵ_ ω₀ := hle
      _ = ℵ_ (ω₀ + 1) := by simpa [Order.succ_eq_add_one] using hGCH ω₀
      _ = #((ω_ (ω₀ + 1)).ToType) := mk_omega_succ.symm
  have hcard_opt' : Cardinal.lift.{0, 0} #(M → Option X) ≤
      Cardinal.lift.{0, 0} #((ω_ (ω₀ + 1)).ToType) := by
    simpa only [Cardinal.lift_id] using hcard_opt
  obtain ⟨f⟩ := Cardinal.lift_mk_le.mp hcard_opt'
  let s : (ω_ (ω₀ + 1)).ToType → (M → Option X) := Function.invFun f
  have hs : Function.Surjective s :=
    (Function.leftInverse_invFun f.injective).surjective
  refine ⟨fun ξ => {x : X | ∃ m : M, s ξ m = some x}, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · obtain ⟨ξ, hξ⟩ := hs (fun _ => none)
    refine ⟨ξ, ?_⟩
    ext x
    simp [hξ]
  · have hA' : Cardinal.lift.{0, 0} #A ≤ Cardinal.lift.{0, 0} #M := by
      simpa only [Cardinal.lift_id, mk_M] using hA
    have : Nonempty A := hAne.to_subtype
    obtain ⟨fA⟩ := Cardinal.lift_mk_le.mp hA'
    let g : M → A := Function.invFun fA
    have hg : Function.Surjective g :=
      (Function.leftInverse_invFun fA.injective).surjective
    obtain ⟨ξ, hξ⟩ := hs (fun m => some (g m).1)
    refine ⟨ξ, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, hξ, Option.some.injEq]
    constructor
    · rintro ⟨m, rfl⟩
      exact (g m).2
    · intro hx
      obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
      exact ⟨m, congrArg Subtype.val hm⟩

private lemma card_lt_le_aleph_omega (α : (ω_ (ω₀ + 1)).ToType) :
    #{ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} ≤ ℵ_ ω₀ := by
  have heq : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} ≃
      ((Ordinal.ToType.toOrd α : Ordinal)).ToType :=
    { toFun := fun ξ => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ.1 : Ordinal),
        Ordinal.ToType.mk.symm.lt_iff_lt.mpr ξ.2⟩
      invFun := fun o => ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd o : Ordinal),
        (Set.mem_Iio.mp (Ordinal.ToType.toOrd o).2).trans
          (Set.mem_Iio.mp (Ordinal.ToType.toOrd α).2)⟩,
        by
          have hlt : Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd o : Ordinal),
              (Set.mem_Iio.mp (Ordinal.ToType.toOrd o).2).trans
                (Set.mem_Iio.mp (Ordinal.ToType.toOrd α).2)⟩ <
              Ordinal.ToType.mk (Ordinal.ToType.toOrd α) :=
            Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.ToType.toOrd o).2
          rwa [Ordinal.ToType.mk.apply_symm_apply] at hlt⟩
      left_inv := fun ξ => by
        apply Subtype.ext
        let o : (Ordinal.ToType.toOrd α : Ordinal).ToType :=
          Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ.1).1,
            Ordinal.ToType.mk.symm.lt_iff_lt.mpr ξ.2⟩
        have h1 : (Ordinal.ToType.toOrd o).1 = (Ordinal.ToType.toOrd ξ.1).1 :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
        have hsub : (⟨(Ordinal.ToType.toOrd o).1,
            Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd o).2).trans
              (Set.mem_Iio.mp (Ordinal.ToType.toOrd α).2))⟩ : Set.Iio (ω_ (ω₀ + 1))) =
            Ordinal.ToType.toOrd ξ.1 :=
          Subtype.ext h1
        dsimp only
        change Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd o).1, _⟩ = ξ.1
        rw [hsub]
        exact Ordinal.ToType.mk.apply_symm_apply ξ.1
      right_inv := fun o => by
        let ξ : (ω_ (ω₀ + 1)).ToType :=
          Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd o).1,
            Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd o).2).trans
              (Set.mem_Iio.mp (Ordinal.ToType.toOrd α).2))⟩
        have h1 : (Ordinal.ToType.toOrd ξ).1 = (Ordinal.ToType.toOrd o).1 :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
        have hsub : (⟨(Ordinal.ToType.toOrd ξ).1,
            Set.mem_Iio.mpr (h1 ▸ (Ordinal.ToType.toOrd o).2)⟩ :
            Set.Iio (Ordinal.ToType.toOrd α : Ordinal)) = Ordinal.ToType.toOrd o :=
          Subtype.ext h1
        dsimp only
        change Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ).1, _⟩ = o
        rw [hsub]
        exact Ordinal.ToType.mk.apply_symm_apply o }
  have hlt : ((Ordinal.ToType.toOrd α : Ordinal)).card < ℵ_ (ω₀ + 1) := by
    rw [← Ordinal.card_omega (ω₀ + 1)]
    exact (Ordinal.isInitial_omega (ω₀ + 1)).card_lt_card.mpr
      (Ordinal.ToType.toOrd α).2
  rw [Cardinal.mk_congr heq, Cardinal.mk_toType, ← Order.lt_succ_iff, Cardinal.succ_aleph]
  exact hlt

private lemma sigma_fin_card_le :
    #(Σ n : ℕ, Fin n → M) ≤ ℵ_ ω₀ := by
  let eqv : (Σ n : ℕ, Fin n → M) ≃ List M :=
    { toFun := fun ⟨_, f⟩ => List.ofFn f
      invFun := fun l => ⟨l.length, fun i => l[i]⟩
      left_inv := fun ⟨n, f⟩ => by
        refine Sigma.ext (List.length_ofFn) ?_
        rw [Fin.heq_fun_iff (List.length_ofFn)]
        intro i
        simp
      right_inv := fun l => by simp }
  rw [Cardinal.mk_congr eqv, Cardinal.mk_list_eq_max_mk_aleph0, mk_M]
  exact max_le le_rfl (Cardinal.aleph0_le_aleph ω₀)

private def inClosure (A : Set X) (x : X) : Prop :=
  ∀ n : ℕ, ∃ y ∈ A, y ≠ x ∧ ∀ i < n, y i = x i

private def cyl (n : ℕ) (x : X) : Set X :=
  {y | ∀ i < n, y i = x i}

private lemma cyl_mono {m n : ℕ} (hmn : m ≤ n) (x : X) :
    cyl n x ⊆ cyl m x := by
  intro y hy i hi
  exact hy i (lt_of_lt_of_le hi hmn)

private lemma cyl_disjoint_of_ne {x y : X} (hxy : x ≠ y) :
    ∃ N : ℕ, Disjoint (cyl N x) (cyl N y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨i + 1, Set.disjoint_left.mpr ?_⟩
  intro z hzx hzy
  exact hi ((hzx i (Nat.lt_succ_self i)).symm.trans (hzy i (Nat.lt_succ_self i)))

private def IsFreeSetOnX (F : X → Set X) (H : Set X) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → y ∉ F x

section Construction

variable
  (e : (ω_ (ω₀ + 1)).ToType ≃ X)
  (enum : (ω_ (ω₀ + 1)).ToType → Set X)
  (hα : ∀ α : (ω_ (ω₀ + 1)).ToType,
    {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} ↪ M)

private noncomputable def choosePt (α ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
    (hcl : inClosure (enum ξ) (e α)) : X :=
  Classical.choose (hcl (depth (hα α ⟨ξ, hξ⟩)))

private lemma choosePt_mem_enum (α ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
    (hcl : inClosure (enum ξ) (e α)) :
    choosePt e enum hα α ξ hξ hcl ∈ enum ξ :=
  (Classical.choose_spec (hcl (depth (hα α ⟨ξ, hξ⟩)))).1

private lemma choosePt_ne (α ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
    (hcl : inClosure (enum ξ) (e α)) :
    choosePt e enum hα α ξ hξ hcl ≠ e α :=
  (Classical.choose_spec (hcl (depth (hα α ⟨ξ, hξ⟩)))).2.1

private lemma choosePt_mem_cyl (α ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
    (hcl : inClosure (enum ξ) (e α)) :
    choosePt e enum hα α ξ hξ hcl ∈ cyl (depth (hα α ⟨ξ, hξ⟩)) (e α) :=
  (Classical.choose_spec (hcl (depth (hα α ⟨ξ, hξ⟩)))).2.2

private noncomputable def F (x : X) : Set X :=
  let α := e.symm x
  {y | ∃ (ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
    (hcl : inClosure (enum ξ) (e α)),
    y = choosePt e enum hα α ξ hξ hcl}

private lemma F_self_avoiding (x : X) : x ∉ F e enum hα x := by
  rintro ⟨ξ, hξ, hcl, hx⟩
  have hne := choosePt_ne e enum hα (e.symm x) ξ hξ hcl
  rw [e.apply_symm_apply] at hne
  exact hne hx.symm

private lemma F_card_le (x : X) : #(F e enum hα x) ≤ ℵ_ ω₀ := by
  let α := e.symm x
  let g : {p : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} //
      inClosure (enum p.1) (e α)} → F e enum hα x :=
    fun p => ⟨choosePt e enum hα α p.1.1 p.1.2 p.2,
      ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨y, ξ, hξ, hcl, rfl⟩
    exact ⟨⟨⟨ξ, hξ⟩, hcl⟩, rfl⟩
  calc #(F e enum hα x)
      ≤ #{p : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} //
          inClosure (enum p.1) (e α)} := Cardinal.mk_le_of_surjective hg
    _ ≤ #{ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} :=
        Cardinal.mk_subtype_le _
    _ ≤ #M := Cardinal.mk_le_of_injective (hα α).injective
    _ = ℵ_ ω₀ := mk_M

private lemma F_diff_cyl_card_lt (x : X) (N : ℕ) :
    #((F e enum hα x \ cyl N x : Set X)) < ℵ_ ω₀ := by
  let α := e.symm x
  let T : Set X :=
    {y | ∃ (ξ : (ω_ (ω₀ + 1)).ToType) (hξ : ξ < α)
      (hcl : inClosure (enum ξ) (e α)),
      depth (hα α ⟨ξ, hξ⟩) < N ∧ y = choosePt e enum hα α ξ hξ hcl}
  have hsub : F e enum hα x \ cyl N x ⊆ T := by
    rintro y ⟨⟨ξ, hξ, hcl, rfl⟩, hncyl⟩
    refine ⟨ξ, hξ, hcl, ?_, rfl⟩
    by_contra hge
    have hle : N ≤ depth (hα α ⟨ξ, hξ⟩) := Nat.le_of_not_lt hge
    have hmem := choosePt_mem_cyl e enum hα α ξ hξ hcl
    rw [e.apply_symm_apply] at hmem
    exact hncyl (cyl_mono hle x hmem)
  let g : {p : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} //
      inClosure (enum p.1) (e α) ∧ depth (hα α p) < N} → T :=
    fun p => ⟨choosePt e enum hα α p.1.1 p.1.2 p.2.1,
      ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨y, ξ, hξ, hcl, hd, rfl⟩
    exact ⟨⟨⟨ξ, hξ⟩, hcl, hd⟩, rfl⟩
  let inj : {p : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} //
      inClosure (enum p.1) (e α) ∧ depth (hα α p) < N} →
      {m : M // depth m < N} :=
    fun p => ⟨hα α p.1, p.2.2⟩
  have hinj : Function.Injective inj := by
    intro p q hpq
    exact Subtype.ext ((hα α).injective (congrArg Subtype.val hpq))
  calc #((F e enum hα x \ cyl N x : Set X))
      ≤ #T := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #{p : {ξ : (ω_ (ω₀ + 1)).ToType // ξ < α} //
          inClosure (enum p.1) (e α) ∧ depth (hα α p) < N} :=
        Cardinal.mk_le_of_surjective hg
    _ ≤ #{m : M // depth m < N} :=
        Cardinal.mk_le_of_injective hinj
    _ ≤ ℵ_ (N : Ordinal) := card_depth_lt N
    _ < ℵ_ ω₀ := aleph_nat_lt_aleph_omega N

private lemma F_inter_card_lt {x y : X} (hxy : x ≠ y) :
    #((F e enum hα x ∩ F e enum hα y : Set X)) < ℵ_ ω₀ := by
  obtain ⟨N, hdisj⟩ := cyl_disjoint_of_ne hxy
  have hsub : F e enum hα x ∩ F e enum hα y ⊆
      (F e enum hα x \ cyl N x) ∪ (F e enum hα y \ cyl N y) := by
    intro z ⟨hzx, hzy⟩
    by_cases hcx : z ∈ cyl N x
    · right
      exact ⟨hzy, fun hcy => Set.disjoint_left.mp hdisj hcx hcy⟩
    · left
      exact ⟨hzx, hcx⟩
  have h1 := F_diff_cyl_card_lt e enum hα x N
  have h2 := F_diff_cyl_card_lt e enum hα y N
  calc #((F e enum hα x ∩ F e enum hα y : Set X))
      ≤ #(((F e enum hα x \ cyl N x) ∪
          (F e enum hα y \ cyl N y) : Set X)) :=
        Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #((F e enum hα x \ cyl N x : Set X)) +
          #((F e enum hα y \ cyl N y : Set X)) :=
        Cardinal.mk_union_le _ _
    _ < ℵ_ ω₀ := Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph ω₀) h1 h2

private lemma F_no_large_free_set
    (henum : ∀ A : Set X, #A ≤ ℵ_ ω₀ → ∃ ξ : (ω_ (ω₀ + 1)).ToType, enum ξ = A)
    {H : Set X} (hH : #H = ℵ_ (ω₀ + 1)) :
    ¬ IsFreeSetOnX (F e enum hα) H := by
  intro hfree
  let B (p : Σ n : ℕ, Fin n → M) : Set X :=
    {y | ∀ i : Fin p.1, y i = p.2 i}
  let S : Set (Σ n : ℕ, Fin n → M) :=
    {p | (B p ∩ H).Nonempty}
  let rep (p : S) : X := Classical.choose p.2
  have hrep_mem_B : ∀ p : S, rep p ∈ B p.1 :=
    fun p => (Classical.choose_spec p.2).1
  have hrep_mem_H : ∀ p : S, rep p ∈ H :=
    fun p => (Classical.choose_spec p.2).2
  let D : Set X := Set.range rep
  have hDH : D ⊆ H := by
    rintro _ ⟨p, rfl⟩
    exact hrep_mem_H p
  have hD_card : #D ≤ ℵ_ ω₀ := by
    calc #D ≤ #S := Cardinal.mk_range_le
      _ ≤ #(Σ n : ℕ, Fin n → M) := Cardinal.mk_subtype_le _
      _ ≤ ℵ_ ω₀ := sigma_fin_card_le
  obtain ⟨ξ, hξ_eq⟩ := henum D hD_card
  let Bad : Set X := D ∪ {x | ∃ α ≤ ξ, x = e α}
  have hIic_card : #{α : (ω_ (ω₀ + 1)).ToType | α ≤ ξ} ≤ ℵ_ ω₀ := by
    have hsub : ({α : (ω_ (ω₀ + 1)).ToType | α ≤ ξ} : Set _) ⊆
        insert ξ {α : (ω_ (ω₀ + 1)).ToType | α < ξ} := by
      intro α hαle
      rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hαle) with hlt | rfl
      · exact Or.inr hlt
      · exact Or.inl rfl
    have hlt_card : #{α : (ω_ (ω₀ + 1)).ToType | α < ξ} ≤ ℵ_ ω₀ := by
      calc #{α : (ω_ (ω₀ + 1)).ToType | α < ξ}
          ≤ #M := Cardinal.mk_le_of_injective (hα ξ).injective
        _ = ℵ_ ω₀ := mk_M
    calc #{α : (ω_ (ω₀ + 1)).ToType | α ≤ ξ}
        ≤ #(insert ξ {α : (ω_ (ω₀ + 1)).ToType | α < ξ} : Set _) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #{α : (ω_ (ω₀ + 1)).ToType | α < ξ} + 1 := Cardinal.mk_insert_le
      _ ≤ ℵ_ ω₀ + 1 := by gcongr
      _ = ℵ_ ω₀ := Cardinal.add_one_eq (Cardinal.aleph0_le_aleph ω₀)
  have hseg_card : #{x : X | ∃ α ≤ ξ, x = e α} ≤ ℵ_ ω₀ := by
    let g : {α : (ω_ (ω₀ + 1)).ToType | α ≤ ξ} →
        {x : X | ∃ α ≤ ξ, x = e α} :=
      fun α => ⟨e α.1, ⟨α.1, α.2, rfl⟩⟩
    have hg : Function.Surjective g := by
      rintro ⟨x, α, hαle, rfl⟩
      exact ⟨⟨α, hαle⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective hg).trans hIic_card
  have hBad_card : #Bad < ℵ_ (ω₀ + 1) := by
    have hle : #Bad ≤ ℵ_ ω₀ := by
      calc #Bad ≤ #D + #{x : X | ∃ α ≤ ξ, x = e α} :=
            Cardinal.mk_union_le _ _
        _ ≤ ℵ_ ω₀ + ℵ_ ω₀ := add_le_add hD_card hseg_card
        _ = ℵ_ ω₀ := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph ω₀)
    exact hle.trans_lt (Cardinal.aleph_lt_aleph.mpr (Order.lt_succ ω₀))
  have hnot_sub : ¬ (H ⊆ Bad) := by
    intro hsub
    have hle := Cardinal.mk_le_mk_of_subset hsub
    rw [hH] at hle
    exact hBad_card.not_ge hle
  obtain ⟨x, hxH, hxBad⟩ := Set.not_subset.mp hnot_sub
  have hxD : x ∉ D := fun h => hxBad (Or.inl h)
  let α := e.symm x
  have hξlt : ξ < α := by
    by_contra hle
    have hle' : α ≤ ξ := le_of_not_gt hle
    exact hxBad (Or.inr ⟨α, hle', (e.apply_symm_apply x).symm⟩)
  have hcl : inClosure (enum ξ) (e α) := by
    rw [hξ_eq, e.apply_symm_apply]
    intro n
    let p : Σ m : ℕ, Fin m → M := ⟨n, fun i => x i⟩
    have hpS : p ∈ S := ⟨x, ⟨fun _ => rfl, hxH⟩⟩
    refine ⟨rep ⟨p, hpS⟩, ⟨⟨p, hpS⟩, rfl⟩, ?_, ?_⟩
    · intro hEq
      exact hxD (hEq ▸ ⟨⟨p, hpS⟩, rfl⟩)
    · intro i hi
      exact hrep_mem_B ⟨p, hpS⟩ ⟨i, hi⟩
  let y := choosePt e enum hα α ξ hξlt hcl
  have hyF : y ∈ F e enum hα x :=
    ⟨ξ, hξlt, hcl, rfl⟩
  have hyH : y ∈ H := by
    have hymem := choosePt_mem_enum e enum hα α ξ hξlt hcl
    rw [hξ_eq] at hymem
    exact hDH hymem
  have hyne : y ≠ x := by
    have hne := choosePt_ne e enum hα α ξ hξlt hcl
    rw [e.apply_symm_apply] at hne
    exact hne
  exact hfree x hxH y hyH hyne.symm hyF

private noncomputable def f (α : (ω_ (ω₀ + 1)).ToType) : Set (ω_ (ω₀ + 1)).ToType :=
  e.symm '' F e enum hα (e α)

private lemma mem_f_iff (α β : (ω_ (ω₀ + 1)).ToType) :
    β ∈ f e enum hα α ↔ e β ∈ F e enum hα (e α) := by
  simp [f]

private lemma f_self_avoiding (α : (ω_ (ω₀ + 1)).ToType) :
    α ∉ f e enum hα α := by
  rw [mem_f_iff]
  exact F_self_avoiding e enum hα (e α)

private lemma f_card_le (α : (ω_ (ω₀ + 1)).ToType) :
    #(f e enum hα α) ≤ ℵ_ ω₀ := by
  rw [f, Cardinal.mk_image_eq e.symm.injective]
  exact F_card_le e enum hα (e α)

private lemma f_inter_card_lt {α β : (ω_ (ω₀ + 1)).ToType} (hne : α ≠ β) :
    #((f e enum hα α ∩ f e enum hα β : Set (ω_ (ω₀ + 1)).ToType)) < ℵ_ ω₀ := by
  have hinter : f e enum hα α ∩ f e enum hα β =
      e.symm '' (F e enum hα (e α) ∩ F e enum hα (e β)) := by
    ext γ
    simp [f]
  rw [hinter, Cardinal.mk_image_eq e.symm.injective]
  exact F_inter_card_lt e enum hα (e.injective.ne hne)

private lemma f_no_large_free_set
    (henum : ∀ A : Set X, #A ≤ ℵ_ ω₀ → ∃ ξ : (ω_ (ω₀ + 1)).ToType, enum ξ = A)
    {Y : Set (ω_ (ω₀ + 1)).ToType}
    (hYfree : ∀ α ∈ Y, ∀ β ∈ Y, α ≠ β → β ∉ f e enum hα α)
    (hYcard : #Y = ℵ_ (ω₀ + 1)) : False := by
  let H : Set X := e '' Y
  have hHcard : #H = ℵ_ (ω₀ + 1) := by
    rw [Cardinal.mk_image_eq e.injective, hYcard]
  have hHfree : IsFreeSetOnX (F e enum hα) H := by
    rintro x ⟨α, hαY, rfl⟩ y ⟨β, hβY, rfl⟩ hne hyF
    rw [← mem_f_iff e enum hα] at hyF
    exact hYfree α hαY β hβY (fun h => hne (congrArg e h)) hyF
  exact F_no_large_free_set e enum hα henum hHcard hHfree

end Construction

end Erdos1173Private

end Erdos1173Helpers

@[expose] public section

open Cardinal Ordinal

open scoped Cardinal Ordinal

namespace Erdos1173

/-- The **set mapping condition** for `f : ω_{ω+1} → 𝒫(ω_{ω+1})`:
self-avoidance (`α ∉ f α`), image bound (`#(f α) ≤ ℵ_ω`), and almost-disjoint
images (`#(f α ∩ f β) < ℵ_ω` for `α ≠ β`). -/
def IsSetMapping (f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType) : Prop :=
  (∀ α : (ω_ (ω + 1)).ToType, α ∉ f α) ∧
  (∀ α : (ω_ (ω + 1)).ToType, #(f α) ≤ ℵ_ ω) ∧
  (∀ α β : (ω_ (ω + 1)).ToType, α ≠ β → #(f α ∩ f β : Set (ω_ (ω + 1)).ToType) < ℵ_ ω)

/-- A set `Y ⊆ ω_{ω+1}` is **free** for `f` if for all distinct `α, β ∈ Y`,
`β ∉ f α`. -/
def IsFreeSet (f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType)
    (Y : Set (ω_ (ω + 1)).ToType) : Prop :=
  ∀ α ∈ Y, ∀ β ∈ Y, α ≠ β → β ∉ f α

/--
**Erdős–Hajnal Problem 1173** [EH74]. Assume GCH. Let
$f : \omega_{\omega+1} \to [\omega_{\omega+1}]^{\leq \aleph_\omega}$
be a set mapping such that $|f(\alpha) \cap f(\beta)| < \aleph_\omega$ for all
$\alpha \neq \beta$. Does there exist a free set of cardinality $\aleph_{\omega+1}$?

Answered in the negative under GCH by Howe, Huffman, Kohlmeyer, and Kruer (2026).
-/
theorem erdos_1173_proof :
    GCH →
    ¬ ∀ f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType,
      IsSetMapping f →
      ∃ Y : Set (ω_ (ω + 1)).ToType, IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1) := by
  intro hGCH hall
  have he_card : #(ω_ (Erdos1173Private.ω₀ + 1)).ToType = #Erdos1173Private.X :=
    Erdos1173Private.mk_omega_succ.trans (Erdos1173Private.card_X_eq hGCH).symm
  obtain ⟨e⟩ := Cardinal.eq.mp he_card
  obtain ⟨enum, henum⟩ := Erdos1173Private.surj_small_subsets hGCH
  have hα_ex : ∀ α : (ω_ (Erdos1173Private.ω₀ + 1)).ToType,
      Nonempty ({ξ : (ω_ (Erdos1173Private.ω₀ + 1)).ToType // ξ < α} ↪
        Erdos1173Private.M) := by
    intro α
    rw [← Cardinal.le_def, Erdos1173Private.mk_M]
    exact Erdos1173Private.card_lt_le_aleph_omega α
  let hα := fun α => Classical.choice (hα_ex α)
  let f₀ := Erdos1173Private.f e enum hα
  have hlift : #(ω_ (ω + 1)).ToType =
      #(ULift.{_, 0} (ω_ (Erdos1173Private.ω₀ + 1)).ToType) := by
    rw [mk_toType, Ordinal.card_omega, Cardinal.mk_uLift,
      Erdos1173Private.mk_omega_succ]
    simp [Erdos1173Private.ω₀]
  obtain ⟨e'⟩ := Cardinal.eq.mp hlift
  let g : (ω_ (ω + 1)).ToType ≃ (ω_ (Erdos1173Private.ω₀ + 1)).ToType :=
    { toFun := fun α => (e' α).down
      invFun := fun α => e'.symm ⟨α⟩
      left_inv := fun α => e'.symm_apply_apply α
      right_inv := fun α => by simp }
  let f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType :=
    fun α => g.symm '' f₀ (g α)
  have hf_map : IsSetMapping f := by
    refine ⟨?_, ?_, ?_⟩
    · intro α hmem
      rcases hmem with ⟨β, hβ, hEq⟩
      have hga : β = g α := by simpa using congrArg g hEq
      subst hga
      exact Erdos1173Private.f_self_avoiding e enum hα (g α) hβ
    · intro α
      have hcard : #(f α) = Cardinal.lift.{_, 0} #(f₀ (g α)) := by
        rw [← Cardinal.mk_uLift]
        refine Cardinal.mk_congr
          { toFun := fun x => ⟨⟨g x.1, by
              obtain ⟨y, hy, hxy⟩ := x.2
              simpa [← hxy] using hy⟩⟩
            invFun := fun x => ⟨g.symm x.down.1, ⟨x.down.1, x.down.2, rfl⟩⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      rw [hcard]
      have hle := Erdos1173Private.f_card_le e enum hα (g α)
      simpa [Erdos1173Private.ω₀] using Cardinal.lift_le.mpr hle
    · intro α β hne
      have hinter : f α ∩ f β = g.symm '' (f₀ (g α) ∩ f₀ (g β)) := by
        ext γ
        simp [f]
      have hcard : #((f α ∩ f β : Set _)) =
          Cardinal.lift.{_, 0} #((f₀ (g α) ∩ f₀ (g β) : Set _)) := by
        rw [hinter, ← Cardinal.mk_uLift]
        refine Cardinal.mk_congr
          { toFun := fun x => ⟨⟨g x.1, by
              obtain ⟨y, hy, hxy⟩ := x.2
              simpa [← hxy] using hy⟩⟩
            invFun := fun x => ⟨g.symm x.down.1, ⟨x.down.1, x.down.2, rfl⟩⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      rw [hcard]
      have hlt := Erdos1173Private.f_inter_card_lt e enum hα (g.injective.ne hne)
      simpa [Erdos1173Private.ω₀] using Cardinal.lift_lt.mpr hlt
  obtain ⟨Y, hYfree, hYcard⟩ := hall f hf_map
  let Y₀ : Set (ω_ (Erdos1173Private.ω₀ + 1)).ToType := g '' Y
  have hY₀free : ∀ α ∈ Y₀, ∀ β ∈ Y₀, α ≠ β → β ∉ f₀ α := by
    rintro _ ⟨α, hαY, rfl⟩ _ ⟨β, hβY, rfl⟩ hne hmem
    apply hYfree α hαY β hβY (fun h => hne (congrArg g h))
    exact ⟨g β, hmem, g.symm_apply_apply β⟩
  have hY₀card : #Y₀ = ℵ_ (Erdos1173Private.ω₀ + 1) := by
    have hmk : #Y = Cardinal.lift.{_, 0} #Y₀ := by
      rw [← Cardinal.mk_uLift]
      refine Cardinal.mk_congr
        { toFun := fun x => ⟨⟨g x.1, ⟨x.1, x.2, rfl⟩⟩⟩
          invFun := fun x => ⟨g.symm x.down.1, by
            obtain ⟨y, hy, hyx⟩ := x.down.2
            simpa [← hyx] using hy⟩
          left_inv := fun x => by ext; simp
          right_inv := fun x => by ext; simp }
    rw [hYcard] at hmk
    have hmk' : Cardinal.lift.{_, 0} #Y₀ =
        Cardinal.lift.{_, 0} (ℵ_ (Erdos1173Private.ω₀ + 1)) := by
      simpa [Erdos1173Private.ω₀] using hmk.symm
    exact Cardinal.lift_inj.mp hmk'
  exact Erdos1173Private.f_no_large_free_set e enum hα henum hY₀free hY₀card


end Erdos1173
