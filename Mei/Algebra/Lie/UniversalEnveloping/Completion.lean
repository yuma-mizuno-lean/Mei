/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.UniversalEnveloping.Coproduct
public import TauCeti.RingTheory.FilteredAlgebra.Bialgebra
public import Mei.RingTheory.FilteredAlgebra.TensorProduct.Completion
public import Mathlib.Algebra.Group.Submonoid.Units
import Mei.RingTheory.FilteredAlgebra.Completion

/-!
# Primitive elements and group-like units of a completed enveloping algebra

Use the filtered bialgebra of Tau Ceti for the completed coproduct, counit and
primitive and group-like predicates. We relate the coproduct and counit to the
finite quotient maps, bundle the primitives as a Lie subalgebra and compare
all group-like elements with the subgroup of units under strict positivity.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (augmentation_le_degreeFiltration_one degreeFiltration
  degreeFiltration_le_augmentation)

open scoped TensorProduct

namespace Mei.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ)
  [DecidableEq Γ] [GradedLieAlgebra ℒ]
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "F" => degreeFiltration ℒ d hneg
local notation "T" => TauCeti.AlgFiltration.tensorProduct R
  (degreeFiltration ℒ d hneg) (degreeFiltration ℒ d hneg)

local notation "hΔ" =>
  TauCeti.UniversalEnvelopingAlgebra.degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg
local notation "hε" =>
  TauCeti.UniversalEnvelopingAlgebra.counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg

/-- Compare the completed comultiplication with the finite coproduct. -/
theorem projection_completedCoproduct (k : ℕ) (x : (F).completion) :
    (T).projection k ((F).completedComul R hΔ x) =
      Ideal.Quotient.factor (by rw [TauCeti.AlgFiltration.tensorProduct_ideal])
        (quotientCoproduct ℒ d hneg (k + 1) ((F).projection k x)) := by
  rw [TauCeti.AlgFiltration.projection_completedComul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((F).projection k x)
  simp only [← ha, quotientCoproduct_mk, Ideal.Quotient.factor_mk,
    Ideal.quotient_map_mkₐ, Bialgebra.comulAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The scalar-valued counit induced on an order-`k` quotient. -/
noncomputable def quotientCounit (k : ℕ) : U ⧸ (F).ideal (k + 1) →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R U) (by
    intro a ha
    simpa only [Bialgebra.counitAlgHom_apply] using
      (TauCeti.HopfIdeal.mem_augmentation R U).mp
        (degreeFiltration_le_augmentation ℒ d hneg (Nat.zero_lt_succ k) ha))

/-- The quotient counit evaluates representatives by the ordinary counit. -/
@[simp]
theorem quotientCounit_mk (k : ℕ) (a : U) :
    quotientCounit ℒ d hneg k (Ideal.Quotient.mk ((F).ideal (k + 1)) a) =
      Coalgebra.counit (R := R) a := by
  rw [quotientCounit]
  refine AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp ((F).ideal (k + 1)) (Bialgebra.counitAlgHom R U) ?_) a
  intro b hb
  exact (TauCeti.HopfIdeal.mem_augmentation R U).mp
    (degreeFiltration_le_augmentation ℒ d hneg (Nat.zero_lt_succ k) hb)

/-- Quotient counits commute with lowering the cutoff. -/
theorem quotientCounit_factor {k l : ℕ} (h : k ≤ l) (x : U ⧸ (F).ideal (l + 1)) :
    quotientCounit ℒ d hneg k
        (Ideal.Quotient.factor ((F).antitone (Nat.add_le_add_right h 1)) x) =
      quotientCounit ℒ d hneg l x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- The counit on the degree completion, evaluated already at order zero. -/
noncomputable abbrev completedCounit := (F).completedCounit R hε

/-- Every finite-order component computes the same completed counit. -/
theorem completedCounit_eq_quotientCounit (k : ℕ) (x : (F).completion) :
    completedCounit ℒ d hneg x = quotientCounit ℒ d hneg k ((F).projection k x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((F).projection k x)
  rw [← ha, quotientCounit_mk]
  apply (F).completedCounit_eq_counit R hε
  rw [← (F).factor_projection (Nat.zero_le k), ← ha, Ideal.Quotient.factor_mk]

/-- Under strict positivity the first ideal is the kernel of the completed counit. -/
theorem mem_completionIdeal_one_iff_counit_eq_zero
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) (x : (F).completion) :
    x ∈ (F).completionIdeal 1 ↔ completedCounit ℒ d hneg x = 0 := by
  refine ⟨(F).completedCounit_eq_zero R hε, fun hx => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((F).projection 0 x)
  have hc : Coalgebra.counit (R := R) a = 0 := by
    rw [completedCounit_eq_quotientCounit ℒ d hneg 0, ← ha, quotientCounit_mk] at hx
    exact hx
  have hm : a ∈ (F).ideal 1 := augmentation_le_degreeFiltration_one ℒ d hpos
    ((TauCeti.HopfIdeal.mem_augmentation R _).mpr hc)
  simpa only [TauCeti.AlgFiltration.completionIdeal_succ, RingHom.mem_ker,
    ← ha, Ideal.Quotient.eq_zero_iff_mem] using hm

/-- The primitive elements in the degree completion. -/
abbrev IsCompletedPrimitive := (F).IsCompletedPrimitive R hΔ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Bundle the primitive elements with the inherited Lie operations. -/
noncomputable def completedPrimitives : LieSubalgebra R (F).completion where
  carrier := {x | IsCompletedPrimitive ℒ d hneg x}
  zero_mem' := (F).isCompletedPrimitive_zero R hΔ
  add_mem' hx hy := TauCeti.AlgFiltration.IsCompletedPrimitive.add hx hy
  smul_mem' r _ hx := TauCeti.AlgFiltration.IsCompletedPrimitive.smul hx r
  lie_mem' hx hy := TauCeti.AlgFiltration.IsCompletedPrimitive.commutator hx hy

/-- Membership in the primitive Lie subalgebra is the completed primitive equation. -/
@[simp]
theorem mem_completedPrimitives (x : (F).completion) :
    x ∈ completedPrimitives ℒ d hneg ↔ IsCompletedPrimitive ℒ d hneg x := Iff.rfl

/-- The negative of a completed primitive element is primitive. -/
theorem IsCompletedPrimitive.neg {x : (F).completion}
    (hx : IsCompletedPrimitive ℒ d hneg x) : IsCompletedPrimitive ℒ d hneg (-x) :=
  (completedPrimitives ℒ d hneg).neg_mem hx

/-- A completed primitive element has zero completed counit. -/
theorem IsCompletedPrimitive.completedCounit_eq_zero {x : (F).completion}
    (hx : IsCompletedPrimitive ℒ d hneg x) : completedCounit ℒ d hneg x = 0 := by
  let f := Algebra.TensorProduct.productMap (Bialgebra.counitAlgHom R U)
    (Bialgebra.counitAlgHom R U)
  have hf : f.comp (Bialgebra.comulAlgHom R U) = Bialgebra.counitAlgHom R U := by
    ext a
    simp [f]
  have hker : (T).ideal 1 ≤ RingHom.ker f.toRingHom := by
    rw [TauCeti.AlgFiltration.tensorProduct_ideal]
    refine (Ideal.tensorFiltration_le_iff R (F).ideal (F).ideal 1 _).mpr ?_
    intro i j hij a ha b hb
    have hc (k : ℕ) (hk : 0 < k) (c : U) (hc : c ∈ (F).ideal k) :
        Coalgebra.counit (R := R) c = 0 :=
      (TauCeti.HopfIdeal.mem_augmentation R U).mp
        (degreeFiltration_le_augmentation ℒ d hneg hk hc)
    simp only [f, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.productMap_apply_tmul,
      Bialgebra.counitAlgHom_apply]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hc j (by omega) b hb, mul_zero]
    · rw [hc i hi a ha, zero_mul]
  let q := Ideal.Quotient.lift ((T).ideal 1) f.toRingHom hker
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((F).projection 0 x)
  rw [IsCompletedPrimitive, TauCeti.AlgFiltration.isCompletedPrimitive_iff,
    add_comm, TauCeti.AlgFiltration.completedTensor_one_right,
    TauCeti.AlgFiltration.completedTensor_one_left] at hx
  have hp := congrArg ((T).projection 0) hx
  have he := congrArg q hp
  have hfa : f (Coalgebra.comul (R := R) a) = Coalgebra.counit (R := R) a :=
    AlgHom.congr_fun hf a
  simp only [projection_completedCoproduct, map_add,
    TauCeti.AlgFiltration.projection_includeLeftCompletion,
    TauCeti.AlgFiltration.projection_includeRightCompletion, ← ha,
    quotientCoproduct_mk, Ideal.Quotient.factor_mk] at he
  have hc : Coalgebra.counit (R := R) a = 0 := by
    simpa [q, hfa, f] using he
  rw [completedCounit_eq_quotientCounit ℒ d hneg 0, ← ha, quotientCounit_mk]
  exact hc

/-- Every canonical Lie generator is primitive in the completion. -/
theorem isCompletedPrimitive_toCompletion_ι (x : L) :
    IsCompletedPrimitive ℒ d hneg ((F).toCompletion (ι R x)) := by
  rw [IsCompletedPrimitive, TauCeti.AlgFiltration.isCompletedPrimitive_iff,
    TauCeti.AlgFiltration.completedComul_toCompletion,
    TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add,
    TauCeti.AlgFiltration.completedTensor_one_right,
    TauCeti.AlgFiltration.completedTensor_one_left,
    TauCeti.AlgFiltration.includeLeftCompletion_toCompletion,
    TauCeti.AlgFiltration.includeRightCompletion_toCompletion, add_comm]

/-- The canonical Lie map into the primitive elements of the completed enveloping algebra. -/
noncomputable def toCompletedPrimitives : L →ₗ⁅R⁆ completedPrimitives ℒ d hneg :=
  { toLinearMap := (((F).toCompletionₐ (R := R)).toLinearMap.comp (ι R).toLinearMap).codRestrict
      (completedPrimitives ℒ d hneg).toSubmodule (by
        intro x
        simpa only [LieSubalgebra.mem_toSubmodule, mem_completedPrimitives,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply, LieHom.coe_toLinearMap,
          TauCeti.AlgFiltration.toCompletionₐ_apply] using
          isCompletedPrimitive_toCompletion_ι ℒ d hneg x)
    map_lie' := fun {x y} => Subtype.ext
      ((((F).toCompletionₐ (R := R)).toLieHom.comp (ι R)).map_lie x y) }

/-- The canonical primitive-valued map completes the usual enveloping generator. -/
@[simp]
theorem coe_toCompletedPrimitives (x : L) :
    (toCompletedPrimitives ℒ d hneg x : (F).completion) = (F).toCompletion (ι R x) := by
  exact (F).toCompletionₐ_apply (ι R x)

/-- Group-like elements in the degree completion. -/
abbrev IsCompletedGroupLike := (F).IsCompletedGroupLike R hΔ hε

/-- Group-like units of the degree completion. -/
noncomputable abbrev completedGroupLikeSubgroup := (F).completedGroupLikeSubgroup R hΔ hε

theorem mem_completedGroupLikeSubgroup (u : (F).completionˣ) :
    u ∈ completedGroupLikeSubgroup ℒ d hneg ↔
      IsCompletedGroupLike ℒ d hneg (u : (F).completion) :=
  (F).mem_completedGroupLikeSubgroup R hΔ hε

/-- Group-like elements before passing to units. -/
noncomputable def completedGroupLikeSubmonoid : Submonoid (F).completion where
  carrier := {x | IsCompletedGroupLike ℒ d hneg x}
  one_mem' := TauCeti.AlgFiltration.IsCompletedGroupLike.one
  mul_mem' hx hy := TauCeti.AlgFiltration.IsCompletedGroupLike.mul hx hy

theorem mem_completedGroupLikeSubmonoid (x : (F).completion) :
    x ∈ completedGroupLikeSubmonoid ℒ d hneg ↔ IsCompletedGroupLike ℒ d hneg x := Iff.rfl

/-- Strict positivity puts the counit kernel in filtration order one. -/
theorem counitKernel (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) (a : U)
    (ha : Coalgebra.counit (R := R) a = 0) : a ∈ (F).ideal 1 :=
  TauCeti.UniversalEnvelopingAlgebra.augmentation_le_degreeFiltration_one ℒ d hpos
    ((TauCeti.HopfIdeal.mem_augmentation R U).mpr ha)

/-- Every completed group-like element is invertible for a strictly positive grading. -/
theorem IsCompletedGroupLike.isUnit
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) {u : (F).completion}
    (hu : IsCompletedGroupLike ℒ d hneg u) : IsUnit u :=
  (F).isUnit_of_sub_one_mem (TauCeti.AlgFiltration.IsCompletedGroupLike.sub_one_mem
    (counitKernel ℒ d hneg hpos) hu)

/-- Forgetting that group-like units are units recovers all group-like elements. -/
theorem ofUnits_completedGroupLikeSubgroup
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) :
    (completedGroupLikeSubgroup ℒ d hneg).ofUnits =
      completedGroupLikeSubmonoid ℒ d hneg := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_completedGroupLikeSubmonoid ℒ d hneg _).mpr
      ((mem_completedGroupLikeSubgroup ℒ d hneg v).mp hv)
  · intro hu
    have hg := (mem_completedGroupLikeSubmonoid ℒ d hneg u).mp hu
    have hunit := hg.isUnit ℒ d hneg hpos
    exact ⟨hunit.unit, (mem_completedGroupLikeSubgroup ℒ d hneg _).mpr
      (by simpa only [hunit.unit_spec] using hg), hunit.unit_spec⟩

/-- The group-like submonoid is multiplicatively equivalent to the subgroup of
group-like units. -/
noncomputable def completedGroupLikeEquivUnits
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) :
    completedGroupLikeSubmonoid ℒ d hneg ≃*
      completedGroupLikeSubgroup ℒ d hneg :=
  (MulEquiv.submonoidCongr (ofUnits_completedGroupLikeSubgroup ℒ d hneg hpos).symm).trans
    (completedGroupLikeSubgroup ℒ d hneg).ofUnitsEquivType

/-- The group-like equivalence preserves the value in the completed algebra. -/
@[simp]
theorem coe_completedGroupLikeEquivUnits
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (u : completedGroupLikeSubmonoid ℒ d hneg) :
    ((completedGroupLikeEquivUnits ℒ d hneg hpos u).val : (F).completion) = u :=
  (Subgroup.unit_of_mem_ofUnits_spec_val_eq_of_mem _ _)

/-- The inverse equivalence forgets the unit structure. -/
@[simp]
theorem coe_completedGroupLikeEquivUnits_symm
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (u : completedGroupLikeSubgroup ℒ d hneg) :
    ((completedGroupLikeEquivUnits ℒ d hneg hpos).symm u : (F).completion) = u.val :=
  (rfl)

end Mei.UniversalEnvelopingAlgebra
