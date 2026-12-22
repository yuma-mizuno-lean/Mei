/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.Filtered.Enveloping
public import Mei.Algebra.Lie.Filtered.Module
public import Mei.Algebra.Lie.Filtered.Faithful
public import TauCeti.Algebra.Lie.UniversalEnveloping.Completed.BCH
public import Mei.Algebra.Lie.BCH.Exp
public import Mei.Algebra.Lie.BCH.Coordinates
public import Mei.LinearAlgebra.ModuleFiltration.GroupAction
public import TauCeti.Algebra.Lie.Filtered.BCH
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.RestrictScalars

/-!
# Completed BCH actions on filtered coefficients

A filtration-raising Lie action integrates to a representation of the completed
BCH group on the completed coefficient module, and by algebra automorphisms
when the Lie action is by derivations. Its finite components are exactly
the existing exponential operators, so their previously established truncation
and coefficient-map laws apply. Filtration detection makes this representation
faithful, without requiring faithful representations at individual orders.

For a filtered module, the finite representation composes
`TauCeti.UniversalEnvelopingAlgebra.truncatedBCHToUnits` with
`Mei.ModuleFiltration.truncatedEnvelopingAction` and Mathlib's general linear group
comparison. `ModuleFiltration.completedAction` assembles its inverse limit.

For a filtered algebra, `AlgFiltration.truncatedBCHActionR` and
`AlgFiltration.completedBCHActionR` transport the Tau Ceti actions along restriction of
scalars from the coefficient ring `R` to `ℚ`, so labels retain their original coordinates.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading IsFiltrationRaising)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Mei.ModuleFiltration

open Mei.UniversalEnvelopingAlgebra
open TauCeti.UniversalEnvelopingAlgebra (truncatedBCHToUnits coe_truncatedBCHToUnits
  factor_truncatedBCHToUnits log_truncatedBCHToUnits)

variable {N R L M : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (F : ModuleFiltration R M) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [DecidableEq N] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [IsFiltrationRaising d ℒ F.submodule]

/-- Rational scalars on the enveloping algebra come from the coefficient ring. -/
local instance rationalEnvelopingAlgebra :
    Algebra ℚ (_root_.UniversalEnvelopingAlgebra R L) :=
  Algebra.compHom _ (algebraMap ℚ R)

/-- The finite coefficient module inherits rational scalars from `R`. -/
local instance quotientRatModuleBCH (k : ℕ) : Module ℚ (F.quotient k) :=
  Module.compHom _ (algebraMap ℚ R)

/-- The finite BCH representation on the coefficient quotient of the same order. -/
noncomputable def truncatedBCHAction (k : ℕ) :
    TauCeti.BCHGroup (d.truncatedLie ℒ k) →* (F.quotient k ≃ₗ[R] F.quotient k) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (F.quotient k)).toMonoidHom.comp
    ((Units.map (F.truncatedEnvelopingAction d ℒ k).toMonoidHom).comp
      (truncatedBCHToUnits d ℒ k))

/-- Applying the truncated BCH action termwise to a finite word preserves its
product as a linear endomorphism. -/
theorem truncatedBCHAction_list_ofFn_prod_toLinearMap (k : ℕ) {n : ℕ}
    (g : Fin n → TauCeti.BCHGroup (d.truncatedLie ℒ k)) :
    (List.ofFn (fun j => (F.truncatedBCHAction d ℒ k (g j)).toLinearMap)).prod =
      (F.truncatedBCHAction d ℒ k (List.ofFn g).prod).toLinearMap := by
  let act := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom
    (R := R) (M := F.quotient k)).comp
    (F.truncatedBCHAction d ℒ k)
  simpa only [List.map_ofFn, Function.comp_def, act, MonoidHom.comp_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply] using
    (map_list_prod act (List.ofFn g)).symm

/-- The order-zero BCH group acts trivially on the coefficient quotient. -/
theorem truncatedBCHAction_zero (g : TauCeti.BCHGroup (d.truncatedLie ℒ 0))
    (a : F.quotient 0) : F.truncatedBCHAction d ℒ 0 g a = a := by
  rw [Subsingleton.elim g 1, map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply]

/-- The finite BCH representation is the exponential of the truncated Lie representation. -/
@[simp]
theorem truncatedBCHAction_apply (k : ℕ) (g : TauCeti.BCHGroup (d.truncatedLie ℒ k))
    (a : F.quotient k) :
    F.truncatedBCHAction d ℒ k g a =
      F.truncatedExpLieAction d ℒ k (TauCeti.BCHGroup.log g) a := by
  have hn : IsNilpotent (truncatedLieToU d ℒ k (TauCeti.BCHGroup.log g)) :=
    ⟨k + 1, truncatedLieToU_pow_eq_zero d ℒ k _⟩
  simp only [truncatedBCHAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, Units.coe_map,
    coe_truncatedBCHToUnits, truncatedExpLieAction_apply]
  exact congrArg (fun f : Module.End R (F.quotient k) => f a)
    ((hn.map_exp (F.truncatedEnvelopingAction d ℒ k).toRingHom).trans
      (congrArg IsNilpotent.exp
        (F.truncatedEnvelopingAction_truncatedLieToU d ℒ k (TauCeti.BCHGroup.log g))))

/-- The finite BCH representations commute with both group and coefficient truncation. -/
theorem transition_truncatedBCHAction {k l : ℕ} (h : k ≤ l)
    (g : TauCeti.BCHGroup (d.truncatedLie ℒ l)) (a : F.quotient l) :
    F.transition h (F.truncatedBCHAction d ℒ l g a) =
      F.truncatedBCHAction d ℒ k ((d.truncationMap ℒ h).bchGroupMap g)
        (F.transition h a) := by
  simp only [truncatedBCHAction_apply, LieHom.log_bchGroupMap,
    transition_truncatedExpLieAction]

private theorem truncatedBCHAction_compatible {k l : ℕ} (h : k ≤ l)
    (g : (d.bchTower ℒ).obj (Opposite.op l)) (a : F.quotient l) :
    F.transition h (F.truncatedBCHAction d ℒ l g a) =
      F.truncatedBCHAction d ℒ k ((d.bchTower ℒ).map (CategoryTheory.homOfLE h).op g)
        (F.transition h a) := by
  exact (F.transition_truncatedBCHAction d ℒ h g a).trans
    (congrArg (fun z => F.truncatedBCHAction d ℒ k z _)
      (d.bchTower_map_bchGroupMap ℒ h g).symm)

/-- The completed BCH group acts linearly on the completion of a filtered Lie module. -/
noncomputable def completedBCHAction :
    d.completedBCHGroup ℒ →* (F.completion ≃ₗ[R] F.completion) :=
  F.completedAction (F.truncatedBCHAction d ℒ)
    (F.truncatedBCHAction_compatible d ℒ)

/-- Each component depends only on the group and coefficient components at that order. -/
@[simp]
theorem projection_completedBCHAction (g : d.completedBCHGroup ℒ)
    (a : F.completion) (k : ℕ) :
    F.projection k (F.completedBCHAction d ℒ g a) =
      F.truncatedBCHAction d ℒ k (TauCeti.CompletedGroup.projection k g) (F.projection k a) := by
  exact F.projection_completedAction _ (F.truncatedBCHAction_compatible d ℒ) g a k

/-- The integrated action agrees with the existing exponential operator in Lie coordinates. -/
@[simp]
theorem completedBCHAction_exp (x : d.filtrationCompletedLie ℒ) :
    F.completedBCHAction d ℒ (d.filtrationBCHExp ℒ x) =
      F.completedExpLieAction d ℒ x := by
  apply LinearEquiv.ext
  intro a
  apply F.completion_ext
  intro k
  simp

/-- The finite projection law uniquely determines the completed BCH representation. -/
theorem completedBCHAction_unique
    (σ : d.completedBCHGroup ℒ →* (F.completion ≃ₗ[R] F.completion))
    (hσ : ∀ g a k, F.projection k (σ g a) =
      F.truncatedBCHAction d ℒ k (TauCeti.CompletedGroup.projection k g) (F.projection k a)) :
    σ = F.completedBCHAction d ℒ := by
  exact F.completedAction_unique _ (F.truncatedBCHAction_compatible d ℒ) σ hσ

/-- A filtration-detected Lie action integrates to a faithful completed BCH representation. -/
theorem completedBCHAction_injective [IsFiltrationDetected d ℒ F] :
    Function.Injective (F.completedBCHAction d ℒ) := by
  intro g h hgh
  obtain ⟨x, rfl⟩ := (d.filtrationBCHExp ℒ).surjective g
  obtain ⟨y, rfl⟩ := (d.filtrationBCHExp ℒ).surjective h
  congr 1
  apply F.eq_of_exp_truncatedLieAction_eq d ℒ x y
  intro k
  apply LinearMap.ext
  intro a
  obtain ⟨m, rfl⟩ := (F.submodule (k + 1)).mkQ_surjective a
  have he := congrArg (fun e => F.projection k (e (F.of m))) hgh
  simpa only [projection_completedBCHAction, PositiveDegrees.projection_filtrationBCHExp,
    truncatedBCHAction_apply, TauCeti.BCHGroup.log_exp, truncatedExpLieAction_apply,
    projection_of, Submodule.mkQ_apply] using he

end Mei.ModuleFiltration

namespace TauCeti.AlgFiltration

open Mei

variable {N R L A : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [Ring A] [Algebra R A] [Algebra ℚ A] [LieRingModule L A] [LieModule R L A]
  (F : AlgFiltration A) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [DecidableEq N] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [IsFiltrationRaising d ℒ (F.toSubmodule R)] [IsDerivationAction L A]

/-- Rational scalars on the module quotient are induced from `R`. -/
local instance rationalModuleQuotient (k : ℕ) :
    Module ℚ ((F.toModuleFiltration R).quotient k) :=
  Module.compHom _ (algebraMap ℚ R)

omit [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
/-- The module and algebra quotient exponentials agree under the canonical quotient comparison. -/
theorem truncatedExpLieAction_restrictScalarsEquiv (k : ℕ) (x : d.truncatedLie ℒ k)
    (a : (F.toModuleFiltration R).quotient k) :
    F.truncatedExpLieAction d ℒ k x
        (Submodule.Quotient.restrictScalarsEquiv R (F.ideal (k + 1)) a) =
      Submodule.Quotient.restrictScalarsEquiv R (F.ideal (k + 1))
        ((F.toModuleFiltration R).truncatedExpLieAction d ℒ k x a) := by
  obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
  let e : (F.toModuleFiltration R).quotient k ≃ₗ[R] A ⧸ F.ideal (k + 1) :=
    Submodule.Quotient.restrictScalarsEquiv R (F.ideal (k + 1))
  have hc : (F.quotientLieAction d ℒ k x).comp e.toLinearMap =
      e.toLinearMap.comp
        (d.quotientLieAction ℒ (F.toSubmodule R) (F.toSubmodule_antitone R) k x) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientLieAction_apply]
    exact congrArg e (congrArg _ (e.symm_apply_apply a))
  rw [LieIdeal.mkQ_apply, truncatedExpLieAction_mk, quotientExpLieAction_apply,
    ModuleFiltration.truncatedExpLieAction_apply, PositiveDegrees.truncatedLieAction_mk]
  exact LinearMap.congr_fun (Module.End.commute_exp_left_of_commute
    (d.isNilpotent_quotientLieAction ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
      (F.toSubmodule_zero R) k x)
    (F.isNilpotent_quotientLieAction d ℒ k x) hc) a

/-- The finite algebra action in the original coefficient-ring BCH coordinates. -/
noncomputable def truncatedBCHActionR (k : ℕ) :
    BCHGroup (d.truncatedLie ℒ k) →*
      ((A ⧸ F.ideal (k + 1)) ≃ₐ[R] (A ⧸ F.ideal (k + 1))) :=
  (F.truncatedBCHAction d ℒ k).comp
    (d.truncatedBCHRestrictScalarsEquiv (R := ℚ) ℒ k).symm.toMonoidHom

/-- The finite algebra action is the truncated exponential of the original logarithm. -/
@[simp]
theorem truncatedBCHActionR_apply (k : ℕ) (g : BCHGroup (d.truncatedLie ℒ k))
    (a : A ⧸ F.ideal (k + 1)) :
    F.truncatedBCHActionR d ℒ k g a =
      F.truncatedExpLieAction d ℒ k (BCHGroup.log g) a := by
  simp only [truncatedBCHActionR, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    truncatedBCHAction_apply, d.log_truncatedBCHRestrictScalarsEquiv_symm,
    LieEquiv.apply_symm_apply]

/-- Coefficient truncation intertwines the finite BCH algebra actions. -/
theorem factor_truncatedBCHActionR {k l : ℕ} (h : k ≤ l)
    (g : TauCeti.BCHGroup (d.truncatedLie ℒ l)) (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (F.truncatedBCHActionR d ℒ l g a) =
      F.truncatedBCHActionR d ℒ k ((d.truncationMap ℒ h).bchGroupMap g)
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) := by
  rw [truncatedBCHActionR_apply, truncatedBCHActionR_apply, LieHom.log_bchGroupMap]
  exact F.factor_truncatedExpLieAction d ℒ h (TauCeti.BCHGroup.log g) a

/-- The completed algebra action in the original coefficient-ring BCH coordinates. -/
noncomputable def completedBCHActionR :
    d.completedBCHGroup ℒ →* (F.completion ≃ₐ[R] F.completion) :=
  (F.completedBCHAction d ℒ).comp
    (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ).symm.toMonoidHom

/-- The completed algebra action is computed by exponential operators at each finite order. -/
@[simp]
theorem projection_completedBCHActionR (g : d.completedBCHGroup ℒ)
    (a : F.completion) (k : ℕ) :
    F.projection k (F.completedBCHActionR d ℒ g a) =
      F.truncatedExpLieAction d ℒ k (BCHGroup.log (CompletedGroup.projection k g))
        (F.projection k a) := by
  simp only [completedBCHActionR, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    projection_completedBCHAction, d.projection_completedBCHRestrictScalarsEquiv_symm]
  exact F.truncatedBCHActionR_apply d ℒ k (CompletedGroup.projection k g) (F.projection k a)

/-- The finite-order projection law uniquely determines the completed algebra action. -/
theorem completedBCHActionR_unique
    (σ : d.completedBCHGroup ℒ →* (F.completion ≃ₐ[R] F.completion))
    (hσ : ∀ g a k, F.projection k (σ g a) =
      F.truncatedExpLieAction d ℒ k (BCHGroup.log (CompletedGroup.projection k g))
        (F.projection k a)) : σ = F.completedBCHActionR d ℒ := by
  ext g a : 2
  apply F.completion_ext
  intro k
  exact (hσ g a k).trans (F.projection_completedBCHActionR d ℒ g a k).symm

/-- Completed algebra actions agreeing on the canonical image of `A` agree. At each finite order,
every completed element has the same projection as some canonical element. -/
theorem completedBCHAction_eq_of_forall_toCompletion {g h : d.completedBCHGroup ℒ}
    (hgh : ∀ a : A, F.completedBCHActionR d ℒ g (F.toCompletion a) =
      F.completedBCHActionR d ℒ h (F.toCompletion a)) :
    F.completedBCHActionR d ℒ g = F.completedBCHActionR d ℒ h := by
  apply AlgEquiv.ext
  intro z
  apply F.completion_ext
  intro k
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.projection k z)
  have hk := congrArg (F.projection k) (hgh a)
  simp only [projection_completedBCHActionR, projection_toCompletion] at hk ⊢
  rw [← ha]
  exact hk

/-- Filtration detection makes the completed action by algebra automorphisms faithful. -/
theorem completedBCHActionR_injective
    [Mei.IsFiltrationDetected d ℒ (F.toModuleFiltration R)] :
    Function.Injective (F.completedBCHActionR d ℒ) := by
  let : IsFiltrationDetected d ℒ (F.toSubmodule R) :=
    ⟨Mei.IsFiltrationDetected.exists_lie_not_mem (F := F.toModuleFiltration R)⟩
  exact (F.completedBCHAction_injective d ℒ).comp
    (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ).symm.injective

/-- On original Lie elements, the completed group action is the existing exponential action. -/
@[simp]
theorem completedBCHAction_exp (x : L) :
    F.completedBCHActionR d ℒ (d.expToCompletion ℒ x) = F.expAction d ℒ x := by
  apply AlgEquiv.ext
  intro a
  apply F.completion_ext
  intro k
  simp

end TauCeti.AlgFiltration
