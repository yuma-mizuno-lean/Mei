/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.RestrictScalars
public import Mei.Algebra.Lie.BCH.Completion
public import Mei.GroupTheory.CompletedGroup.Congr
public import Mei.Algebra.Lie.Graded.RestrictScalars

/-!
# Scalar restriction of completed BCH groups

Restricting scalars in a positive Lie grading preserves its completed BCH group.
The comparison sends the exponential of a quotient representative to the exponential
of that same representative at every order. It commutes with graded Lie maps,
including maps that regrade and change the cutoff, and identifies the degree
filtrations and convergent ordered products.

The finite comparisons use `TauCeti.PositiveDegrees.truncatedRestrictScalarsEquiv`
and `LieEquiv.bchGroupEquiv`. Their inverse limit uses
`TauCeti.CompletedGroup.congr`, on the compatible-family carrier coming from
Mathlib's `GrpCat.sectionsSubgroup`. No freeness, flatness or nilpotence of the
original Lie algebra is needed.
-/

public section

open TauCeti.CompletedGroup (projection)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.PositiveDegrees

open Mei

variable {N R S L : Type*} [AddCommMonoid N] [DecidableEq N]
  [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] [SMul R S]
  [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [LieAlgebra ℚ L]
  [IsScalarTower R S L] [IsScalarTower ℚ R L] [IsScalarTower ℚ S L]
  (d : PositiveDegrees N) (ℒ : N → Submodule S L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- Projection computes scalar restriction using the coefficient-linear finite comparison. -/
theorem projection_completedBCHRestrictScalarsEquiv_bchGroupMap (k : ℕ)
    (x : d.completedBCHGroup (fun n => (ℒ n).restrictScalars R)) :
    projection k (d.completedBCHRestrictScalarsEquiv (R := R) ℒ x) =
      (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).toLieHom.bchGroupMap
        (projection k x) := by
  apply TauCeti.BCHGroup.log.injective
  exact (d.log_projection_completedBCHRestrictScalarsEquiv ℒ k x).trans
    (LieHom.log_bchGroupMap (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).toLieHom
      (projection k x)).symm

/-- The inverse comparison in exponential coordinates. -/
theorem projection_completedBCHRestrictScalarsEquiv_symm_exp (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    projection k ((d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm x) =
      TauCeti.BCHGroup.exp ((d.truncatedRestrictScalarsEquiv (R := R) ℒ k).symm
        (TauCeti.BCHGroup.log (projection k x))) := by
  rw [projection_completedBCHRestrictScalarsEquiv_symm]
  apply TauCeti.BCHGroup.log.injective
  exact (d.log_truncatedBCHRestrictScalarsEquiv_symm (R := R) ℒ k
    (projection k x)).trans (TauCeti.BCHGroup.log_exp _).symm

/-- The comparison preserves and reflects triviality at every finite cutoff. -/
theorem projection_completedBCHRestrictScalarsEquiv_eq_one_iff (k : ℕ)
    (x : d.completedBCHGroup (fun n => (ℒ n).restrictScalars R)) :
    projection k (d.completedBCHRestrictScalarsEquiv (R := R) ℒ x) = 1 ↔
      projection k x = 1 := by
  rw [projection_completedBCHRestrictScalarsEquiv_bchGroupMap, ← LieEquiv.coe_bchGroupEquiv]
  exact (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).bchGroupEquiv.injective.eq_iff'
    (map_one _)

/-- At every finite cutoff, the finite comparison sends the projection of the inverse
comparison of `x` back to the projection of `x`. -/
theorem bchGroupEquiv_projection_completedBCHRestrictScalarsEquiv_symm (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).bchGroupEquiv
        (projection k ((d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm x)) =
      projection k x := by
  have hx := d.projection_completedBCHRestrictScalarsEquiv_bchGroupMap (R := R) ℒ k
    ((d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm x)
  rw [MulEquiv.apply_symm_apply] at hx
  rw [hx, ← LieEquiv.coe_bchGroupEquiv, MonoidHom.coe_ofClass]

private theorem compatible_restriction :
    TauCeti.CompletedGroup.IsCompatible (d.bchTower (fun n => (ℒ n).restrictScalars R))
      (d.bchTower ℒ) OrderHom.id
      (fun k => (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).toMonoidHom) :=
  isCompatible_bchTower_iff.2 fun _ _ h x =>
    (d.truncatedBCHRestrictScalarsEquiv_truncationMap ℒ h x).symm

private theorem completedBCHRestrictScalarsEquiv_eq_congr :
    d.completedBCHRestrictScalarsEquiv (R := R) ℒ =
      TauCeti.CompletedGroup.congr _ (compatible_restriction (R := R) d ℒ) := by
  ext x : 1
  refine TauCeti.CompletedGroup.ext fun k => ?_
  rw [projection_completedBCHRestrictScalarsEquiv]
  exact (TauCeti.CompletedGroup.projection_congr _
    (compatible_restriction (R := R) d ℒ) k x).symm

variable {ι : Type*}

/-- Scalar restriction preserves families with finite support in every truncation. -/
theorem hasFiniteSupport_completedBCHRestrictScalarsEquiv
    (x : ι → d.completedBCHGroup (fun n => (ℒ n).restrictScalars R))
    (hx : TauCeti.CompletedGroup.HasFiniteSupport x) :
    TauCeti.CompletedGroup.HasFiniteSupport (fun i => d.completedBCHRestrictScalarsEquiv (R := R) ℒ
      (x i)) := by
  simpa only [completedBCHRestrictScalarsEquiv_eq_congr] using
    (TauCeti.CompletedGroup.hasFiniteSupport_congr_iff _
      (compatible_restriction (R := R) d ℒ) x).mpr hx

/-- Scalar restriction commutes with ordered products that converge at every cutoff. -/
@[simp]
theorem completedBCHRestrictScalarsEquiv_orderedProd [LinearOrder ι]
    (x : ι → d.completedBCHGroup (fun n => (ℒ n).restrictScalars R))
    (hx : TauCeti.CompletedGroup.HasFiniteSupport x) :
    d.completedBCHRestrictScalarsEquiv (R := R) ℒ (TauCeti.CompletedGroup.orderedProd x hx) =
      TauCeti.CompletedGroup.orderedProd
        (fun i => d.completedBCHRestrictScalarsEquiv (R := R) ℒ (x i))
        (d.hasFiniteSupport_completedBCHRestrictScalarsEquiv ℒ x hx) := by
  simpa only [completedBCHRestrictScalarsEquiv_eq_congr] using
    TauCeti.CompletedGroup.congr_orderedProd _ (compatible_restriction (R := R) d ℒ) x hx

end TauCeti.PositiveDegrees
