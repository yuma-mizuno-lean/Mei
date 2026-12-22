/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.Exp
public import Mei.Algebra.Lie.BCH.Completion
public import Mei.Algebra.Lie.Graded.Completion
public import Mei.LinearAlgebra.ModuleFiltration.Map

/-!
# Exponential coordinates on completed BCH groups

Levelwise exponential and logarithm identify the compatible-family Lie completion
with the completed BCH group as sets. This comparison lets Lie maps out of the
completion describe group representations in exponential coordinates, without
requiring the original Lie algebra to be nilpotent.
In these coordinates, completed graded group maps agree with the linear maps
of module completions, retaining the prescribed cutoff modulus.

The carriers and transition laws are those of `Mei.LieIdeal.completion` and
`TauCeti.CompletedGroup`; the finite coordinate maps are `TauCeti.BCHGroup.exp` and
`TauCeti.BCHGroup.log`.
-/

public section

open TauCeti.CompletedGroup (projection)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

namespace TauCeti.PositiveDegrees

open Mei

open CategoryTheory Opposite

variable {N R L : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "π" =>
  Mei.LieIdeal.completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

local notation "E" =>
  Mei.LieIdeal.completionLieEquivLimit (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

/-- Express the canonical completed exponential in module filtration coordinates. -/
noncomputable def filtrationBCHExp : d.filtrationCompletedLie ℒ ≃ d.completedBCHGroup ℒ :=
  (E).toLinearEquiv.toEquiv.trans (d.completedBCHExp ℒ)

/-- Projection of the completed exponential is the finite exponential coordinate. -/
@[simp]
theorem projection_filtrationBCHExp (k : ℕ) (x : d.filtrationCompletedLie ℒ) :
    projection k (d.filtrationBCHExp ℒ x) = TauCeti.BCHGroup.exp (π k x) := by
  change projection k (d.completedBCHExp ℒ ((E) x)) = _
  rw [projection_completedBCHExp, Mei.LieIdeal.projection_limit,
    Mei.LieIdeal.completionProjection_apply]

/-- Projection of the inverse coordinate map is the logarithm at the same cutoff. -/
@[simp]
theorem completionProjection_filtrationBCHExp_symm (k : ℕ) (g : d.completedBCHGroup ℒ) :
    π k ((d.filtrationBCHExp ℒ).symm g) =
      TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k) (projection k g) := by
  change π k ((E).symm ((d.completedBCHExp ℒ).symm g)) = _
  rw [Mei.LieIdeal.completionProjection_apply, ← Mei.LieIdeal.projection_limit,
    LieEquiv.apply_symm_apply, completionProjection_completedBCHExp_symm]
  rfl

/-- Zero is the exponential coordinate of the identity completed group element. -/
@[simp]
theorem filtrationBCHExp_zero : d.filtrationBCHExp ℒ 0 = 1 := by
  change d.completedBCHExp ℒ ((E) 0) = 1
  rw [map_zero, completedBCHExp_zero]

/-- Negation of a completed Lie coordinate gives inversion in the completed group. -/
@[simp]
theorem filtrationBCHExp_neg (x : d.filtrationCompletedLie ℒ) :
    d.filtrationBCHExp ℒ (-x) = (d.filtrationBCHExp ℒ x)⁻¹ := by
  change d.completedBCHExp ℒ ((E) (-x)) = (d.completedBCHExp ℒ ((E) x))⁻¹
  rw [map_neg, completedBCHExp_neg]

/-- Completed Lie coordinates with zero bracket add under the completed exponential. -/
theorem filtrationBCHExp_add_of_lie_eq_zero {x y : d.filtrationCompletedLie ℒ} (h : ⁅x, y⁆ = 0) :
    d.filtrationBCHExp ℒ (x + y) = d.filtrationBCHExp ℒ x * d.filtrationBCHExp ℒ y := by
  change d.completedBCHExp ℒ ((E) (x + y)) =
    d.completedBCHExp ℒ ((E) x) * d.completedBCHExp ℒ ((E) y)
  rw [map_add, completedBCHExp_add_of_lie_eq_zero]
  rw [← LieEquiv.map_lie, h, map_zero]

/-- Integer multiples of a completed Lie coordinate give integer powers. -/
theorem filtrationBCHExp_zsmul (x : d.filtrationCompletedLie ℒ) (n : ℤ) :
    d.filtrationBCHExp ℒ (n • x) = d.filtrationBCHExp ℒ x ^ n := by
  change d.completedBCHExp ℒ ((E) (n • x)) = d.completedBCHExp ℒ ((E) x) ^ n
  rw [map_zsmul, completedBCHExp_zsmul]

/-- The identity completed group element has zero logarithmic coordinate. -/
@[simp]
theorem filtrationBCHExp_symm_one : (d.filtrationBCHExp ℒ).symm 1 = 0 := by
  apply (d.filtrationBCHExp ℒ).injective
  simp only [Equiv.apply_symm_apply, filtrationBCHExp_zero]

/-- Inversion negates the logarithmic coordinate of a completed group element. -/
@[simp]
theorem filtrationBCHExp_symm_inv (g : d.completedBCHGroup ℒ) :
    (d.filtrationBCHExp ℒ).symm g⁻¹ = -(d.filtrationBCHExp ℒ).symm g := by
  apply (d.filtrationBCHExp ℒ).injective
  simp only [Equiv.apply_symm_apply, filtrationBCHExp_neg]

end TauCeti.PositiveDegrees

namespace TauCeti.GradedLieHom

open Mei

universe u

variable {N M R : Type*} {L L' : Type u} [AddCommMonoid N] [AddCommMonoid M]
  [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [DecidableEq N] [DecidableEq M]
  {d : PositiveDegrees N} {e : PositiveDegrees M}
  {ℒ : N → Submodule R L} {ℳ : M → Submodule R L'}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ]
  {T : PositiveDegreeMap d e}

local notation "F" =>
  Mei.LieIdeal.completionFiltration (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)
local notation "G" =>
  Mei.LieIdeal.completionFiltration (e.degreeIdeal ℳ) (e.degreeIdeal_antitone ℳ)

/-- In logarithmic coordinates, a completed BCH map is the linear completion map
with the same cutoff modulus. -/
theorem filtrationBCHExp_symm_completedMap (f : GradedLieHom T ℒ ℳ)
    (g : d.completedBCHGroup ℒ) :
    (e.filtrationBCHExp ℳ).symm (f.completedMap g) =
      (F).completionMap G f.toLieHom.toLinearMap T.modulus T.monotone_modulus
        (fun k _ hx => f.map_mem_degreeIdeal k hx) ((d.filtrationBCHExp ℒ).symm g) := by
  apply (G).completion_ext
  intro k
  rw [ModuleFiltration.projection_completionMap]
  rw [← Mei.LieIdeal.completionProjection_apply,
    e.completionProjection_filtrationBCHExp_symm ℳ, projection_completedMap_bchGroupMap]
  refine ((f.truncatedMap k le_rfl).log_bchGroupMap
    (projection (T.modulus k) g)).trans ?_
  rw [← d.completionProjection_filtrationBCHExp_symm ℒ,
    Mei.LieIdeal.completionProjection_apply]
  rw [truncatedMap_eq_mapQ]
  exact LinearMap.congr_fun
    ((d.degreeIdeal ℒ (T.modulus k)).toLinearMap_mapQ (e.degreeIdeal ℳ k)
      f.toLieHom (fun _ hx => f.map_mem_degreeIdeal k hx)) _

end TauCeti.GradedLieHom
