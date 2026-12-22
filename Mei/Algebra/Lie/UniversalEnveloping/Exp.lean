/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.UniversalEnveloping.Completion

/-!
# Exponentiating completed primitive elements

In the degree completion of an enveloping algebra over a commutative rational
algebra, exponential and logarithm exchange primitive elements of the first
filtration ideal and group-like elements congruent to one. For a strictly
positive Lie grading every group-like element is congruent to one, so this gives
an equivalence with all completed group-like elements, and with the subgroup of
group-like units, under which negation corresponds to inversion.

Tau Ceti provides the exponential equivalence for filtered bialgebras. Here we
identify its group-like target with the subgroup of units.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (degreeFiltration)

namespace Mei.UniversalEnvelopingAlgebra

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ)
  [DecidableEq Γ] [GradedLieAlgebra ℒ]
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "F" => degreeFiltration ℒ d hneg
/-- Restrict the scalar algebra through the rational structure on the coefficient ring. -/
local instance rationalEnvelopingAlgebra : Algebra ℚ U :=
  Algebra.compHom U (algebraMap ℚ R)

local notation "hΔ" =>
  TauCeti.UniversalEnvelopingAlgebra.degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg
local notation "hε" =>
  TauCeti.UniversalEnvelopingAlgebra.counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg

/-- Exponential coordinates for the subgroup of completed group-like units. -/
noncomputable def completedPrimitiveExpUnitsEquiv
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) :
    {x : (F).completionIdeal 1 // IsCompletedPrimitive ℒ d hneg x} ≃
      completedGroupLikeSubgroup ℒ d hneg :=
  ((F).completedExpPrimitiveEquiv R hΔ hε (counitKernel ℒ d hneg hpos)).trans
    ((Equiv.subtypeEquivRight fun u =>
      (mem_completedGroupLikeSubmonoid ℒ d hneg u).symm).trans
        (completedGroupLikeEquivUnits ℒ d hneg hpos).toEquiv)

/-- The subgroup-valued exponential has the usual completed exponential as value. -/
@[simp]
theorem coe_completedPrimitiveExpUnitsEquiv
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (x : {x : (F).completionIdeal 1 // IsCompletedPrimitive ℒ d hneg x}) :
    ((completedPrimitiveExpUnitsEquiv ℒ d hneg hpos x).val : (F).completion) =
      (F).completedExp x.val := by
  simp [completedPrimitiveExpUnitsEquiv]

/-- The inverse exponential coordinate is the completed logarithm. -/
@[simp]
theorem coe_completedPrimitiveExpUnitsEquiv_symm
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (u : completedGroupLikeSubgroup ℒ d hneg) :
    (((completedPrimitiveExpUnitsEquiv ℒ d hneg hpos).symm u).val : (F).completion) =
      (F).completedLog ⟨u.val,
        TauCeti.AlgFiltration.IsCompletedGroupLike.sub_one_mem (counitKernel ℒ d hneg hpos)
          ((mem_completedGroupLikeSubgroup ℒ d hneg _).mp u.property)⟩ := by
  simp [completedPrimitiveExpUnitsEquiv]

/-- Negating a primitive exponential coordinate gives the inverse group-like unit. -/
theorem completedPrimitiveExpUnitsEquiv_neg
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (x : {x : (F).completionIdeal 1 // IsCompletedPrimitive ℒ d hneg x}) :
    completedPrimitiveExpUnitsEquiv ℒ d hneg hpos ⟨-x.val, x.property.neg ℒ d hneg⟩ =
      (completedPrimitiveExpUnitsEquiv ℒ d hneg hpos x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_completedPrimitiveExpUnitsEquiv,
    Subgroup.coe_one, Units.val_one]
  exact (F).completedExp_neg_mul_completedExp x.val

end Mei.UniversalEnvelopingAlgebra
