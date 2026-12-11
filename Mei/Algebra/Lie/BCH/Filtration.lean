/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Completion
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Commutators in the degree filtration of completed BCH groups

The degree filtration of a completed positively graded BCH group satisfies
`[Fᵃ, Fᵇ] ≤ Fᵃ⁺ᵇ`. Thus an element born in degree `a` commutes with one born
in degree `b` at every order below `a + b`. In particular, the successive
filtration quotients are central, as needed for constructions by degree induction.

In finite Lie quotients, `commute_exp_mk_of_mem_degreeIdeal` says that elements of
`degreeIdeal ℒ a` and `degreeIdeal ℒ b` have commuting exponentials modulo
`degreeIdeal ℒ (a + b + 1)`. This specializes the vanishing-bracket criterion
`TauCeti.BCHGroup.commute_exp_of_lie_eq_zero` using the degree bound
`PositiveDegrees.lie_degreeIdeal_le`. Its completed counterpart,
`commutator_degreeFiltration_le`, bounds commutators at all filtration orders.
The original Lie algebra need not be nilpotent, and no freeness assumption is used.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading)

open scoped commutatorElement

namespace TauCeti.PositiveDegrees

open Mei

variable {N R L : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- Exponentials of terms above cutoffs `a` and `b` commute at order `a + b + 1`. -/
theorem commute_exp_mk_of_mem_degreeIdeal {a b : ℕ} {x y : L}
    (hx : x ∈ d.degreeIdeal ℒ a) (hy : y ∈ d.degreeIdeal ℒ b) :
    Commute (TauCeti.BCHGroup.exp ((d.degreeIdeal ℒ (a + b + 1)).mkQ x))
      (TauCeti.BCHGroup.exp ((d.degreeIdeal ℒ (a + b + 1)).mkQ y)) := by
  apply TauCeti.BCHGroup.commute_exp_of_lie_eq_zero
  rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  exact d.lie_degreeIdeal_le ℒ a b (LieSubmodule.lie_mem_lie hx hy)

/-- A representative of the logarithm at a higher order lies above cutoff `a`
exactly when the completed element vanishes at order `a`. -/
theorem mem_degreeIdeal_iff_of_mkQ_eq_log_projection {a k : ℕ} (hak : a ≤ k)
    (g : d.completedBCHGroup ℒ) {x : L}
    (hx : (d.degreeIdeal ℒ k).mkQ x =
      TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k) (TauCeti.CompletedGroup.projection k g)) :
    x ∈ d.degreeIdeal ℒ a ↔
      g ∈ TauCeti.CompletedGroup.degreeFiltration (d.bchTower ℒ) (a + 1) := by
  have hcompat :
      (d.truncationMap ℒ hak).bchGroupMap (TauCeti.CompletedGroup.projection k g) =
        TauCeti.CompletedGroup.projection a g :=
    d.bchGroupMap_projection ℒ hak g
  have hlog := congrArg (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ a)) hcompat
  rw [(d.truncationMap ℒ hak).log_bchGroupMap
    (TauCeti.CompletedGroup.projection k g), ← hx, LieIdeal.mkQ_apply, truncationMap_mk] at hlog
  rw [TauCeti.CompletedGroup.degreeFiltration_succ, MonoidHom.mem_ker]
  constructor
  · intro hx'
    exact (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ a)).injective
      (hlog.symm.trans (((d.degreeIdeal ℒ a).mkQ_eq_zero.mpr hx').trans
        (TauCeti.BCHGroup.log_one (L := d.truncatedLie ℒ a)).symm))
  · intro hg
    exact (d.degreeIdeal ℒ a).mkQ_eq_zero.mp
      (hlog.trans ((congrArg (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ a)) hg).trans
        (TauCeti.BCHGroup.log_one (L := d.truncatedLie ℒ a))))

/-- Every completed BCH element has strictly positive degree. -/
@[simp↓]
theorem degreeFiltration_one :
    TauCeti.CompletedGroup.degreeFiltration (d.bchTower ℒ) 1 = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨x, hx⟩ := (d.degreeIdeal ℒ 0).surjective_mkQ
    (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ 0) (TauCeti.CompletedGroup.projection 0 g))
  exact (d.mem_degreeIdeal_iff_of_mkQ_eq_log_projection ℒ le_rfl g hx).mp
    (by simp)

/-- Commuting with an arbitrary completed element raises the filtration order.
Consequently each successive filtration quotient is central in the corresponding
quotient of the completed group. -/
theorem commutator_top_degreeFiltration_le (k : ℕ) :
    ⁅(⊤ : Subgroup (d.completedBCHGroup ℒ)),
      TauCeti.CompletedGroup.degreeFiltration (d.bchTower ℒ) k⁆ ≤
        TauCeti.CompletedGroup.degreeFiltration (d.bchTower ℒ) (k + 1) := by
  simpa only [degreeFiltration_one, Nat.add_comm 1 k] using
    d.commutator_degreeFiltration_le ℒ 1 k

end TauCeti.PositiveDegrees
