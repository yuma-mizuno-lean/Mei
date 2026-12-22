/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Action.Basic
public import Mei.Geometry.ScatteringDiagram.WallSpace.Group
public import Mei.Algebra.Lie.Filtered.BCH

/-!
# Wall actions on tangent coefficients

An action is wall-annihilating if a homogeneous wall element kills a homogeneous
coefficient whenever its normal vanishes on that coefficient's geometric degree.
The same holds for the supported-ray sum. Consequently finite wall exponentials
and completed wall labels fix such coefficients, including every coefficient of
zero geometric direction.

The condition is independent of the graded-action condition and applies to Lie
modules as well as coefficient algebras. Exponential component statements require
a nilpotent acting endomorphism. For a filtration-raising action, the finite
quotient actions are nilpotent and completed wall labels fix the coefficient
images in the completion.

The annihilation condition is from Travis Mandel, *Scattering diagrams, theta
functions, and refined tropical curve counts*, §2.1 (arXiv:1503.06183).
-/

public section

open TauCeti (SupportedRay)

open TauCeti (DirectedWallSpaces)

namespace Mei

export TauCeti (IsWallAnnihilating)

end Mei

namespace TauCeti.DirectedWallSpaces

open Mei

variable {Γ Λ R L M : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}

variable (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M)
  [IsWallAnnihilating H 𝒜] {d : TauCeti.PositiveDegrees Γ}

section Filtered

variable [LieModule R L M] [Algebra ℚ R]
  [DecidableEq Γ] [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]
  (F : ModuleFiltration R M) [IsFiltrationRaising d ℒ F.submodule]

/-- The coefficient quotient inherits rational scalars from the scalar ring. -/
local instance quotientRatModule (k : ℕ) : Module ℚ (F.quotient k) :=
  Module.compHom (F.quotient k) (algebraMap ℚ R)

/-- Finite wall exponentials fix tangent homogeneous coefficients in every
coefficient quotient, even when the logarithm has several degrees on its ray. -/
theorem truncatedExpLieAction_mk_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {k : ℕ} {x : d.truncatedLie ℒ k}
    (hx : x ∈ H.truncatedRayLieSubalgebra w m k)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    F.truncatedExpLieAction d ℒ k x (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk a := by
  rw [ModuleFiltration.truncatedExpLieAction_apply]
  apply Module.End.exp_apply_of_apply_eq_zero _
    ⟨k + 1, d.truncatedLieAction_pow_eq_zero ℒ F.submodule F.antitone F.zero_eq_top k x⟩
  obtain ⟨y, hy, rfl⟩ := (H.mem_truncatedRayLieSubalgebra w m k x).mp hx
  rw [LieIdeal.mkQ_apply, PositiveDegrees.truncatedLieAction_mk,
    PositiveDegrees.quotientLieAction_mk,
    H.lie_eq_zero_of_mem_raySubmodule_of_normal_apply_eq_zero 𝒜 hy ha hm]
  exact Submodule.Quotient.mk_zero _

variable [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- A completed wall label fixes the image of each homogeneous coefficient
tangent to its normal. No separatedness assumption on the original module is needed. -/
theorem completedBCHAction_of_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ H.wallGroupOver w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    F.completedBCHAction d ℒ g (F.of a) = F.of a := by
  apply F.completion_ext
  intro k
  rw [ModuleFiltration.projection_completedBCHAction, ModuleFiltration.projection_of]
  exact (F.truncatedBCHAction_apply d ℒ k (TauCeti.CompletedGroup.projection k g)
    (Submodule.Quotient.mk a)).trans
      (H.truncatedExpLieAction_mk_eq_self_of_normal_eq_zero 𝒜 F
        ((H.mem_wallGroup w m g).mp hg k) ha hm)

/-- Every ordinary wall label fixes homogeneous coefficients of zero geometric direction. -/
theorem completedBCHAction_of_eq_self_of_direction_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ H.wallGroupOver w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hp : ρ p = 0) :
    F.completedBCHAction d ℒ g (F.of a) = F.of a :=
  H.completedBCHAction_of_eq_self_of_normal_eq_zero 𝒜 F hg ha (by simp [hp])

end Filtered

end TauCeti.DirectedWallSpaces
