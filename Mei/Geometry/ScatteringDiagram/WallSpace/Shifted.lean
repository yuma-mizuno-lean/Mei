/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.WallSpace.Action
public import Mei.Algebra.Lie.Graded.Shifted.Basic
public import Mei.LinearAlgebra.GradedModule.Shifted.Component
public import Mei.LinearAlgebra.GradedModule.Shifted.Quotient

/-!
# Tangent components of completed shifted wall actions

A wall label preserves every homogeneous coefficient component whose degree is
annihilated by its normal. This holds on finite shifted quotients and on arbitrary
completed shifted coefficients, even when the wall logarithm has infinitely many
homogeneous terms. In particular, a homogeneous input cannot acquire a distinct
output degree with zero geometric direction. Such components can therefore be
handled separately in recursions for broken-line coefficients. Homogeneous
quotient classes tangent to the wall are fixed, with normal degree computed
after adding the ambient shift.

The finite comparison uses
`DirectedWallSpaces.decompose_lie_eq_zero_of_mem_raySubmodule_of_normal_apply_eq_zero`
and Mathlib's `Module.End.commute_exp_left_of_commute`. The completed comparison
uses the existing shifted component maps and the levelwise BCH action. The
annihilation condition and its application to zero-direction coefficients follow
Travis Mandel, *Scattering diagrams, theta functions, and refined tropical curve
counts*, §2.1 and the proof of Theorem 2.14 (arXiv:1503.06183v5).
-/

public section

open TauCeti (SupportedRay)

open TauCeti (DirectedWallSpaces)

noncomputable section

namespace TauCeti.DirectedWallSpaces

open Mei

variable {Γ Λ R L M : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [DecidableEq Γ] {ρ : Γ →+ Λ} {d : TauCeti.PositiveDegrees Γ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ) (ℳ : Γ → Submodule R M)
  [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℳ]
  [IsWallAnnihilating H ℳ] (p : Γ)

/-- A finite wall exponential preserves each retained shifted component tangent
to its normal. The coefficient input may contain several homogeneous degrees. -/
theorem shiftedQuotientComponent_truncatedExpLieAction_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {k : ℕ} {x : d.truncatedLie ℒ k}
    (hx : x ∈ H.truncatedRayLieSubalgebra w m k) {q : Γ}
    (hq : m (ρ q) = 0) (hk : d.degree (q - p) ≤ k)
    (a : (d.shiftedLieFiltrationM ℒ ℳ p).quotient k) :
    d.shiftedQuotientComponent ℳ p q k hk
        ((d.shiftedLieFiltrationM ℒ ℳ p).truncatedExpLieAction d ℒ k x a) =
      d.shiftedQuotientComponent ℳ p q k hk a := by
  let F := d.shiftedLieFiltrationM ℒ ℳ p
  let f := d.shiftedQuotientComponent ℳ p q k hk
  let : Module ℚ (F.quotient k) := Module.compHom _ (algebraMap ℚ R)
  let : Module ℚ (ℳ q) := Module.compHom _ (algebraMap ℚ R)
  have hf : (0 : Module.End R (ℳ q)).comp f =
      f.comp (d.truncatedLieAction ℒ F.submodule F.antitone F.zero_eq_top k x) := by
    apply LinearMap.ext
    intro b
    obtain ⟨y, hy, rfl⟩ := (H.mem_truncatedRayLieSubalgebra w m k x).mp hx
    obtain ⟨b, rfl⟩ := (F.submodule (k + 1)).mkQ_surjective b
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LieIdeal.mkQ_apply,
      PositiveDegrees.truncatedLieAction_mk, Submodule.mkQ_apply,
      PositiveDegrees.quotientLieAction_mk]
    have hb := d.shiftedQuotientComponent_mk ℳ p q k hk
      (⁅y, b⁆ : d.shiftedLieSubmodule ℒ ℳ p)
    rw [LieSubmodule.coe_bracket] at hb
    exact (hb.trans
      (H.decompose_lie_eq_zero_of_mem_raySubmodule_of_normal_apply_eq_zero ℳ hy hq (b : M))).symm
  have he := LinearMap.congr_fun
    (Module.End.commute_exp_left_of_commute
      ⟨k + 1, d.truncatedLieAction_pow_eq_zero ℒ F.submodule F.antitone F.zero_eq_top k x⟩
      IsNilpotent.zero hf) a
  simpa only [ModuleFiltration.truncatedExpLieAction_apply, IsNilpotent.exp_zero,
    LinearMap.comp_apply, one_apply_eq_self] using he.symm

variable [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- A completed wall label preserves every tangent homogeneous component of an
arbitrary completed shifted coefficient, without a finite logarithm hypothesis. -/
theorem shiftedHomogeneousComponent_completedBCHAction_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ H.wallGroupOver w m) {q : Γ} (hq : m (ρ q) = 0)
    (a : d.ShiftedCompletion ℳ p) :
    d.shiftedHomogeneousComponent ℳ p q
        ((d.shiftedLieFiltrationM ℒ ℳ p).completedBCHAction d ℒ g a) =
      d.shiftedHomogeneousComponent ℳ p q a := by
  let F := d.shiftedLieFiltrationM ℒ ℳ p
  let k := (d.degree (q - p)).toNat
  let gk : TauCeti.BCHGroup (d.truncatedLie ℒ k) := TauCeti.CompletedGroup.projection k g
  have hk : d.degree (q - p) ≤ k := Int.self_le_toNat _
  have hp : F.projection k (F.completedBCHAction d ℒ g a) =
      F.truncatedExpLieAction d ℒ k (TauCeti.BCHGroup.log gk) (F.projection k a) :=
    (F.projection_completedBCHAction d ℒ g a k).trans
      (F.truncatedBCHAction_apply d ℒ k gk (F.projection k a))
  calc
    _ = d.shiftedQuotientComponent ℳ p q k hk
        (F.projection k (F.completedBCHAction d ℒ g a)) :=
      d.shiftedHomogeneousComponent_eq ℳ p q k hk _
    _ = d.shiftedQuotientComponent ℳ p q k hk (F.projection k a) := by
      rw [hp]
      exact H.shiftedQuotientComponent_truncatedExpLieAction_of_normal_eq_zero ℳ p
        ((H.mem_wallGroup w m g).mp hg k) hq hk _
    _ = _ := (d.shiftedHomogeneousComponent_eq ℳ p q k hk a).symm

/-- No off-diagonal component of a homogeneous coefficient can enter a degree
of zero geometric direction under a completed wall action. The shift `p` is
independent of both the input and the output degree. -/
theorem shiftedHomogeneousComponent_completedBCHAction_eq_zero_of_direction_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ H.wallGroupOver w m) {r q : Γ} (hrq : r ≠ q) (hq : ρ q = 0)
    (a : shiftedSubmodule ℳ d.monoid p) (ha : (a : M) ∈ ℳ r) :
    d.shiftedHomogeneousComponent ℳ p q
        ((d.shiftedLieFiltrationM ℒ ℳ p).completedBCHAction d ℒ g
          ((d.shiftedFiltrationM ℳ p).of a)) = 0 := by
  rw [H.shiftedHomogeneousComponent_completedBCHAction_of_normal_eq_zero ℳ p hg
    (by simp [hq]), d.shiftedHomogeneousComponent_of]
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne ℳ ha hrq

end TauCeti.DirectedWallSpaces

namespace TauCeti.DirectedWallSpaces

open Mei

-- The finite internal-grading supplier takes its degree type in `Type`.
variable {Γ : Type} {Λ R L M : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [DecidableEq Γ] {ρ : Γ →+ Λ} {d : TauCeti.PositiveDegrees Γ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ) (ℳ : Γ → Submodule R M)
  [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℳ]
  [IsWallAnnihilating H ℳ] (p : Γ)

/-- A finite BCH wall action fixes a homogeneous quotient coefficient tangent
to the wall. Normal degree is evaluated after adding the ambient shift. -/
theorem shiftedBCHAction_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {k : ℕ} {g : d.truncatedGroup ℒ k}
    (hg : TauCeti.BCHGroup.log g ∈ H.truncatedRayLieSubalgebra w m k)
    {r : Γ} {a : (d.shiftedLieFiltrationM ℒ ℳ p).quotient k}
    (ha : a ∈ (d.shiftedQuotientGrading ℳ p k).piece r)
    (hr : m (ρ (p + r)) = 0) :
    (d.shiftedLieFiltrationM ℒ ℳ p).truncatedBCHAction d ℒ k g a = a := by
  let F := d.shiftedLieFiltrationM ℒ ℳ p
  obtain ⟨b, hb, rfl⟩ := (d.mem_shiftedQuotientGrading_iff ℳ p).mp ha
  rw [ModuleFiltration.truncatedBCHAction_apply]
  exact H.truncatedExpLieAction_mk_eq_self_of_normal_eq_zero
    (fun q => (ℳ q).comap (d.shiftedLieSubmodule ℒ ℳ p).incl.toLinearMap) F hg
    ((mem_shiftedGrading ℳ d.monoid p).mp hb) hr

end TauCeti.DirectedWallSpaces
