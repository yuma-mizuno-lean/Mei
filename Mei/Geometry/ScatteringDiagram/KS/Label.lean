/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Transport

/-!
# Recovering wall labels from chamber transport

At every regular point of a wall of a consistent completed KS diagram, its
finite-order label is the middle sign factor of the positive-to-negative
chamber transport. The complexes may vary arbitrarily with the cutoff. No
finite generation, saturation or genericity with respect to the degree
hyperplanes is required.

Regularity puts the point in the relative interior of its wall. Apply
`TauCeti.KSComplex.IsConsistent.label_eq_middle_sign_factor` after projecting transport.
This is the local label recovery in Tom Bridgeland,
*Scattering diagrams, Hall algebras and stability conditions*, §3.4,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416).
-/

public section

open TauCeti (KSComplex)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti.CompletedGroup (projection)

open TauCeti (singularSupport)

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

open Set

namespace Mei.CompletedDiagram

open TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : ℕ → FinitePolyhedralComplex h} (D : CompletedDiagram s d ℒ C)

/-- The finite label at a regular wall point is the middle sign factor of the
transport from the positive degree point to the negative one. -/
theorem label_eq_signFactorizationEquiv_symm_zero (hD : D.Consistent) (k : ℕ)
    (P : (C k).walls) {θ : V} (hθP : θ ∈ (P : Set V))
    (hθ : θ ∉ singularSupport (fun Q : (C k).walls => (Q : Set V))) :
    (D.diagram k).label P =
      ((signFactorizationEquiv d ℒ (s.evaluation θ) k).symm
        (projection k (D.transport hD D.degreePoint D.negDegreePoint)) .zero :
          d.truncatedGroup ℒ k) := by
  have he := hD.toTauCeti.level_label_eq_projection_middle_sign_factor (k := k) P
    (TauCeti.mem_intrinsicInterior_of_notMem_singularSupport (i := P) hθP hθ)
  rw [TauCeti.PositiveDegrees.projection_completedSignFactorizationEquiv_symm] at he
  exact he

end Mei.CompletedDiagram
