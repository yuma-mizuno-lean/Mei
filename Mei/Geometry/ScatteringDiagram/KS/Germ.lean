/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.Germ
public import Mei.Geometry.ScatteringDiagram.KS.Equivalence

/-!
# Local compatibility of KS labels

Equivalence identifies labels at common regular wall points, independently of
consistency. All KS coorientations are positive on the degree point, so their
local labels compare without a sign choice. A regular wall point absent from an
equivalent diagram has identity label.

In a completed diagram, these statements identify the projected labels at
any two cutoffs even when the underlying complexes are unrelated. They also
show that a higher-order wall absent at a lower cutoff has trivial
projection there. This is the local compatibility needed to assemble indexed
representatives from finite KS labels.

The argument uses `FiniteWallDiagram.Equivalent.label_eq` and
`FiniteWallDiagram.Equivalent.label_eq_one`, together with
`KSSpace.normal_degreePoint_pos`. It follows the regular-wall test in
Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
Definition 2.3 and §§2.9–2.11 (arXiv:1603.00416v4).
-/

open TauCeti (KSSpace)
open TauCeti (singularSupport)

public noncomputable section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (PositiveDegrees IsPositiveGrading)

open Set Mei.Convex

open Mei

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

namespace TauCeti.KSComplex

variable {C C' : FinitePolyhedralComplex h} {k : ℕ}
  (D : KSComplex s d ℒ C k) (E : KSComplex s d ℒ C' k)

/-- Equivalent KS complexes have equal labels at common regular wall points.
The supported rays and coorienting degrees need not be chosen identically. -/
theorem label_eq_of_equivalent
    (hDE : D.toFiniteWallDiagram.Equivalent E.toFiniteWallDiagram)
    (P : C.walls) (Q : C'.walls) {θ : V}
    (hθP : θ ∈ (P : Set V)) (hθQ : θ ∈ (Q : Set V))
    (hθD : θ ∉ singularSupport (fun S : C.walls => (S : Set V)))
    (hθE : θ ∉ singularSupport (fun S : C'.walls => (S : Set V))) :
    D.label P = E.label Q := by
  simpa only [toFiniteWallDiagram_label] using
    hDE.label_eq P Q hθP hθQ hθD hθE
      (D.toFiniteWallDiagram_normal_degreePoint_pos P)
      (E.toFiniteWallDiagram_normal_degreePoint_pos Q)

/-- A regular KS wall missing from an equivalent complex has identity label. -/
theorem label_eq_one_of_equivalent
    (hDE : D.toFiniteWallDiagram.Equivalent E.toFiniteWallDiagram)
    (P : C.walls) {θ : V} (hθP : θ ∈ (P : Set V))
    (hθD : θ ∉ singularSupport (fun S : C.walls => (S : Set V)))
    (hθE : ∀ Q : C'.walls, θ ∉ (Q : Set V)) : D.label P = 1 := by
  simpa only [toFiniteWallDiagram_label] using
    hDE.label_eq_one P hθP hθD hθE

end TauCeti.KSComplex

namespace Mei.CompletedDiagram

variable {C : ℕ → FinitePolyhedralComplex h} (D : CompletedDiagram s d ℒ C)

/-- Labels at common regular wall points in any two levels agree after
projection, without a consistency assumption. -/
theorem truncation_label_eq {k l : ℕ} (hkl : k ≤ l)
    (P : (C k).walls) (Q : (C l).walls) {θ : V}
    (hθP : θ ∈ (P : Set V)) (hθQ : θ ∈ (Q : Set V))
    (hθP_reg : θ ∉ singularSupport (fun S : (C k).walls => (S : Set V)))
    (hθQ_reg : θ ∉ singularSupport (fun S : (C l).walls => (S : Set V))) :
    (d.truncationMap ℒ hkl).bchGroupMap ((D.diagram l).label Q) =
      (D.diagram k).label P := by
  simpa only [TauCeti.KSComplex.truncate_label, TauCeti.BCHGroup.truncationMap_eq_map,
    LieHom.bchGroupMap_eq_map] using
    TauCeti.KSComplex.label_eq_of_equivalent _ _ (D.equivalent_truncate hkl)
      Q P hθQ hθP hθQ_reg hθP_reg

/-- If a regular point of a level-`l` wall lies on no wall of level `k ≤ l`,
the projected label of that wall to level `k` is the identity. -/
theorem truncation_label_eq_one {k l : ℕ} (hkl : k ≤ l)
    (Q : (C l).walls) {θ : V} (hθQ : θ ∈ (Q : Set V))
    (hθQ_reg : θ ∉ singularSupport (fun S : (C l).walls => (S : Set V)))
    (hθP : ∀ P : (C k).walls, θ ∉ (P : Set V)) :
    (d.truncationMap ℒ hkl).bchGroupMap ((D.diagram l).label Q) = 1 := by
  simpa only [TauCeti.KSComplex.truncate_label, TauCeti.BCHGroup.truncationMap_eq_map,
    LieHom.bchGroupMap_eq_map] using
    TauCeti.KSComplex.label_eq_one_of_equivalent _ _ (D.equivalent_truncate hkl) Q hθQ hθQ_reg hθP

end Mei.CompletedDiagram
