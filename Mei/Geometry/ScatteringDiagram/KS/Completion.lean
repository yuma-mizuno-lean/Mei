/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Geometry.ScatteringDiagram.KS.Completion
public import Mei.Geometry.Convex.Polyhedron.CommonPath

/-!
# Completed KS diagrams and transport

A `CompletedDiagram` labels a sequence of finite conical complexes. Successive
cutoffs agree on common admissible vertex lists after projecting the labels;
the complexes need not stabilize or refine one another. All-order paths use
`CommonWallComplement`, so that each segment is admissible separately at every
cutoff. Their finite products assemble to the existing completed BCH group.

For a diagram consistent at every order, transport between common allowed
points is independent of the all-order path and projects to the product on
any finite-order admissible path. Common paths exist by the countable-family
Baire argument. In particular, both degree points are allowed at all orders.

This follows the compatible finite-diagram description in Tom Bridgeland,
*Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416), Definition 2.3 and §§2.9–2.11.
It uses `KSComplex`, `FiniteWallDiagram.pathProduct`,
`CommonWallComplement.exists_length_eq_two` and the compatible-family carrier
`TauCeti.completedGroup` obtained from Mathlib's `GrpCat.sectionsSubgroup`.
-/

public section

open TauCeti (CommonWallComplement)

open TauCeti (KSComplex)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath)

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

open Set Mei.Convex

namespace TauCeti.KSComplex

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k : ℕ} (D : KSComplex s d ℒ C k)

/-- Forgetting the grading does not change the path product. -/
theorem toMeiDiagram_pathProduct
    {x y : WallComplement (fun P : C.walls => (P : Set V))} (p : AdmissiblePLPath x y) :
    D.toMeiDiagram.pathProduct p = D.toFiniteWallDiagram.pathProduct p := by
  rw [Mei.FiniteWallDiagram.pathProduct_def, pathProduct_toFiniteWallDiagram]
  simp only [show D.toMeiDiagram.label = D.label from funext D.toMeiDiagram_label,
    show D.toMeiDiagram.normal = _ from funext D.toMeiDiagram_normal]

/-- Consistency of a finite KS complex can be checked after forgetting the grading. -/
theorem consistent_toMeiDiagram_iff :
    D.toMeiDiagram.Consistent ↔ D.toFiniteWallDiagram.IsConsistent := by
  rw [Mei.FiniteWallDiagram.consistent_iff_loops,
    TauCeti.FiniteWallDiagram.isConsistent_iff_pathProduct_eq_one]
  simp only [toMeiDiagram_pathProduct]

end TauCeti.KSComplex

namespace Mei

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (C : ℕ → FinitePolyhedralComplex h)

/-- A sequence of KS complexes agreeing at successive orders on every common
admissible vertex list. No stabilization or refinement of the complexes is required. -/
structure CompletedDiagram where
  /-- The finite KS diagram at each cutoff. -/
  diagram : ∀ k, KSComplex s d ℒ (C k) k
  /-- Projecting a higher product agrees with the lower product on a common path. -/
  compatible : ∀ k
    {x y : WallComplement (fun P : (C k).walls => (P : Set V))}
    {x' y' : WallComplement (fun P : (C (k + 1)).walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      (d.truncationMap ℒ (Nat.le_succ k)).bchGroupMap
        ((diagram (k + 1)).toMeiDiagram.pathProduct q) =
          (diagram k).toMeiDiagram.pathProduct p

namespace CompletedDiagram

variable {s d ℒ C}

/-- The finite KS diagrams determine a completed diagram. -/
@[ext]
theorem ext {D E : CompletedDiagram s d ℒ C}
    (hdiagram : D.diagram = E.diagram) : D = E := by
  cases D
  cases E
  cases hdiagram
  rfl

/-- A point off every wall at every cutoff. The geometry depends only on the
sequence of complexes, so the same path types can be used for different labels. -/
abbrev Point (C : ℕ → FinitePolyhedralComplex h) :=
  CommonWallComplement (fun k => fun P : (C k).walls => (P : Set V))

variable (D : CompletedDiagram s d ℒ C)

omit [DecidableEq N] in
/-- Common allowed endpoints admit a single path admissible at every order. -/
theorem exists_path (x y : Point C) : Nonempty (Quiver.Path x y) := by
  classical
  let := h.finiteDimensional
  obtain ⟨p, _⟩ := CommonWallComplement.exists_length_eq_two
    (fun k P => (C k).isConvexPolyhedron ((C k).mem_cells_of_mem_walls P.property))
    (fun k P => (C k).finrank_direction_add_one_of_mem_walls P.property) x y
  exact ⟨p⟩

/-- Bundle the fixed sequence of complexes with its labellings for Tau Ceti. -/
@[expose]
def toTauCeti : TauCeti.CompletedDiagram s d ℒ where
  complex := C
  level := D.diagram
  compatible k _ _ _ _ p q hpq := by
    rw [TauCeti.KSComplex.pathProduct_truncate, TauCeti.BCHGroup.truncationMap_eq_map]
    have he := D.compatible k p q hpq
    rw [LieHom.bchGroupMap_eq_map, TauCeti.KSComplex.toMeiDiagram_pathProduct,
      TauCeti.KSComplex.toMeiDiagram_pathProduct] at he
    exact he

/-- Fix the sequence of complexes of a bundled diagram. -/
@[expose]
def ofTauCeti (E : TauCeti.CompletedDiagram s d ℒ) : CompletedDiagram s d ℒ E.complex where
  diagram := E.level
  compatible k {_ _ _ _} p q hpq := by
    rw [TauCeti.KSComplex.toMeiDiagram_pathProduct,
      TauCeti.KSComplex.toMeiDiagram_pathProduct, LieHom.bchGroupMap_eq_map]
    have he := E.compatible k p q hpq
    rw [TauCeti.KSComplex.pathProduct_truncate, TauCeti.BCHGroup.truncationMap_eq_map] at he
    exact he

@[simp]
theorem toTauCeti_ofTauCeti (E : TauCeti.CompletedDiagram s d ℒ) :
    (ofTauCeti E).toTauCeti = E := (rfl)

@[simp]
theorem ofTauCeti_toTauCeti : ofTauCeti D.toTauCeti = D := (rfl)

/-- The degree point is allowed simultaneously at all cutoffs. -/
@[expose]
def degreePoint : Point C := D.toTauCeti.degreePoint

@[simp]
theorem degreePoint_val : D.degreePoint.val = s.degreePoint d := D.toTauCeti.degreePoint_val

/-- The negative degree point is also allowed simultaneously at all cutoffs. -/
@[expose]
def negDegreePoint : Point C := D.toTauCeti.negDegreePoint

@[simp]
theorem negDegreePoint_val : D.negDegreePoint.val = -s.degreePoint d :=
  D.toTauCeti.negDegreePoint_val

variable {x y z : Point C}

/-- The complete path product, with the first crossing rightmost. -/
@[expose]
def pathProduct (p : Quiver.Path x y) : d.completedBCHGroup ℒ := D.toTauCeti.pathProduct p

/-- Projection recovers exactly the existing geometric finite-order product. -/
@[simp]
theorem projection_pathProduct (k : ℕ) (p : Quiver.Path x y) :
    TauCeti.CompletedGroup.projection k (D.pathProduct p) =
      (D.diagram k).toMeiDiagram.pathProduct
        ((CommonWallComplement.projectPrefunctor k).mapPath p) := by
  rw [TauCeti.KSComplex.toMeiDiagram_pathProduct]
  exact D.toTauCeti.projection_pathProduct k p

@[simp]
theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : Quiver.Path x x) = 1 :=
  D.toTauCeti.pathProduct_nil

/-- Concatenation puts the later path's product on the left. -/
@[simp]
theorem pathProduct_comp (p : Quiver.Path x y) (q : Quiver.Path y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p :=
  D.toTauCeti.pathProduct_comp p q

/-- Reversal inverts the complete path product. -/
@[simp]
theorem pathProduct_reverse (p : Quiver.Path x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ :=
  D.toTauCeti.pathProduct_reverse p

/-- Consistency of a completed diagram is consistency at every finite order. -/
def Consistent : Prop := ∀ k, (D.diagram k).toMeiDiagram.Consistent

/-- The finite-order characterization of completed consistency. -/
theorem consistent_iff : D.Consistent ↔
    ∀ k, (D.diagram k).toMeiDiagram.Consistent := Iff.rfl

variable {D}

/-- Consistency of the same labellings on the bundled sequence. -/
theorem Consistent.toTauCeti (hD : D.Consistent) : D.toTauCeti.IsConsistent :=
  D.toTauCeti.isConsistent_iff.mpr fun k =>
    (D.diagram k).consistent_toMeiDiagram_iff.mp (hD k)

/-- Finite-order consistency makes complete products depend only on endpoints. -/
theorem Consistent.pathProduct_eq (hD : D.Consistent) (p q : Quiver.Path x y) :
    D.pathProduct p = D.pathProduct q := by
  exact hD.toTauCeti.pathProduct_eq p q

variable (D)

/-- Endpoint transport in a diagram consistent at every order. -/
@[expose]
def transport (hD : D.Consistent) (x y : Point C) : d.completedBCHGroup ℒ :=
  hD.toTauCeti.transport x y

/-- Transport equals the complete product on any all-order admissible path. -/
theorem transport_eq_pathProduct (hD : D.Consistent) (p : Quiver.Path x y) :
    D.transport hD x y = D.pathProduct p := by
  exact (hD.toTauCeti.pathProduct_eq_transport p).symm

/-- At a finite cutoff, transport can be computed with any admissible path,
including one that is not admissible at the other orders. -/
theorem projection_transport (hD : D.Consistent) (k : ℕ)
    (p : AdmissiblePLPath (CommonWallComplement.project x k)
      (CommonWallComplement.project y k)) :
    TauCeti.CompletedGroup.projection k (D.transport hD x y) =
      (D.diagram k).toMeiDiagram.pathProduct p := by
  rw [TauCeti.KSComplex.toMeiDiagram_pathProduct]
  exact hD.toTauCeti.projection_transport k p

@[simp]
theorem transport_self (hD : D.Consistent) (x : Point C) : D.transport hD x x = 1 := by
  exact hD.toTauCeti.transport_self

/-- Transport composes in traversal order. -/
theorem transport_comp (hD : D.Consistent) (x y z : Point C) :
    D.transport hD x z = D.transport hD y z * D.transport hD x y := by
  exact hD.toTauCeti.transport_mul_transport.symm

/-- Interchanging the endpoints inverts transport. -/
theorem transport_swap (hD : D.Consistent) (x y : Point C) :
    D.transport hD y x = (D.transport hD x y)⁻¹ := by
  exact hD.toTauCeti.transport_symm

end CompletedDiagram
end Mei
