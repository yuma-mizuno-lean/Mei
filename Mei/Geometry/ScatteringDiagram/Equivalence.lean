/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.Restriction
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Equivalence

/-!
# Equivalence of finite wall diagrams

Two diagrams are equivalent if their products agree on every polygonal vertex
list admissible for both wall families. The complexes can differ. Equivalence
is transitive even when a test path's vertices lie on walls of the intermediate
diagram: perturb the whole list into general position for all three families,
preserving the crossing words in the two original diagrams.

Pass from chosen normals to coorientation rays with `FiniteWallDiagram.toTauCeti`.
Tau Ceti supplies transitivity and invariance of consistency on these diagrams.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Set Mei.Convex

namespace Mei.FiniteWallDiagram

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {C C' C'' : FinitePolyhedralComplex h} {H K : Type*} [Group H] [Group K]

/-- Products depend on the ambient vertex list, independently of the proofs
of admissibility and of the endpoint presentations. -/
theorem pathProduct_eq_of_vertices_eq (D : FiniteWallDiagram C H)
    {x y x' y' : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.pathProduct p = D.pathProduct q := by
  simpa only [toTauCeti_pathProduct] using D.toTauCeti.pathProduct_eq_of_vertices_eq p q hpq

/-- Agreement on every geometric polygonal path admissible for both diagrams.
The equality of ambient vertex lists includes the endpoints and all segments. -/
def Equivalent (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H) : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
    ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      D.pathProduct p = E.pathProduct q

/-- The common-vertex-list characterization of diagram equivalence. -/
theorem equivalent_def (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H) :
    D.Equivalent E ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄
        (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
        p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
          D.pathProduct p = E.pathProduct q := Iff.rfl

/-- Common-path equivalence ignores the choice of coorientation representatives. -/
theorem equivalent_toTauCeti_iff (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H) :
    D.toTauCeti.Equivalent E.toTauCeti ↔ D.Equivalent E := by
  simp only [TauCeti.FiniteWallDiagram.equivalent_iff, equivalent_def, toTauCeti_pathProduct]

/-- Every finite wall diagram is equivalent to itself. -/
@[refl]
theorem Equivalent.refl (D : FiniteWallDiagram C H) : D.Equivalent D := by
  intro x y x' y' p q hpq
  exact D.pathProduct_eq_of_vertices_eq p q hpq

variable {D : FiniteWallDiagram C H} {E : FiniteWallDiagram C' H}
  {F : FiniteWallDiagram C'' H}

/-- Agreement on common paths is symmetric. -/
@[symm]
theorem Equivalent.symm (hDE : D.Equivalent E) : E.Equivalent D := by
  intro x y x' y' p q hpq
  exact (hDE q p hpq.symm).symm

/-- Equivalence is transitive, with no common-admissibility assumption on the
test path for the intermediate diagram. -/
@[trans]
theorem Equivalent.trans (hDE : D.Equivalent E) (hEF : E.Equivalent F) :
    D.Equivalent F := by
  exact (equivalent_toTauCeti_iff D F).mp
    (((equivalent_toTauCeti_iff D E).mpr hDE).trans ((equivalent_toTauCeti_iff E F).mpr hEF))

/-- Relabelling preserves equivalence. -/
theorem Equivalent.relabel (hDE : D.Equivalent E) (f : H →* K) :
    (D.relabel f).Equivalent (E.relabel f) := by
  intro x y x' y' p q hpq
  simpa only [pathProduct_relabel] using congrArg f (hDE p q hpq)

/-- Consistency is preserved by equivalence, including loops whose basepoint
lies on a wall of the other diagram. -/
theorem Equivalent.consistent (hDE : D.Equivalent E) (hc : D.Consistent) : E.Consistent := by
  exact E.consistent_toTauCeti_iff.mp
    (((equivalent_toTauCeti_iff D E).mpr hDE).isConsistent (D.consistent_toTauCeti_iff.mpr hc))

/-- Equivalent diagrams have the same consistency behavior. -/
theorem Equivalent.consistent_iff (hDE : D.Equivalent E) : D.Consistent ↔ E.Consistent :=
  ⟨hDE.consistent, hDE.symm.consistent⟩

/-- Injective homomorphisms of labels reflect equivalence. -/
theorem equivalent_relabel_iff (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H)
    (f : H →* K) (hf : Function.Injective f) :
    (D.relabel f).Equivalent (E.relabel f) ↔ D.Equivalent E := by
  constructor
  · intro hDE x y x' y' p q hpq
    apply hf
    simpa only [pathProduct_relabel] using hDE p q hpq
  · exact fun hDE => hDE.relabel f

/-- Changing positive scales of coorientations gives an equivalent diagram. -/
theorem equivalent_rescale (D : FiniteWallDiagram C H) (r : C.walls → ℝ)
    (hr : ∀ P, 0 < r P) : D.Equivalent (D.rescale r hr) := by
  intro x y x' y' p q hpq
  simpa only [pathProduct_rescale] using D.pathProduct_eq_of_vertices_eq p q hpq

/-- Reversing coorientations and labels together gives an equivalent diagram. -/
theorem equivalent_reorient (D : FiniteWallDiagram C H) (s : C.walls → Bool) :
    D.Equivalent (D.reorient s) := by
  intro x y x' y' p q hpq
  simpa only [pathProduct_reorient] using D.pathProduct_eq_of_vertices_eq p q hpq

/-- Deleting identity-labelled walls gives an equivalent diagram, in particular
when restricting to a subcomplex containing every nonidentity wall. -/
theorem equivalent_restrict (D : FiniteWallDiagram C H) (hW : C'.walls ⊆ C.walls)
    (hlabel : ∀ P : C.walls, P.val ∉ C'.walls → D.label P = 1) :
    D.Equivalent (D.restrict hW) := by
  rw [← equivalent_toTauCeti_iff, toTauCeti_restrict]
  exact D.toTauCeti.equivalent_restrict hW (by simpa [toTauCeti] using hlabel)

end Mei.FiniteWallDiagram
