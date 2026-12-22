/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Completion
public import Mei.Geometry.ScatteringDiagram.Equivalence

/-!
# Detecting completed diagram equivalence by complete products

Two completed KS diagrams are equivalent when their finite products agree on
common admissible vertex lists at every order. Equivalently, their completed
products agree on every common all-order path. We transfer the criterion from
`TauCeti.CompletedDiagram` by identifying the products of the two finite presentations.

Truncating a higher level to any lower cutoff gives an equivalent finite diagram
(`CompletedDiagram.equivalent_truncate`).

No relation between the two sequences of complexes is required. In particular,
the complexes need not stabilize or refine one another, and neither diagram needs
to be consistent. The equivalence is the compatible finite-diagram equivalence in
Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416), Definition 2.3.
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

namespace Mei.CompletedDiagram

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C E : ℕ → FinitePolyhedralComplex h}
  (D : CompletedDiagram s d ℒ C) (F : CompletedDiagram s d ℒ E)

/-- A higher level, truncated to any lower cutoff, is equivalent to the lower
level on its own complex. No nesting of the complexes is required. -/
theorem equivalent_truncate {k l : ℕ} (hkl : k ≤ l) :
    ((D.diagram l).truncate hkl).toMeiDiagram.Equivalent
      (D.diagram k).toMeiDiagram := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkl
    simp only [TauCeti.KSComplex.truncate_refl]
    exact FiniteWallDiagram.Equivalent.refl _
  | succ l ih =>
    by_cases hle : k ≤ l
    · have hs : ((D.diagram (l + 1)).truncate (Nat.le_succ l)).toMeiDiagram.Equivalent
          (D.diagram l).toMeiDiagram := by
        rw [FiniteWallDiagram.equivalent_def]
        intro x y x' y' p q hpq
        rw [TauCeti.KSComplex.toMeiDiagram_truncate, FiniteWallDiagram.pathProduct_relabel]
        exact D.compatible l q p hpq.symm
      have ht := hs.relabel (d.truncationMap ℒ hle).bchGroupMap
      rw [← TauCeti.KSComplex.toMeiDiagram_truncate,
        ← TauCeti.KSComplex.toMeiDiagram_truncate, TauCeti.KSComplex.truncate_truncate] at ht
      exact ht.trans (ih hle)
    · obtain rfl : k = l + 1 := by omega
      simp only [TauCeti.KSComplex.truncate_refl]
      exact FiniteWallDiagram.Equivalent.refl _

/-- Completed diagrams are equivalent if their finite diagrams are equivalent
at each order: their actual geometric products agree on every vertex list
admissible for both finite diagrams. -/
def Equivalent : Prop :=
  ∀ k, (D.diagram k).toMeiDiagram.Equivalent (F.diagram k).toMeiDiagram

/-- The finite-order common-path characterization of completed equivalence. -/
theorem equivalent_iff : D.Equivalent F ↔
    ∀ k {x y : WallComplement (fun P : (C k).walls => (P : Set V))}
      {x' y' : WallComplement (fun P : (E k).walls => (P : Set V))}
      (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
      p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
        (D.diagram k).toMeiDiagram.pathProduct p =
          (F.diagram k).toMeiDiagram.pathProduct q :=
  forall_congr' fun _ => FiniteWallDiagram.equivalent_def _ _

variable {D F}

/-- Equivalent completed diagrams are consistent simultaneously. -/
theorem Equivalent.consistent_iff (hDF : D.Equivalent F) : D.Consistent ↔ F.Consistent := by
  rw [CompletedDiagram.consistent_iff, CompletedDiagram.consistent_iff]
  exact forall_congr' fun k => (hDF k).consistent_iff

/-- Bundling the two sequences preserves and reflects orderwise equivalence. -/
theorem equivalent_toTauCeti_iff : D.toTauCeti.Equivalent F.toTauCeti ↔ D.Equivalent F := by
  rw [TauCeti.CompletedDiagram.equivalent_iff, equivalent_iff]
  apply forall_congr'
  intro k
  rw [TauCeti.FiniteWallDiagram.equivalent_iff]
  simp only [TauCeti.KSComplex.toMeiDiagram_pathProduct]
  rfl

/-- Equivalent completed diagrams have equal products on common all-order paths. -/
theorem Equivalent.pathProduct_eq (hDF : D.Equivalent F)
    {x y : Point C} {x' y' : Point E} (p : Quiver.Path x y) (q : Quiver.Path x' y')
    (hpq : p.vertices.map CommonWallComplement.val =
      q.vertices.map CommonWallComplement.val) : D.pathProduct p = F.pathProduct q :=
  (equivalent_toTauCeti_iff.mpr hDF).pathProduct_eq p q hpq

variable (D F)

/-- Complete geometric products detect precisely orderwise equivalence.
Both directions compare the same ambient vertex lists, with separate admissibility
for each diagram. -/
theorem equivalent_iff_pathProduct_eq : D.Equivalent F ↔
    ∀ {x y : Point C} {x' y' : Point E} (p : Quiver.Path x y) (q : Quiver.Path x' y'),
      p.vertices.map CommonWallComplement.val = q.vertices.map CommonWallComplement.val →
        D.pathProduct p = F.pathProduct q := by
  rw [← equivalent_toTauCeti_iff, TauCeti.CompletedDiagram.equivalent_iff_pathProduct_eq]
  rfl

end Mei.CompletedDiagram
