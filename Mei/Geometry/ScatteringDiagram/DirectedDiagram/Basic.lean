/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Product
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath
import Mei.GroupTheory.CompletedGroup.Basic

/-!
# Directed diagrams and finite-order path products

A directed diagram is an indexed family of directed affine walls, only finitely
many of whose labels survive at each order. The active supports at a fixed order
therefore admit the existing admissible polygonal paths. Their path products use
all signed labels at simultaneous coplanar crossings, without enumerating those
walls. Coplanar commutation follows from `DirectedWall.commute_label_of_direction_eq`.

The product uses `Quiver.Path.wallPathProduct` and its grouped crossing events.
It has the left-action convention: the first crossing is rightmost, concatenation
multiplies in the opposite order, and reversal inverts the product. Products lie in every
subgroup containing the active labels. Finite indexed families are included, while no local
finiteness of all supports is imposed.
-/

public section

open TauCeti.CompletedGroup (projection)

open TauCeti (WallComplement AdmissiblePLPath)

open TauCeti (PositiveDegrees IsPositiveGrading)

open TauCeti (DirectedWallSpaces)

noncomputable section

open Set

namespace Mei

variable {Γ Λ R L V : Type*} [AddCommGroup Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} (h : TauCeti.Toric.IsIntegralLattice i)
  (H : DirectedWallSpaces ρ ℒ)

/-- An indexed directed wall family with finite activity at every degree cutoff.
Repeated walls retain distinct indices. -/
@[ext]
structure DirectedDiagram (ι : Type*) where
  /-- The directed walls, including their supports and completed labels. -/
  wall : ι → DirectedWall (d := d) h H
  /-- Only finitely many indexed labels are nonidentity at any fixed order. -/
  finite_active : TauCeti.CompletedGroup.HasFiniteSupport (fun j => (wall j).label)

namespace DirectedDiagram

variable {h H} {ι : Type*} (D : DirectedDiagram (d := d) h H ι)

/-- Scalar restriction preserves activity at each cutoff. -/
theorem projection_toTauCeti_eq_one_iff (k : ℕ) (j : ι) :
    projection k (D.wall j).toTauCeti.label = 1 ↔ projection k (D.wall j).label = 1 := by
  change projection k ((d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ).symm _) = 1 ↔ _
  rw [← d.projection_completedBCHRestrictScalarsEquiv_eq_one_iff (R := ℚ) ℒ k,
    MulEquiv.apply_symm_apply]

/-- The same indexed diagram with labels in Tau Ceti's rational BCH tower. -/
@[expose]
def toTauCeti : TauCeti.DirectedDiagram (d := d) h H ι where
  wall j := (D.wall j).toTauCeti
  finite_active k := (D.finite_active k).subset fun j hj =>
    mt (D.projection_toTauCeti_eq_one_iff k j).mpr hj

/-- Every finite indexed family is a directed diagram. -/
def ofFinite [Finite ι] (W : ι → DirectedWall (d := d) h H) :
    DirectedDiagram (d := d) h H ι where
  wall := W
  finite_active _ := Set.toFinite _

@[simp]
theorem ofFinite_wall [Finite ι] (W : ι → DirectedWall (d := d) h H) (j : ι) :
    (ofFinite W).wall j = W j := (rfl)

/-- The indices whose labels survive the order-`k` projection. -/
def active (k : ℕ) : Set ι :=
  Function.mulSupport (fun j => projection k (D.wall j).label)

/-- The active indices are the support of the projected labels. -/
theorem active_def (k : ℕ) :
    D.active k = Function.mulSupport (fun j => projection k (D.wall j).label) :=
  (rfl)

/-- Activity is exactly nontriviality of the projected label. -/
@[simp]
theorem mem_active (k : ℕ) (j : ι) :
    j ∈ D.active k ↔ projection k (D.wall j).label ≠ 1 := Iff.rfl

/-- No wall is active at order zero, since the order-zero group is trivial. -/
theorem not_mem_active_zero (j : ι) : j ∉ D.active 0 := by
  intro hj
  apply (D.mem_active 0 j).mp hj
  rw [d.groupTower_obj_one]
  exact Subsingleton.elim (α := d.truncatedGroup ℒ 0) _ _

/-- A wall active at some order has a nonidentity completed label. -/
theorem label_ne_one_of_mem_active {k : ℕ} {j : ι} (hj : j ∈ D.active k) :
    (D.wall j).label ≠ 1 := by
  intro he
  apply (D.mem_active k j).mp hj
  rw [he, map_one]

/-- The active wall index type is finite at every order. -/
instance finiteActive (k : ℕ) : Finite (D.active k) :=
  Set.finite_coe_iff.mpr (D.finite_active k)

/-- A label active at a lower order is also active at every higher order. -/
theorem active_mono : Monotone D.active :=
  TauCeti.CompletedGroup.monotone_mulSupport_projection (fun j => (D.wall j).label)

/-- The projected labels of active walls with the same affine span commute. -/
theorem activeLabels_commute (k : ℕ) (a b : D.active k)
    (hab : affineSpan ℝ (D.wall a).support = affineSpan ℝ (D.wall b).support) :
    Commute (projection k (D.wall a).label)
      (projection k (D.wall b).label) :=
  ((D.wall a).commute_label_of_direction_eq (D.wall b)
    (congrArg AffineSubspace.direction hab)).map (projection k)

/-- Any endpoints allowed at a fixed cutoff admit a finite-order admissible path. -/
theorem exists_level_path (k : ℕ)
    (x y : WallComplement (fun j : D.active k => (D.wall j).support)) :
    Nonempty (AdmissiblePLPath x y) := by
  let := h.finiteDimensional
  obtain ⟨p, _⟩ := AdmissiblePLPath.exists_length_eq_two
    (fun j : D.active k => (D.wall j).isConvexPolyhedron)
    (fun j => (D.wall j).finrank_direction_add_one) x y
  exact ⟨p⟩

/-- The order-`k` transport along a path admissible for the finite active wall family. -/
def levelPathProduct (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) : d.truncatedGroup ℒ k :=
  p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.activeLabels_commute k)

/-- The grouped wall-family product characterizes finite-order transport, independently
of which proof of coplanar commutation is used. -/
theorem levelPathProduct_eq_wallPathProduct (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y)
    (comm : ∀ a b : D.active k,
      affineSpan ℝ (D.wall a).support = affineSpan ℝ (D.wall b).support →
        Commute (projection k (D.wall a).label)
          (projection k (D.wall b).label)) :
    D.levelPathProduct k p =
      p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
        (fun j => projection k (D.wall j).label) comm := (rfl)

/-- A segment meeting no active wall has identity finite-order transport. -/
theorem levelPathProduct_eq_one_of_crossings_eq_empty (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (e : x ⟶ y) (he : WallComplement.crossings x y = ∅) :
    D.levelPathProduct k e.toPath = 1 := by
  rw [D.levelPathProduct_eq_wallPathProduct k _ (D.activeLabels_commute k),
    Quiver.Path.wallPathProduct_toPath]
  exact WallComplement.segmentPathProduct_eq_one_of_crossings_eq_empty _ _ _ e he

@[simp]
theorem levelPathProduct_nil (k : ℕ)
    (x : WallComplement (fun j : D.active k => (D.wall j).support)) :
    D.levelPathProduct k (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  unfold levelPathProduct
  exact Quiver.Path.wallPathProduct_nil _ _ _

/-- Appending a segment places its transport on the left. -/
@[simp]
theorem levelPathProduct_cons (k : ℕ)
    {x y z : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) (e : y ⟶ z) :
    D.levelPathProduct k (p.cons e) =
      D.levelPathProduct k e.toPath * D.levelPathProduct k p := by
  unfold levelPathProduct
  exact p.wallPathProduct_comp _ _ _ e.toPath

/-- Concatenated paths multiply with the second transport on the left. -/
@[simp]
theorem levelPathProduct_comp (k : ℕ)
    {x y z : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.levelPathProduct k (p.comp q) = D.levelPathProduct k q * D.levelPathProduct k p := by
  unfold levelPathProduct
  exact p.wallPathProduct_comp _ _ _ q

/-- Reversing a path inverts its finite-order transport. -/
@[simp]
theorem levelPathProduct_reverse (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p.reverse = (D.levelPathProduct k p)⁻¹ := by
  unfold levelPathProduct
  exact p.wallPathProduct_reverse _ _ _
    (fun j : D.active k => (D.wall j).direction_support.symm.le)

/-- Finite-order transport lies in every subgroup containing the projected labels of the walls
active at that order. -/
theorem levelPathProduct_mem (k : ℕ) {S : Subgroup (d.truncatedGroup ℒ k)}
    (hS : ∀ j : D.active k, projection k (D.wall j).label ∈ S)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) : D.levelPathProduct k p ∈ S := by
  rw [D.levelPathProduct_eq_wallPathProduct k p (D.activeLabels_commute k)]
  exact Quiver.Path.wallPathProduct_mem _ _ _ hS p

end DirectedDiagram
end Mei
