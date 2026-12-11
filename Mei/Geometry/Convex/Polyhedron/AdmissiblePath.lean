/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic

/-!
# Comparing endpoints of admissible paths

The vertex list determines the endpoints even when the paths use different wall families.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)

namespace Quiver.Path

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {x y : WallComplement W}

/-- Polygonal paths with the same vertex list have the same endpoints, even for different
wall families. -/
theorem endpoints_val_eq_of_vertices_eq {κ : Type*} {W' : κ → Set V}
    {x' y' : WallComplement W'} (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    x.val = x'.val ∧ y.val = y'.val :=
  ⟨by simpa using congrArg List.head? hpq,
    by simpa [List.getLast?_eq_getLast_of_ne_nil p.vertices_ne_nil,
      List.getLast?_eq_getLast_of_ne_nil q.vertices_ne_nil] using congrArg List.getLast? hpq⟩

end Quiver.Path

namespace TauCeti

open Set

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two allowed vertices have a common transverse apex in any nonempty open set. -/
theorem exists_mem_open_two_transverse_lineMaps [Countable ι]
    (W : ι → Set V) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {x y : V} (hx : ∀ i, x ∉ W i) (hy : ∀ i, y ∉ W i)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, (∀ i, z ∉ W i) ∧
      (∀ i, z - x ∉ (affineSpan ℝ (W i)).direction ∧
        z - y ∉ (affineSpan ℝ (W i)).direction) ∧
      ∀ t : ℝ, AffineMap.lineMap x z t ∉ singularSupport W ∧
        AffineMap.lineMap y z t ∉ singularSupport W := by
  obtain ⟨z, hzU, hz, ht, hr⟩ := exists_mem_open_transverse_lineMaps W hpoly hdim
    (![x, y] : Fin 2 → V)
    (by intro a; fin_cases a <;> first | exact hx | exact hy) hU hne
  exact ⟨z, hzU, hz, fun i => ⟨ht 0 i, ht 1 i⟩, fun t => ⟨hr 0 t, hr 1 t⟩⟩

end TauCeti
