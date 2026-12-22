/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mei.Geometry.Convex.Polyhedron.SimultaneousPath
public import TauCeti.Geometry.ScatteringDiagram.Path.Common

/-!
# Common admissible paths for wall families

`CommonWallComplement W` consists of the points allowed for every family `W j`.
An edge is a segment admissible for each family separately. Thus a quiver path
records one vertex list, with an admissible realization in every family. No
transversality to intersections between different families is imposed.

Projection to a family preserves vertices, concatenation and reversal. Reindexing
selects any subfamily of admissibility conditions and commutes with projection. For
countably many finite codimension-one polyhedral families, any two common
allowed points are joined by such a path with two edges. This follows from
`TauCeti.CommonWallComplement.exists_two_edges_in`. More generally, any
nonempty finite list of interior vertices admits arbitrarily close common
admissible paths with the same number of vertices and fixed endpoints. If the
endpoints are free, they can also be moved off every wall while approximating
all the prescribed vertices.
-/

public section

open TauCeti (WallComplement)

open Set TauCeti.WallComplement

open Mei.Convex

namespace TauCeti.CommonWallComplement

variable {V J : Type*} {I : J → Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ∀ j, I j → Set V}

/-- Any nonempty list of interior vertices can be approximated by a path
admissible for countably many finite polyhedral wall families simultaneously.
The endpoints stay fixed, and no extra vertices are inserted. -/
theorem exists_forall₂_dist_lt [Countable J]
    [∀ j, Finite (I j)]
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε)
    (x y : CommonWallComplement W) :
    ∃ p : Quiver.Path x y, List.Forall₂ (fun a b => dist a b < ε)
      (x.val :: (l ++ [y.val])) (p.vertices.map CommonWallComplement.val) := by
  have hvertex (a b : CommonWallComplement W) (v : V) :
      ∃ z : CommonWallComplement W, dist v z.val < ε ∧ Nonempty (a ⟶ z) ∧
        Nonempty (z ⟶ b) := by
    obtain ⟨z, e, f, hz⟩ := exists_two_edges_in hpoly hdim a b Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hε : (Metric.ball v ε).Nonempty)
    exact ⟨z, Metric.mem_ball'.mp hz, ⟨e⟩, ⟨f⟩⟩
  -- Choose the first free vertex near its prescribed value, then approximate the tail.
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons v l ih =>
    by_cases hl' : l = []
    · subst l
      obtain ⟨z, hz, ⟨hxz⟩, ⟨hzy⟩⟩ := hvertex x y v
      refine ⟨(Quiver.Path.nil.cons hxz).cons hzy, ?_⟩
      simpa using List.Forall₂.cons (by simpa using hε)
        (List.Forall₂.cons hz (List.Forall₂.cons (by simpa using hε) .nil))
    · obtain ⟨z, hz, ⟨hxz⟩, _⟩ := hvertex x x v
      obtain ⟨q, hq⟩ := ih hl' z
      refine ⟨hxz.toPath.comp q, ?_⟩
      obtain ⟨T, hT⟩ : ∃ T, q.vertices.map CommonWallComplement.val = z.val :: T := by
        rcases hv : q.vertices with _ | ⟨a, T⟩
        · exact absurd hv q.vertices_ne_nil
        · have ha := q.vertices_head?
          rw [hv, List.head?_cons, Option.some.injEq] at ha
          exact ⟨T.map CommonWallComplement.val, by rw [List.map_cons, ha]⟩
      rw [hT] at hq
      have hcomp : (hxz.toPath.comp q).vertices.map CommonWallComplement.val =
          x.val :: z.val :: T := by
        simp [Quiver.Path.vertices_comp, hT]
      rw [hcomp, List.cons_append]
      exact .cons (by simpa using hε) (.cons hz (List.forall₂_cons.mp hq).2)

omit [NormedSpace ℝ V] in
/-- A small common translation approximates every vertex, including repeated endpoints. -/
theorem forall₂_dist_lt_translate (l : List V) {w : V} {ε : ℝ} (hw : ‖w‖ < ε) :
    List.Forall₂ (fun a b => dist a b < ε) l (l.map (· + w)) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (by simpa [dist_eq_norm] using hw) ih

/-- Countably many finite polyhedral wall families admit a common two-edge path
between any common allowed endpoints. -/
theorem exists_length_eq_two [Countable J]
    [∀ j, Finite (I j)]
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    (x y : CommonWallComplement W) : ∃ p : Quiver.Path x y, p.length = 2 := by
  obtain ⟨z, e, f, -⟩ := exists_two_edges_in hpoly hdim x y isOpen_univ univ_nonempty
  exact ⟨(Quiver.Path.nil.cons e).cons f, rfl⟩

end TauCeti.CommonWallComplement
