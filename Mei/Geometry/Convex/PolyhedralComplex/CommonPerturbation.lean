/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralComplex.CrossingWord
public import Mei.Geometry.Convex.Polyhedron.Perturbation
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation

/-!
# Common paths preserving prescribed crossing words

Paths admissible for countably many finite polyhedral complexes can approximate
any nonempty list of interior vertices, fixing the common allowed endpoints.
If finitely many complexes already admit that vertex list, the approximation
can preserve all their signed crossing words simultaneously. For paths without
an interior vertex, stationary segments supply free vertices without changing
any crossing word.

This combines `CommonWallComplement.exists_forall₂_dist_lt`, based on Baire's
theorem, with `Quiver.Path.exists_pos_crossingWord_eq_of_forall₂_dist_lt`.
It supplies common geometric test paths for comparing labelled wall diagrams;
no relation between the complexes, their wall intersections or their normals
is required.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath singularSupport_subset_iUnion)

noncomputable section

open Set Mei.Convex

namespace TauCeti.CommonWallComplement

variable {N V J K : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  [Countable J] [Finite K]
  (C : J → FinitePolyhedralComplex h)
  (a : K → J)
  (ν : ∀ k, (C (a k)).walls → V →ₗ[ℝ] ℝ)
  (hν : ∀ k P, LinearMap.ker (ν k P) = (affineSpan ℝ (P : Set V)).direction)
  {x y : CommonWallComplement (fun j => fun P : (C j).walls => (P : Set V))}

private theorem exists_padded_testPath
    {C₀ : FinitePolyhedralComplex h}
    (ν₀ : C₀.walls → V →ₗ[ℝ] ℝ)
    {u v : WallComplement (fun P : C₀.walls => (P : Set V))}
    (p : AdmissiblePLPath u v) :
    ∃ q : AdmissiblePLPath u v,
      q.vertices.map WallComplement.val = u.val :: u.val :: p.vertices.map WallComplement.val ∧
      q.crossingWord ν₀ = p.crossingWord ν₀ := by
  let e : u ⟶ u := ⟨WallComplement.AdmissibleSegment.refl _ (by
    intro hs
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp (singularSupport_subset_iUnion
      (fun P : C₀.walls => (P : Set V))
      (fun P => (C₀.isConvexPolyhedron (C₀.mem_cells_of_mem_walls P.property)).isClosed) hs)
    exact u.notMem P hP)⟩
  refine ⟨(e.toPath.cons e).comp p, ?_, ?_⟩
  · simp only [Quiver.Path.vertices_comp, Quiver.Path.vertices_cons,
      Quiver.Path.vertices_toPath, List.concat_eq_append, List.cons_append,
      List.nil_append, List.dropLast_cons_cons, List.dropLast_singleton, List.map_cons]
  · simp only [Quiver.Path.crossingWord_comp, Quiver.Path.crossingWord_cons,
      Quiver.Hom.toPath, Quiver.Path.crossingWord_nil,
      FinitePolyhedralComplex.segmentCrossingWord_self, mul_one]

include hν

/-- Approximate a shared vertex list by a path admissible for every complex,
fixing the endpoints and preserving the crossing words in finitely many selected
complexes. The prescribed list has at least one interior vertex. -/
theorem exists_forall₂_dist_lt_crossingWord_eq
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε)
    (p : ∀ k, AdmissiblePLPath (project x (a k)) (project y (a k)))
    (hp : ∀ k, (p k).vertices.map WallComplement.val = x.val :: (l ++ [y.val])) :
    ∃ q : Quiver.Path x y,
      List.Forall₂ (fun u v => dist u v < ε) (x.val :: (l ++ [y.val]))
        (q.vertices.map CommonWallComplement.val) ∧
      ∀ k, ((projectPrefunctor (a k)).mapPath q).crossingWord (ν k) =
        (p k).crossingWord (ν k) := by
  have := h.finiteDimensional
  apply exists_forall₂_dist_lt_forall
    (W := fun j => fun P : (C j).walls => (P : Set V)) (x := x) (y := y)
    (fun j P => (C j).isConvexPolyhedron ((C j).mem_cells_of_mem_walls P.property))
    (fun j P => (C j).finrank_direction_add_one_of_mem_walls P.property) a hl hε
    (fun k q => q.crossingWord (ν k) = (p k).crossingWord (ν k))
  intro k
  obtain ⟨r, hr, hword⟩ := (p k).exists_pos_crossingWord_eq_of_forall₂_dist_lt (ν k)
      (fun P => (hν k P).le)
  refine ⟨r, hr, fun q hq => hword q ?_⟩
  rwa [hp k]

/-- A nonempty finite collection of admissible paths with the same ambient vertex list
has a common replacement admissible for countably many complexes and retaining
every prescribed crossing word. Stationary segments allow the original paths
to have zero or one edge. -/
theorem exists_crossingWord_eq
    (p : ∀ k, AdmissiblePLPath (project x (a k)) (project y (a k)))
    (k₀ : K)
    (hp : ∀ k, (p k).vertices.map WallComplement.val =
      (p k₀).vertices.map WallComplement.val) :
    ∃ q : Quiver.Path x y, ∀ k,
      ((projectPrefunctor (a k)).mapPath q).crossingWord (ν k) =
        (p k).crossingWord (ν k) := by
  choose padded hvertices hword using fun k => exists_padded_testPath (ν k) (p k)
  let l := x.val :: (p k₀).vertices.dropLast.map WallComplement.val
  have hv (k : K) : (padded k).vertices.map WallComplement.val =
      x.val :: (l ++ [y.val]) := by
    have hend := congrArg (List.map WallComplement.val) (p k₀).dropLast_append_end_eq
    simp only [List.map_append, List.map_singleton, project_val] at hend
    simp only [hvertices, project_val, hp k, l, List.cons_append, hend]
  obtain ⟨q, _, hq⟩ := exists_forall₂_dist_lt_crossingWord_eq C a ν hν
    (List.cons_ne_nil _ _) zero_lt_one padded hv
  exact ⟨q, fun k => (hq k).trans (hword k)⟩

/-- With both endpoints free, an admissible vertex list for finitely many selected
complexes has an all-family replacement retaining their crossing words. Only the
selected families need to admit the original endpoints. -/
private theorem exists_free_endpoints_crossingWord_eq
    {x₀ y₀ : ∀ k, WallComplement (fun P : (C (a k)).walls => (P : Set V))}
    (p : ∀ k, AdmissiblePLPath (x₀ k) (y₀ k))
    {u v : V} {l : List V} (hl : l ≠ [])
    (hp : ∀ k, (p k).vertices.map WallComplement.val = u :: (l ++ [v])) :
    ∃ (x' y' : CommonWallComplement (fun j => fun P : (C j).walls => (P : Set V)))
      (q : Quiver.Path x' y'), ∀ k,
        ((projectPrefunctor (a k)).mapPath q).crossingWord (ν k) =
          (p k).crossingWord (ν k) := by
  classical
  let := Fintype.ofFinite K
  let := h.finiteDimensional
  choose r hr hword using fun k =>
    (p k).exists_pos_crossingWord_eq_of_forall₂_dist_lt (ν k)
      (fun P => (hν k P).le)
  let radius : Option K → ℝ := fun k => k.elim 1 r
  let δ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Option K)).Nonempty)
    radius
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro k _
    cases k with
    | none => exact zero_lt_one
    | some k => exact hr k
  obtain ⟨x', y', q, hq⟩ := exists_forall₂_dist_lt_free_endpoints
    (W := fun j => fun P : (C j).walls => (P : Set V))
    (fun j P => (C j).isConvexPolyhedron ((C j).mem_cells_of_mem_walls P.property))
    (fun j P => (C j).finrank_direction_add_one_of_mem_walls P.property) u v hl hδ
  refine ⟨x', y', q, fun k => ?_⟩
  apply hword k
  rw [hp k, vertices_projectPrefunctor (a k) q]
  exact hq.imp (fun _ _ huv => huv.trans_le
    (Finset.inf'_le radius (Finset.mem_univ (some k))))

/-- Every shared finite test path can be replaced by an all-family path with common
allowed endpoints and the same selected crossing words. No initial admissibility at
the other orders is required. -/
theorem exists_free_endpoints_crossingWord_eq_of_vertices_eq
    {x₀ y₀ : ∀ k, WallComplement (fun P : (C (a k)).walls => (P : Set V))}
    (p : ∀ k, AdmissiblePLPath (x₀ k) (y₀ k)) (k₀ : K)
    (hp : ∀ k, (p k).vertices.map WallComplement.val =
      (p k₀).vertices.map WallComplement.val) :
    ∃ (x' y' : CommonWallComplement (fun j => fun P : (C j).walls => (P : Set V)))
      (q : Quiver.Path x' y'), ∀ k,
        ((projectPrefunctor (a k)).mapPath q).crossingWord (ν k) =
          (p k).crossingWord (ν k) := by
  choose padded hvertices hword using fun k => exists_padded_testPath (ν k) (p k)
  have hx (k : K) : (x₀ k).val = (x₀ k₀).val := by
    have he := congrArg List.head? (hp k)
    simpa using he
  let l := (x₀ k₀).val :: (p k₀).vertices.dropLast.map WallComplement.val
  have hv (k : K) : (padded k).vertices.map WallComplement.val =
      (x₀ k₀).val :: (l ++ [(y₀ k₀).val]) := by
    have hend := congrArg (List.map WallComplement.val) (p k₀).dropLast_append_end_eq
    simp only [List.map_append, List.map_singleton] at hend
    simp only [hvertices, hx k, hp k, l, List.cons_append, hend]
  obtain ⟨x', y', q, hq⟩ := exists_free_endpoints_crossingWord_eq C a ν hν padded
    (List.cons_ne_nil _ _) hv
  exact ⟨x', y', q, fun k => (hq k).trans (hword k)⟩

end TauCeti.CommonWallComplement
