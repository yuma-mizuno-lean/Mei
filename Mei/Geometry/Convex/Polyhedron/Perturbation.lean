/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mei.Geometry.Convex.Polyhedron.CommonPath

/-!
# Approximating vertex lists by admissible paths

Choose admissible paths near prescribed vertices, optionally preserving finitely
many locally constant tests on projections to individual wall families.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)
open Set Mei.Convex

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V}

namespace TauCeti.AdmissiblePLPath

/-- In a finite family of codimension-one polyhedra, any nonempty list `l` of interior
vertices is approximated, within any positive distance, by the interior vertices of an
admissible polygonal path between two allowed points. -/
theorem exists_forall₂_dist_lt [Finite ι] (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε) (x y : WallComplement W) :
    ∃ p : AdmissiblePLPath x y, List.Forall₂ (fun a b => dist a b < ε)
      (x.val :: (l ++ [y.val])) (p.vertices.map WallComplement.val) := by
  let x' : TauCeti.CommonWallComplement (fun _ : Unit => W) := ⟨x.val, fun _ => x.notMem⟩
  let y' : TauCeti.CommonWallComplement (fun _ : Unit => W) := ⟨y.val, fun _ => y.notMem⟩
  obtain ⟨p, hp⟩ := TauCeti.CommonWallComplement.exists_forall₂_dist_lt
    (fun _ => hpoly) (fun _ => hdim) hl hε x' y'
  have hp' : ∃ q : Quiver.Path
      ((TauCeti.CommonWallComplement.projectPrefunctor ()).obj x')
      ((TauCeti.CommonWallComplement.projectPrefunctor ()).obj y'),
      List.Forall₂ (fun a b => dist a b < ε) (x.val :: (l ++ [y.val]))
        (q.vertices.map WallComplement.val) := by
    refine ⟨(TauCeti.CommonWallComplement.projectPrefunctor ()).mapPath p, ?_⟩
    exact (TauCeti.CommonWallComplement.vertices_projectPrefunctor () p).symm ▸ hp
  have hx : (TauCeti.CommonWallComplement.projectPrefunctor ()).obj x' = x := by
    ext
    simp [x']
  have hy : (TauCeti.CommonWallComplement.projectPrefunctor ()).obj y' = y := by
    ext
    simp [y']
  rw [hx, hy] at hp'
  exact hp'

/-- A closed vertex list can be approximated by an admissible loop, with its
basepoint also allowed to move, even when there are no interior vertices. -/
theorem exists_loop_forall₂_dist_lt [FiniteDimensional ℝ V] [Finite ι]
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (v : V) {l : List V} {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : WallComplement W) (p : AdmissiblePLPath x x),
      List.Forall₂ (fun a b => dist a b < ε) (v :: (l ++ [v]))
        (p.vertices.map WallComplement.val) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨u, hu, hW⟩ := AffineSubspace.exists_dist_lt_genericLocus
    (fun i => affineSpan ℝ (W i))
    (fun i => (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)) v hhalf
  let x : WallComplement W := ⟨u, fun i hi => hW i (subset_affineSpan ℝ _ hi)⟩
  have hv : dist v x.val < ε / 2 := by simpa only [dist_comm] using hu
  by_cases hl : l = []
  · subst l
    have he : WallComplement.AdmissibleSegment x x := by
      refine WallComplement.AdmissibleSegment.refl x (fun hs => ?_)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
        (singularSupport_subset_iUnion W (fun i => (hpoly i).isClosed) hs)
      exact x.notMem i hi
    refine ⟨x, Quiver.Hom.toPath (PLift.up he), ?_⟩
    have hv' : dist v x.val < ε := hv.trans (half_lt_self hε)
    simp only [Quiver.Path.vertices_toPath, List.nil_append, List.map_cons, List.map_nil]
    exact .cons hv' (.cons hv' .nil)
  obtain ⟨p, hp⟩ := exists_forall₂_dist_lt hpoly hdim hl hhalf x x
  have hs : List.Forall₂ (fun a b => dist a b < ε / 2)
      (v :: (l ++ [v])) (x.val :: (l ++ [x.val])) :=
    .cons hv (List.rel_append (List.forall₂_same.mpr fun _ _ => by simpa using hhalf)
      (.cons hv .nil))
  refine ⟨x, p, List.forall₂_of_length_eq_of_get (hs.length_eq.trans hp.length_eq) ?_⟩
  intro j hj₁ hj₃
  have hj₂ : j < (x.val :: (l ++ [x.val])).length := by simpa using hj₁
  exact (dist_triangle _ ((x.val :: (l ++ [x.val])).get ⟨j, hj₂⟩) _).trans_lt
    (by linarith [hs.get hj₁ hj₂, hp.get hj₂ hj₃])

end TauCeti.AdmissiblePLPath

namespace TauCeti.CommonWallComplement

variable {J K : Type*} {I : J → Type*}
  [Countable J] [∀ j, Finite (I j)] [Finite K] {W : ∀ j, I j → Set V}

/-- Approximate a vertex list by a common admissible path while satisfying finitely
many tests, each of which holds for all sufficiently close projected paths. -/
theorem exists_forall₂_dist_lt_forall
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    (a : K → J) {x y : TauCeti.CommonWallComplement W} {l : List V} (hl : l ≠ [])
    {ε : ℝ} (hε : 0 < ε)
    (test : ∀ k, AdmissiblePLPath (project x (a k)) (project y (a k)) → Prop)
    (htest : ∀ k, ∃ r > 0,
      ∀ q : AdmissiblePLPath (project x (a k)) (project y (a k)),
        List.Forall₂ (fun u v => dist u v < r) (x.val :: (l ++ [y.val]))
          (q.vertices.map WallComplement.val) → test k q) :
    ∃ q : Quiver.Path x y,
      List.Forall₂ (fun u v => dist u v < ε) (x.val :: (l ++ [y.val]))
        (q.vertices.map TauCeti.CommonWallComplement.val) ∧
      ∀ k, test k ((projectPrefunctor (a k)).mapPath q) := by
  classical
  let := Fintype.ofFinite K
  choose r hr htest using htest
  -- The extra index also handles an empty collection of tests.
  let radius : Option K → ℝ := fun k => k.elim ε r
  let δ := Finset.univ.inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Option K)).Nonempty) radius
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro k _
    cases k with
    | none => exact hε
    | some k => exact hr k
  have hδε : δ ≤ ε := Finset.inf'_le radius (Finset.mem_univ (none : Option K))
  obtain ⟨q, hq⟩ := exists_forall₂_dist_lt hpoly hdim hl hδ x y
  refine ⟨q, hq.imp (fun _ _ huv => huv.trans_le hδε), fun k => ?_⟩
  apply htest k
  exact (vertices_projectPrefunctor (a k) q).symm ▸
    hq.imp (fun _ _ huv => huv.trans_le
      (Finset.inf'_le radius (Finset.mem_univ (some k))))

end TauCeti.CommonWallComplement
