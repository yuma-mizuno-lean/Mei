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

/-- A single translation preserves the closing vertex, including for a constant loop. -/
theorem exists_closed_forall₂_dist_lt [Finite ι]
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {l : List V} (hl : l ≠ []) (hc : l.head? = l.getLast?) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : WallComplement W) (p : AdmissiblePLPath x x),
      List.Forall₂ (fun a b => dist a b < ε) l (p.vertices.map WallComplement.val) := by
  obtain ⟨w, a, b, q, hw, hq⟩ := TauCeti.CommonWallComplement.exists_translate
    (W := fun _ : Unit => W) (fun _ => hpoly) (fun _ => hdim) hl hε
  have he : a = b := by
    have eq : (q.vertices.map TauCeti.CommonWallComplement.val).head? =
        (q.vertices.map TauCeti.CommonWallComplement.val).getLast? := by
      rw [hq, List.head?_map, List.getLast?_map, hc]
    ext
    simpa [List.getLast?_eq_some_getLast q.vertices_ne_nil] using eq
  subst b
  refine ⟨_, (TauCeti.CommonWallComplement.projectPrefunctor ()).mapPath q, ?_⟩
  have hnear := TauCeti.CommonWallComplement.forall₂_dist_lt_translate l hw
  rw [← hq] at hnear
  exact (TauCeti.CommonWallComplement.vertices_projectPrefunctor () q).symm ▸ hnear

/-- Approximate a list of interior vertices with coinciding initial and final points. -/
theorem exists_loop_forall₂_dist_lt [Finite ι]
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (v : V) {l : List V} {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : WallComplement W) (p : AdmissiblePLPath x x),
      List.Forall₂ (fun a b => dist a b < ε) (v :: (l ++ [v]))
        (p.vertices.map WallComplement.val) :=
  exists_closed_forall₂_dist_lt hpoly hdim (List.cons_ne_nil _ _)
    (by rw [List.head?_cons, ← List.cons_append, List.getLast?_append]; rfl) hε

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
