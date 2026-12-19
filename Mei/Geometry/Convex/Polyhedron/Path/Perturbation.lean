/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath
public import Mei.Geometry.Convex.Polyhedron.Perturbation

/-!
# Simultaneous stability of signed crossing events

Apply finite path stability to finitely many projections of a common path.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

namespace TauCeti.CommonWallComplement

variable {V J K : Type*} {I : J → Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Countable J] [∀ j, Finite (I j)] [Finite K]
  {W : ∀ j, I j → Set V}

/-- Approximate a shared vertex list by a path admissible for countably many
finite wall families, fixing its endpoints and retaining the complete signed
event lists in finitely many selected families. At least one interior vertex is
required; coincident and overlapping walls within each family are allowed. -/
theorem exists_forall₂_dist_lt_signedCrossingEvents_eq
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 =
      Module.finrank ℝ V)
    (a : K → J) (ν : ∀ k, I (a k) → V →ₗ[ℝ] ℝ)
    (hν : ∀ k i, LinearMap.ker (ν k i) = (affineSpan ℝ (W (a k) i)).direction)
    {x y : CommonWallComplement W} {l : List V} (hl : l ≠ [])
    {ε : ℝ} (hε : 0 < ε)
    (p : ∀ k, AdmissiblePLPath (project x (a k)) (project y (a k)))
    (hp : ∀ k, (p k).vertices.map WallComplement.val = x.val :: (l ++ [y.val])) :
    ∃ q : Quiver.Path x y,
      List.Forall₂ (fun u v => dist u v < ε) (x.val :: (l ++ [y.val]))
        (q.vertices.map CommonWallComplement.val) ∧
      ∀ k, ((projectPrefunctor (a k)).mapPath q).signedCrossingEvents (ν k) =
        (p k).signedCrossingEvents (ν k) := by
  apply exists_forall₂_dist_lt_forall hpoly hdim a hl hε
    (fun k q => q.signedCrossingEvents (ν k) = (p k).signedCrossingEvents (ν k))
  intro k
  obtain ⟨r, hr, hevents⟩ := (p k).exists_pos_signedCrossingEvents_eq_of_forall₂_dist_lt
    (fun i => (hpoly (a k) i).isClosed) (ν k) (fun i => (hν k i).le)
  refine ⟨r, hr, fun q hq => hevents q ?_⟩
  rwa [hp k]

end TauCeti.CommonWallComplement
