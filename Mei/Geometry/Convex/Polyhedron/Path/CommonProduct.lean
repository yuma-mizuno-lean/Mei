/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.Polyhedron.Path.Perturbation

/-!
# Common paths preserving wall-family products

Two admissible paths with the same ambient vertex list can be moved into any
countable collection of finite polyhedral wall families while retaining both
products. The original endpoints need not avoid the additional walls. A single small
translation handles arbitrary nonempty vertex lists, including constant paths.
The groups and the index universes of the two tests may differ.
-/

public section

open TauCeti (CommonWallComplement)

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Set Mei.Convex TauCeti.WallComplement

namespace Quiver.Path

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Group G] {W : ι → Set V}

variable {κ H J : Type*} {I : J → Type*} [Finite κ] [Group H]
  [FiniteDimensional ℝ V] [Countable J] [∀ j, Finite (I j)]
  {U : κ → Set V} {A : ∀ j, I j → Set V}

/-- Replace two tests sharing their ambient vertices by a path admissible for a
countable collection of finite wall families. Every realization of the new vertices
in either original family has that test's original product. Both endpoints may move. -/
theorem exists_common_wallPathProduct_eq
    (ν : ι → V →ₗ[ℝ] ℝ)
    (hν : ∀ i, LinearMap.ker (ν i) = (affineSpan ℝ (W i)).direction)
    (label : ι → G)
    (commW : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (label i) (label j))
    (μ : κ → V →ₗ[ℝ] ℝ)
    (hμ : ∀ i, LinearMap.ker (μ i) = (affineSpan ℝ (U i)).direction)
    (labelU : κ → H)
    (commU : ∀ i j, affineSpan ℝ (U i) = affineSpan ℝ (U j) →
      Commute (labelU i) (labelU j))
    (hpoly : ∀ j i, TauCeti.IsConvexPolyhedron (A j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (A j i)).direction + 1 =
      Module.finrank ℝ V)
    {x y : WallComplement W} {x' y' : WallComplement U}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    ∃ (a b : CommonWallComplement A) (r : Quiver.Path a b),
      (∀ {u v : WallComplement W} (s : AdmissiblePLPath u v),
        s.vertices.map WallComplement.val = r.vertices.map CommonWallComplement.val →
          s.wallPathProduct ν label commW = p.wallPathProduct ν label commW) ∧
      (∀ {u v : WallComplement U} (s : AdmissiblePLPath u v),
        s.vertices.map WallComplement.val = r.vertices.map CommonWallComplement.val →
          s.wallPathProduct μ labelU commU = q.wallPathProduct μ labelU commU) := by
  obtain ⟨ε₁, hε₁, hp⟩ := p.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt
    ν (fun i => (hν i).le) label commW
  obtain ⟨ε₂, hε₂, hq⟩ := q.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt
    μ (fun i => (hμ i).le) labelU commU
  obtain ⟨w, a, b, r, hw, hr⟩ := CommonWallComplement.exists_translate
    hpoly hdim (l := p.vertices.map WallComplement.val)
    (by simp [p.vertices_ne_nil]) (lt_min hε₁ hε₂)
  refine ⟨a, b, r, fun s hs => hp s ?_, fun s hs => hq s ?_⟩
  · rw [hs, hr]
    exact CommonWallComplement.forall₂_dist_lt_translate _ (lt_min_iff.mp hw).1
  · rw [hs, hr, hpq]
    exact CommonWallComplement.forall₂_dist_lt_translate _ (lt_min_iff.mp hw).2

end Quiver.Path
