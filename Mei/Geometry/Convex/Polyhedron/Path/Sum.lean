/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Events
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath

/-!
# Additive sums of signed wall crossings

Assign an element of an abelian group to each indexed wall. Summing its signed
contributions along a polygonal path retains coincident walls and repeated visits.
For full affine hyperplanes this sum is an endpoint difference, so every closed
path has sum zero. Only walls with nonzero coefficients need be full hyperplanes.

This is the linear cancellation in the logarithm of a joint product: initial
full hyperplanes contribute zero around a loop, and a homogeneous projection
killing the other wall logarithms removes their contributions. Nonlinear Lie
brackets are not discarded by this statement.

The sums use `WallComplement.signedCrossingEvent` and its ordered event lists.
The cancellation is the elementary telescoping of the indicator of a half-space.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Set TauCeti.WallComplement

namespace Quiver.Path

variable {V ι E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [AddCommGroup E] {W : ι → Set V}
  {x y z : WallComplement W}

/-- The signed event list computes the additive crossing sum. -/
theorem wallCrossingSum_def (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    p.wallCrossingSum ν c =
      ((p.signedCrossingEvents ν).map (fun S => ∑ a ∈ S, a.2 • c a.1)).sum :=
  p.wallCrossingSum_eq_sum_signedCrossingEvents ν c

end Quiver.Path

namespace Quiver.Path

open TauCeti.WallComplement

variable {V ι κ E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Finite κ]
  [AddCommGroup E] {W : ι → Set V}

/-- An injective restriction retaining every nonzero coefficient preserves crossing sums. -/
@[simp]
theorem wallCrossingSum_restrict (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) (f : κ → ι)
    (hf : Function.Injective f) (hc : ∀ j, j ∉ range f → c j = 0)
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    ((restrictPrefunctor W f).mapPath p).wallCrossingSum (ν ∘ f) (c ∘ f) =
      p.wallCrossingSum ν c := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, ← comp_toPath_eq_cons, ← comp_toPath_eq_cons,
      wallCrossingSum_comp, wallCrossingSum_comp, ih, Quiver.Hom.wallCrossingSum_toPath,
      Quiver.Hom.wallCrossingSum_toPath]
    congr 1
    exact Fintype.sum_of_injective f hf _ _ (fun j hj => by simp [hc j hj])
      fun _ => by simp only [mem_crossings, Function.comp_apply]

end Quiver.Path
