/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Map
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.PathProduct
import all TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Basic
public import Mei.Algebra.Lie.BCH.Sign.Map

/-!
# Naturality of Tau Ceti finite reconstruction under coefficient maps
-/

public section

open TauCeti (KSSpace)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

open Set

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N)
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {k : ℕ}

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L']
  [IsScalarTower ℚ R L'] (ℳ : N → Submodule R L')
  [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]

/-- Finite middle-factor reconstruction commutes with degree-preserving
coefficient changes, as an equality on the same geometric arrangement. -/
theorem map_reconstructFinite
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : d.truncatedGroup ℒ k) :
    (d.reconstructFinite s ℒ g).map f =
      d.reconstructFinite s ℳ ((f.truncatedMap k (by simp)).bchGroupMap g) := by
  ext P
  · rw [TauCeti.KSComplex.map_degree]
    -- The chosen degree only depends on the arrangement, including across Lie algebras.
    rfl
  · let := h.finiteDimensional
    let C := d.arrangementComplex h k
    have hc := C.mem_cells_of_mem_walls P.property
    obtain ⟨θ, hθ⟩ := (intrinsicInterior_nonempty
      (C.isConvexPolyhedron hc).convex).mpr (C.nonempty _ hc)
    rw [TauCeti.KSComplex.map_label, d.reconstructFinite_label s ℒ g P hθ,
      d.reconstructFinite_label s ℳ _ P hθ,
      KSSpace.signFactor_def, KSSpace.signFactor_def]
    exact f.truncatedMap_signFactorizationEquiv_symm _ k g 0

end TauCeti.PositiveDegrees
