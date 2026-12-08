/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Facet
public import Mei.Analysis.Convex.Exposed
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Facet presentations

The irredundant half-space presentation within a polyhedron's affine span
provides exposed faces of codimension one.
-/

public section

open Set Module

namespace TauCeti.IsConvexPolyhedron

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Set V}

/-- A polyhedron has a finite half-space presentation within its
affine span in which every row defines a nonempty exposed facet. -/
theorem exists_facet_presentation (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → (V →ᴬ[ℝ] ℝ)),
      P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0} ∧
      ∀ j, IsExposed ℝ P {x ∈ P | g j x = 0} ∧
        ({x ∈ P | g j x = 0} : Set V).Nonempty ∧
        finrank ℝ (vectorSpan ℝ {x ∈ P | g j x = 0}) + 1 =
          finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨ι, hι, g, hpres, hrows⟩ := hP.exists_irredundant_presentation
  refine ⟨ι, hι, g, hpres, fun j => ?_⟩
  obtain ⟨he, ⟨p, hp, hpj, _⟩, hk, hn⟩ := hrows j
  refine ⟨he, ⟨p, hp, hpj⟩, ?_⟩
  rw [hk, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hn

end TauCeti.IsConvexPolyhedron
