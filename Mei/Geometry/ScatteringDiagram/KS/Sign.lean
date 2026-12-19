/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Arrangement
public import Mei.Geometry.ScatteringDiagram.KS.Orthogonal
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
public import Mei.Analysis.Convex.Intrinsic
public import Mei.Algebra.Lie.Graded.Sign.Basic

/-!
# Sign Lie algebras on the dual KS arrangement
-/

public section

open TauCeti (orthogonalLieSubalgebra mem_orthogonalLieSubalgebra_iff)

open TauCeti (signSubalgebra signSubalgebra_eq_of_sign_eq mem_signSubalgebra_iff)

open TauCeti (PositiveDegrees IsPositiveGrading)

namespace TauCeti.PositiveDegrees

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} (d : PositiveDegrees N) (h : TauCeti.Toric.IsIntegralLattice i)
  {k : ℕ} {P : Set (V →L[ℝ] ℝ)}

/-- A retained degree annihilates a relative interior point exactly when it
annihilates the entire arrangement cell. -/
theorem eval_eq_zero_iff_forall_of_mem_intrinsicInterior_arrangementComplex
    (hP : P ∈ (d.arrangementComplex h.continuousDual k).cells)
    {θ : V →L[ℝ] ℝ} (hθ : θ ∈ intrinsicInterior ℝ P)
    {n : N} (hn : n ∈ d.cutoff k \ {0}) :
    θ (i n) = 0 ↔ ∀ φ ∈ P, φ (i n) = 0 := by
  have he := d.realCharacter_eq_zero_iff_subset_ker_of_mem_intrinsicInterior_arrangementComplex
    h.continuousDual hP hθ hn
  rw [h.continuousDual_realCharacter_eval] at he
  exact he

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [DecidableEq N] (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ]
  [IsPositiveGrading d ℒ]

/-- The three finite sign Lie subalgebras are independent of the chosen relative
interior point of a bounded-degree arrangement cell. -/
theorem signSubalgebra_eq_of_mem_intrinsicInterior_arrangementComplex
    (hP : P ∈ (d.arrangementComplex h.continuousDual k).cells)
    {θ φ : V →L[ℝ] ℝ} (hθ : θ ∈ intrinsicInterior ℝ P)
    (hφ : φ ∈ intrinsicInterior ℝ P) (s : SignType) :
    signSubalgebra (d.truncatedGrading ℒ k) (θ.toAddMonoidHom.comp i) s =
      signSubalgebra (d.truncatedGrading ℒ k) (φ.toAddMonoidHom.comp i) s := by
  apply signSubalgebra_eq_of_sign_eq
  intro n hn
  have he := d.sign_eq_of_mem_intrinsicInterior_arrangementComplex h.continuousDual hP hθ hφ
    (d.mem_cutoff_of_truncatedGrading_ne_bot ℒ hn)
  rw [h.continuousDual_realCharacter_eval] at he
  exact he

/-- The middle sign algebra at a cell's relative interior point is precisely
the finite orthogonal algebra of the whole cell. -/
theorem signSubalgebra_zero_eq_orthogonalLieSubalgebra
    (hP : P ∈ (d.arrangementComplex h.continuousDual k).cells)
    {θ : V →L[ℝ] ℝ} (hθ : θ ∈ intrinsicInterior ℝ P) :
    signSubalgebra (d.truncatedGrading ℒ k) (θ.toAddMonoidHom.comp i) 0 =
      orthogonalLieSubalgebra (d.truncatedGrading ℒ k)
        ((fun φ : V →L[ℝ] ℝ => φ.toAddMonoidHom.comp i) '' P) := by
  ext x
  rw [mem_signSubalgebra_iff, mem_orthogonalLieSubalgebra_iff]
  constructor
  · intro hx ψ hψ n hψn
    obtain ⟨φ, hφ, rfl⟩ := hψ
    by_cases hn : d.truncatedGrading ℒ k n = ⊥
    · simpa only [hn, Submodule.mem_bot] using
        (DirectSum.decompose (d.truncatedGrading ℒ k) x n).property
    · apply hx n
      intro hn0
      have hθn : θ (i n) = 0 := sign_eq_zero_iff.mp hn0
      exact hψn ((d.eval_eq_zero_iff_forall_of_mem_intrinsicInterior_arrangementComplex
        h hP hθ (d.mem_cutoff_of_truncatedGrading_ne_bot ℒ hn)).mp hθn φ hφ)
  · intro hx n hn
    exact hx _ ⟨θ, intrinsicInterior_subset hθ, rfl⟩ n
      (fun hn0 => hn (sign_eq_zero_iff.mpr hn0))

end TauCeti.PositiveDegrees
