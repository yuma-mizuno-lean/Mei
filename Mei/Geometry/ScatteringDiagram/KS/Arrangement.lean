/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Arrangement
public import Mei.Geometry.ScatteringDiagram.KS.Space
public import Mei.Geometry.Toric.Algebraic.DualLattice
public import Mei.Algebra.PositiveDegrees.Basic

/-!
# Cells and rank-one walls of the dual KS arrangement
-/

public section

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

section Cells

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} (d : PositiveDegrees N) (h : TauCeti.Toric.IsIntegralLattice i)

/-- The retained hyperplane is a union of cells, including for the zero degree. -/
theorem hyperplane_eq_iUnion_arrangementComplex_cells {k : ℕ} {n : N}
    (hn : n ∈ d.cutoff k) :
    {θ : V →L[ℝ] ℝ | θ (i n) = 0} =
      ⋃ (P : Set (V →L[ℝ] ℝ)) (_ : P ∈ (d.arrangementComplex h.continuousDual k).cells)
        (_ : P ⊆ {θ | θ (i n) = 0}), P := by
  ext θ
  simp only [Set.mem_iUnion]
  refine ⟨fun hθ => ?_, fun ⟨_, _, hs, hp⟩ => hs hp⟩
  by_cases hn0 : n = 0
  · obtain ⟨P, hP, hp⟩ := TauCeti.FinitePolyhedralComplex.mem_support.mp
      (by simp : θ ∈ (d.arrangementComplex h.continuousDual k).support)
    exact ⟨P, hP, by simp [hn0], hp⟩
  obtain ⟨P, hP, hp, hs⟩ := d.exists_mem_arrangementComplex_walls_subset_ker
    h.continuousDual ⟨hn, hn0⟩ (x := θ) (by rw [h.continuousDual_realCharacter_eval]; exact hθ)
  rw [h.continuousDual_realCharacter_eval] at hs
  exact ⟨P, (TauCeti.FinitePolyhedralComplex.mem_cellsOfCodimension.mp hP).1, hs, hp⟩

/-- The common kernel is the closed sign cell of the origin. -/
theorem commonKernel_mem_arrangementComplex_cells (k : ℕ) :
    {θ : V →L[ℝ] ℝ | ∀ n ∈ d.cutoff k, θ (i n) = 0} ∈
      (d.arrangementComplex h.continuousDual k).cells := by
  refine (d.mem_cells_arrangementComplex h.continuousDual).mpr ⟨0, ?_⟩
  have hc : IsClosed {θ : V →L[ℝ] ℝ | ∀ n ∈ d.cutoff k, θ (i n) = 0} :=
    by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
  refine (hc.closure_eq.symm.trans (congrArg closure (Set.ext fun θ => ?_)))
  simp only [Set.mem_ofPred_eq, map_zero, sign_zero, sign_eq_zero_iff]
  constructor
  · intro ht n hn
    rw [h.continuousDual_realCharacter_eval]
    exact ht n hn.1
  · intro ht n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · have he := ht n ⟨hn, hn0⟩
      rw [h.continuousDual_realCharacter_eval] at he
      exact he

end Cells

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : ℤ →+ V} (d : PositiveDegrees ℤ) (h : TauCeti.Toric.IsIntegralLattice i)

/-- A rank-one arrangement has exactly one wall as soon as a nonzero allowed
degree survives the cutoff, and no walls before that. -/
@[simp↓]
theorem mem_arrangementComplex_walls_int_iff {k : ℕ} {P : Set (V →L[ℝ] ℝ)} :
    P ∈ (d.arrangementComplex h.continuousDual k).walls ↔
      P = {0} ∧ ∃ n, n ∈ d.cutoff k \ {0} := by
  let := h.finiteDimensional
  have hd : Module.finrank ℝ (V →L[ℝ] ℝ) = 1 := by
    rw [← (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ]
      (V →L[ℝ] ℝ)).finrank_eq, Subspace.dual_finrank_eq, ← h.finrank_eq]
    simp
  exact d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h.continuousDual hd

/-- For the standard nonnegative integer grading the wall set is empty at order
zero, and is the singleton consisting of the origin at every positive order. -/
@[simp]
theorem walls_arrangementComplex_nonnegIntegers (k : ℕ) :
    (nonnegIntegers.arrangementComplex h.continuousDual k).walls =
      if k = 0 then ∅ else {{0}} := by
  ext P
  rw [mem_arrangementComplex_walls_int_iff]
  by_cases hk : k = 0
  · simp [hk]
  · have hn : (1 : ℤ) ∈ nonnegIntegers.cutoff k \ {0} := by
      simp only [Set.mem_sdiff, mem_cutoff, mem_nonnegIntegers_monoid,
        nonnegIntegers_degree, Set.mem_singleton_iff]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hex : ∃ n, n ∈ nonnegIntegers.cutoff k \ {0} := ⟨1, hn⟩
    simp only [hex, and_true, ite_eq_right hk, Finset.mem_singleton]

end TauCeti.PositiveDegrees
