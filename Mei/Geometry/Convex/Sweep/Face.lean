/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.Sweep.Face
public import TauCeti.Analysis.Convex.Sweep.Basic
public import Mei.Analysis.Convex.Exposed
import Mathlib.Tactic.Linarith

/-!
# Exposed faces of a sweep with a prescribed height

A normalized continuous height function gives the two face constructions
without assuming that the ambient space is finite-dimensional.
-/

public section


namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A functional with a maximizer on a negative-ray sweep is nonnegative on
the sweeping vector. -/
theorem nonneg_apply_of_toExposed_sweep_nonempty (l : V →L[ℝ] ℝ) {P : Set V} {n : V}
    (hne : (l.toExposed (Set.sweep ℝ P n)).Nonempty) : 0 ≤ l n := by
  obtain ⟨y, hy, hmax⟩ := hne
  have hm := hmax (y - (1 : ℝ) • n) (Set.sub_smul_mem_sweep hy zero_le_one)
  simp only [map_sub, map_smul, smul_eq_mul, one_mul] at hm
  linarith

end ContinuousLinearMap

namespace IsExposed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P F : Set V} {n : V}

/-- A height constant on the base and normalized on the sweeping vector makes
each exposed base subset an exposed subset of the whole sweep. -/
theorem in_sweep_of_height (hF : IsExposed ℝ P F) (f : V →L[ℝ] ℝ) (c : ℝ)
    (hfn : f n = 1) (hfP : ∀ x ∈ P, f x = c) : IsExposed ℝ (Set.sweep ℝ P n) F := by
  intro hne
  obtain ⟨l, hl⟩ := hF hne
  -- IsExposed stores a set-builder equality; name it to use the toExposed adjustment lemma.
  change F = l.toExposed P at hl
  let k := l - (l n - 1) • f
  have hk : k.toExposed P = F :=
    (l.toExposed_sub_smul_of_eq f P (l n - 1) hfP).trans hl.symm
  have hkn : 0 < k n := by
    dsimp only [k]
    simp only [sub_apply, smul_apply, smul_eq_mul, hfn, mul_one]
    linarith
  exact ⟨k, hk.symm.trans (k.toExposed_sweep_of_pos P hkn).symm⟩

/-- With a normalized height, sweeping an exposed base subset gives an exposed
subset of the sweep. The adjusted functional vanishes on the sweeping vector. -/
theorem sweep_of_height (hF : IsExposed ℝ P F) (f : V →L[ℝ] ℝ) (c : ℝ)
    (hfn : f n = 1) (hfP : ∀ x ∈ P, f x = c) :
    IsExposed ℝ (Set.sweep ℝ P n) (Set.sweep ℝ F n) := by
  intro hne
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, _, _, _⟩ := Set.mem_sweep_iff_exists.mp hy
  obtain ⟨l, hl⟩ := hF ⟨x, hx⟩
  -- IsExposed stores a set-builder equality; name it to use the toExposed adjustment lemma.
  change F = l.toExposed P at hl
  let k := l - l n • f
  have hk : k.toExposed P = F :=
    (l.toExposed_sub_smul_of_eq f P (l n) hfP).trans hl.symm
  have hkn : k n = 0 := by simp [k, hfn]
  refine ⟨k, ?_⟩
  -- The witness goal is a set-builder equality; name it to rewrite with the sweep formula.
  change Set.sweep ℝ F n = k.toExposed (Set.sweep ℝ P n)
  rw [k.toExposed_sweep_of_eq_zero P hkn, hk]

end IsExposed
