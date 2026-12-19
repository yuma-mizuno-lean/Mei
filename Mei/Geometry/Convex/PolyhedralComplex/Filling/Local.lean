/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Filling
import Mathlib.Tactic.FunProp

/-!
# Crossing words of squares with affine sides

Reparametrize each coordinate to include the initial pause in a single-edge path,
then apply the polygonal boundary theorem to the resulting square.
-/

open TauCeti (WallComplement AdmissiblePLPath)

public noncomputable section

open Set
open scoped unitInterval

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  (C : FinitePolyhedralComplex h) (ν : C.walls → V →ₗ[ℝ] ℝ)

/-- Let a continuous square with the given affine admissible sides be covered by open sets in
which every admissible loop has crossing word in a normal subgroup `K`. Then the boundary word
of the square lies in `K`. -/
theorem crossingWord_boundary_mem_of_affine_cover
    (hν : ∀ P, (ν P).ker = (affineSpan ℝ (P : Set V)).direction)
    (K : Subgroup (FreeGroup C.walls)) [K.Normal]
    (x : Fin 2 × Fin 2 → WallComplement (fun P : C.walls => (P : Set V)))
    (e₁ : ∀ b : Fin 2, x (0, b) ⟶ x (1, b))
    (e₂ : ∀ a : Fin 2, x (a, 0) ⟶ x (a, 1))
    (f : C(↥unitInterval × ↥unitInterval, V))
    (hf₁ : ∀ (b : Fin 2) (s : unitInterval),
      f (s, if b = 0 then 0 else 1) =
        AffineMap.lineMap (x (0, b)).val (x (1, b)).val (s : ℝ))
    (hf₂ : ∀ (a : Fin 2) (s : unitInterval),
      f (if a = 0 then 0 else 1, s) =
        AffineMap.lineMap (x (a, 0)).val (x (a, 1)).val (s : ℝ))
    {κ : Type*} (U : κ → Set V) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ z, ∃ j, f z ∈ U j)
    (hlocal : ∀ j (y : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath y y), (∀ w ∈ p.vertices, w.val ∈ U j) → p.crossingWord ν ∈ K) :
    ((((e₁ 0).toPath.cons (e₂ 1)).cons (Quiver.reverse (e₁ 1))).cons
      (Quiver.reverse (e₂ 0))).crossingWord ν ∈ K := by
  -- A single-edge realization pauses for half the interval before traversing the edge.
  let ρ : C(I, I) := ⟨fun s => ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [s.property.2])⟩, by fun_prop⟩
  have hρ0 : ρ 0 = 0 := by ext; norm_num [ρ]
  have hρ1 : ρ 1 = 1 := by ext; norm_num [ρ]
  have hedge {a b : WallComplement (fun P : C.walls => (P : Set V))}
      (e : a ⟶ b) (s : I) :
      e.toPath.toContinuousPath s = AffineMap.lineMap a.val b.val (ρ s : ℝ) :=
    Quiver.Hom.toContinuousPath_toPath_apply e s
  -- Reparametrize both coordinates so all four sides are single-edge realizations.
  let F := f.comp (ρ.prodMap ρ)
  have hF₀ (s : I) : F (s, 0) = (e₁ 0).toPath.toContinuousPath s := by
    simpa [F, hρ0, hedge] using hf₁ 0 (ρ s)
  have hF₁ (s : I) : F (s, 1) = (e₁ 1).toPath.toContinuousPath s := by
    simpa [F, hρ1, hedge] using hf₁ 1 (ρ s)
  have hG₀ (s : I) : F (0, s) = (e₂ 0).toPath.toContinuousPath s := by
    simpa [F, hρ0, hedge] using hf₂ 0 (ρ s)
  have hG₁ (s : I) : F (1, s) = (e₂ 1).toPath.toContinuousPath s := by
    simpa [F, hρ1, hedge] using hf₂ 1 (ρ s)
  have hb := C.crossingWord_boundary_mem_of_cover ν (fun P => (hν P).le) K x
    (fun b => (e₁ b).toPath) (fun a => (e₂ a).toPath) F
    (by intro b; fin_cases b <;> first | exact hF₀ | exact hF₁)
    (by intro a; fin_cases a <;> first | exact hG₀ | exact hG₁)
    U (fun z => by
      obtain ⟨j, hj⟩ := hcover (ρ.prodMap ρ z)
      exact ⟨j, (hU j).mem_nhds hj⟩) hlocal
  simpa only [Quiver.Path.crossingWord_comp,
    Quiver.Path.crossingWord_reverse _ ν (fun P => (hν P).le),
    Quiver.Path.crossingWord_cons, Quiver.Hom.toPath, Quiver.Path.crossingWord_nil,
    C.segmentCrossingWord_reverse ν (fun P => (hν P).le), mul_one, mul_assoc] using hb

end TauCeti.FinitePolyhedralComplex
