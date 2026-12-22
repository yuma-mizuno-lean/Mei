/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mei.Geometry.ScatteringDiagram.Finite
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct

/-!
# Path products from local crossing formulas

Let `F` be a function on the ambient space with values in the label group of a finite
wall diagram. Suppose that `F` is locally constant off the walls, and that every regular
point of a wall `P` has a neighbourhood in which each admissible segment crossing `P`
has product `F y * (F x)⁻¹`, where `x` and `y` are its endpoints. Then every admissible
path from `x` to `y` has product `F y * (F x)⁻¹`. In particular the diagram is consistent.

This is the local-to-global step of consistency proofs for diagrams built from pointwise
data, such as Bridgeland's reconstruction of a scattering diagram from the sign factors
of a group element: Tom Bridgeland, *Scattering diagrams, Hall algebras and stability
conditions*, [arXiv:1603.00416](https://arxiv.org/abs/1603.00416), §3.4.

Shrink the crossing neighbourhood to a ball avoiding singular support and
all other walls. This converts the local product hypothesis to a signed-letter
identity for `Quiver.Path.lift_crossingWord_eq_mul_inv_of_local`.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (WallComplement AdmissiblePLPath singularSupport)

open Set Filter Topology Mei.Convex

namespace Mei.FiniteWallDiagram

variable {N V H : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {C : FinitePolyhedralComplex h} [Group H] (D : FiniteWallDiagram C H) {F : V → H}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}

/-- If `F` is locally constant off the walls and computes the product of every short
admissible segment crossing a wall near a regular point, then every admissible path from
`x` to `y` has product `F y * (F x)⁻¹`. -/
theorem pathProduct_eq_mul_inv_of_local
    (hF : ∀ θ, (∀ P : C.walls, θ ∉ (P : Set V)) → ∀ᶠ φ in 𝓝 θ, F φ = F θ)
    (hcross : ∀ (P : C.walls) (θ : V), θ ∈ (P : Set V) →
      θ ∉ singularSupport (fun Q : C.walls => (Q : Set V)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : WallComplement (fun Q : C.walls => (Q : Set V)))
        (e : x ⟶ y), dist x.val θ < ε → dist y.val θ < ε →
        (∃ t, (P, t) ∈ WallComplement.crossings x y) →
        D.pathProduct e.toPath = F y.val * (F x.val)⁻¹)
    (p : AdmissiblePLPath x y) : D.pathProduct p = F y.val * (F x.val)⁻¹ := by
  let := h.finiteDimensional
  rw [pathProduct_def]
  apply p.lift_crossingWord_eq_mul_inv_of_local D.normal D.label hF
  intro P θ hP hθ
  obtain ⟨ε, hε, hlocal⟩ := hcross P θ hP hθ
  obtain ⟨r, hr, hreg, -⟩ :=
    TauCeti.exists_ball_subset_compl_singularSupport_and_walls C.isClosed_wall hθ
  obtain ⟨δ, hδ, hiso⟩ := C.exists_ball_orderedCrossings_eq_singleton (P := P) hθ
  refine ⟨_, lt_min hε (lt_min hr hδ), ?_⟩
  intro u v hu hv ht
  simp only [Metric.mem_ball, lt_min_iff] at hu hv
  obtain ⟨huε, hur, huδ⟩ := hu
  obtain ⟨hvε, hvr, hvδ⟩ := hv
  let e : u ⟶ v := ⟨(convex_ball θ r).admissibleSegment_of_disjoint_singularSupport
    (Set.disjoint_left.mpr fun _ hz => hreg hz) hur hvr⟩
  have he := hlocal u v e huε hvε ht
  obtain ⟨t, ht⟩ := ht
  simpa only [pathProduct_def, Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def,
    hiso e huδ hvδ ht, List.reverse_singleton, List.map_singleton, List.prod_singleton] using he

/-- If `F` is locally constant off the walls and computes the product of every short
admissible segment crossing a wall near a regular point, then it computes the product of
every admissible segment. -/
theorem pathProduct_toPath_eq_mul_inv_of_local
    (hF : ∀ θ, (∀ P : C.walls, θ ∉ (P : Set V)) → ∀ᶠ φ in 𝓝 θ, F φ = F θ)
    (hcross : ∀ (P : C.walls) (θ : V), θ ∈ (P : Set V) →
      θ ∉ singularSupport (fun Q : C.walls => (Q : Set V)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : WallComplement (fun Q : C.walls => (Q : Set V)))
        (e : x ⟶ y), dist x.val θ < ε → dist y.val θ < ε →
        (∃ t, (P, t) ∈ WallComplement.crossings x y) →
        D.pathProduct e.toPath = F y.val * (F x.val)⁻¹)
    (e : x ⟶ y) : D.pathProduct e.toPath = F y.val * (F x.val)⁻¹ := by
  exact D.pathProduct_eq_mul_inv_of_local hF hcross e.toPath

/-- A diagram whose single crossings near regular wall points are computed by a function
locally constant off the walls is consistent. -/
theorem consistent_of_local
    (hF : ∀ θ, (∀ P : C.walls, θ ∉ (P : Set V)) → ∀ᶠ φ in 𝓝 θ, F φ = F θ)
    (hcross : ∀ (P : C.walls) (θ : V), θ ∈ (P : Set V) →
      θ ∉ singularSupport (fun Q : C.walls => (Q : Set V)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : WallComplement (fun Q : C.walls => (Q : Set V)))
        (e : x ⟶ y), dist x.val θ < ε → dist y.val θ < ε →
        (∃ t, (P, t) ∈ WallComplement.crossings x y) →
        D.pathProduct e.toPath = F y.val * (F x.val)⁻¹) :
    D.Consistent := D.consistent_def.mpr fun _ _ p q => by
  rw [D.pathProduct_eq_mul_inv_of_local hF hcross p,
    D.pathProduct_eq_mul_inv_of_local hF hcross q]

end Mei.FiniteWallDiagram
