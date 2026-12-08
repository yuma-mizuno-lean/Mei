/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.DirectedDiagram.Meridian
public import Mei.Geometry.ScatteringDiagram.DirectedDiagram.Localization
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Basic
public import Mei.Geometry.Convex.PolyhedralCochain.Map

/-!
# Joint obstruction cochains

For a diagram consistent at order `k`, the logarithm of an order-`(k + 1)`
loop product belongs to the successive Lie kernel. Summing these logarithms
on the oriented joints of an adapted complex gives a finite obstruction
cochain. Simultaneously reversing the joint orientations and the loops leaves
this cochain unchanged.
The characteristic comparison `jointObstructionCochain_eq_iff` checks equality
with any kernel-valued cochain using the actual loop logarithms in the ambient
truncated Lie algebra. Injectivity of coefficient maps on cochains ensures that
this ambient comparison loses no information through subdivision relations.

Given a loop projection at order `k + 1`, positive isolating triangular meridians
can be chosen so that every homogeneous component of correction degree is
transverse to its geometric degree direction. Their vertices also avoid the affine
spans of incident adapted wall cells and active supports, so these same choices
can serve as local Stokes tests.
Consequently these components belong to the domain of the negative-ray sweep;
zero spatial directions give zero components. The cochain retains its specified
meridians. Independence of those choices and comparison with the coboundary of
crossing defects are separate geometric statements.

The construction combines `DirectedDiagram.exists_positive_isolating_joint_triangle`,
`DirectedDiagram.LoopProjection.exists_pos_joint_loop_obstruction`, and
`PolyhedralCochain.transverseSubmodule`. It follows the central obstruction
construction in Mandel, *Scattering diagrams, theta functions, and refined
tropical curve counts*, proof of Theorem 2.6, and Gross–Hacking–Keel–Kontsevich,
*Canonical bases for cluster algebras*, Appendix C.3.
-/

public section

open TauCeti.FinitePolyhedralComplex (mem_cellsOfCodimension)

open TauCeti (OrientedCell PolyhedralCochain)

open TauCeti (WallComplement AdmissiblePLPath)

open TauCeti (PositiveDegrees IsPositiveGrading)

open TauCeti (DirectedWallSpaces)

noncomputable section

open Set Mei Mei.Convex TauCeti.BCHGroup

namespace Mei.DirectedDiagram

variable {Γ Λ R L V ι : Type*} [AddCommGroup Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ} (D : DirectedDiagram (d := d) h H ι)
  {k : ℕ}

variable (σ : (D.adaptedComplex (k + 1)).joints → OrientedCell h 2)
  (x : (D.adaptedComplex (k + 1)).joints →
    WallComplement (fun j : D.active (k + 1) => (D.wall j).support))
  (γ : ∀ J, AdmissiblePLPath (x J) (x J))

/-- The finite central obstruction cochain for specified oriented joint cells
and arbitrary admissible loops. The geometric meridians are supplied by
`exists_jointObstructionCochain`. -/
def jointObstructionCochain (_hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k) :
    PolyhedralCochain R h (d.truncationMap ℒ (Nat.le_succ k)).ker 2 := by
  classical
  let := Fintype.ofFinite (D.adaptedComplex (k + 1)).joints
  exact ∑ J, PolyhedralCochain.mk (σ J) (D.loopObstruction hk (γ J))

/-- The obstruction cochain is the signed sum of its joint loop coefficients. -/
theorem jointObstructionCochain_def (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k) :
    let _ := Fintype.ofFinite (D.adaptedComplex (k + 1)).joints
    D.jointObstructionCochain σ x γ hσ hk =
      ∑ J, PolyhedralCochain.mk (σ J) (D.loopObstruction hk (γ J)) := by
  classical
  rfl

/-- Equality with the central obstruction can be checked using the actual
loop logarithms in the ambient truncated Lie algebra. In particular, taking
`A` to be a coboundary reduces a kernel-valued obstruction identity to its
ambient geometric comparison. -/
theorem jointObstructionCochain_eq_iff (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k)
    (A : PolyhedralCochain R h (d.truncationMap ℒ (Nat.le_succ k)).ker 2) :
    D.jointObstructionCochain σ x γ hσ hk = A ↔
      let _ := Fintype.ofFinite (D.adaptedComplex (k + 1)).joints
      (∑ J, PolyhedralCochain.mk (σ J)
        (log (L := d.truncatedLie ℒ (k + 1)) (D.levelPathProduct (k + 1) (γ J)))) =
          PolyhedralCochain.map (d.truncationMap ℒ (Nat.le_succ k)).ker.subtype A := by
  classical
  let := Fintype.ofFinite (D.adaptedComplex (k + 1)).joints
  dsimp only
  have hm : PolyhedralCochain.map (d.truncationMap ℒ (Nat.le_succ k)).ker.subtype
      (D.jointObstructionCochain σ x γ hσ hk) =
        ∑ J, PolyhedralCochain.mk (σ J) (log (L := d.truncatedLie ℒ (k + 1))
          (D.levelPathProduct (k + 1) (γ J))) := by
    simp only [jointObstructionCochain_def, map_sum, PolyhedralCochain.map_mk,
      Submodule.subtype_apply, coe_loopObstruction]
  rw [← hm]
  exact (PolyhedralCochain.map_injective
    (d.truncationMap ℒ (Nat.le_succ k)).ker.subtype Subtype.val_injective).eq_iff.symm

/-- Reversing every joint orientation and its loop preserves the cochain. -/
@[simp]
theorem jointObstructionCochain_reverse (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k) :
    D.jointObstructionCochain (fun J => (σ J).reverse) x (fun J => (γ J).reverse)
      (fun J => (σ J).reverse_carrier.trans (hσ J)) hk =
      D.jointObstructionCochain σ x γ hσ hk := by
  classical
  simp only [jointObstructionCochain_def, loopObstruction_reverse,
    map_neg, PolyhedralCochain.mk_reverse, neg_neg]

/-- The obstruction cochain vanishes exactly when every specified joint loop
has identity transport. Thus cancellation in the cochain quotient detects each
individual meridian product, even though that quotient allows subdivision. -/
@[simp]
theorem jointObstructionCochain_eq_zero_iff (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k) :
    D.jointObstructionCochain σ x γ hσ hk = 0 ↔
      ∀ J, D.levelPathProduct (k + 1) (γ J) = 1 := by
  classical
  let := Fintype.ofFinite (D.adaptedComplex (k + 1)).joints
  rw [jointObstructionCochain_def,
    PolyhedralCochain.sum_mk_eq_zero_iff (D.adaptedComplex (k + 1)) σ hσ]
  exact forall_congr' fun J => D.loopObstruction_eq_zero_iff hk (γ J)

/-- Consistency at the next order makes the entire obstruction cochain zero. -/
theorem jointObstructionCochain_eq_zero (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (hk : D.LevelConsistent k)
    (hk' : D.LevelConsistent (k + 1)) : D.jointObstructionCochain σ x γ hσ hk = 0 := by
  classical
  rw [jointObstructionCochain_def]
  apply Finset.sum_eq_zero
  intro J _
  rw [(D.loopObstruction_eq_zero_iff hk (γ J)).mpr
    ((D.levelConsistent_iff_loops (k + 1)).mp hk' _ _), map_zero]

/-- Choose actual positive isolating meridians on all oriented adapted joints,
arbitrarily small at each joint. For a loop projection at the next order,
every correction-degree component of their central cochain
is transverse to its geometric direction, hence can be swept. No consistency
at order `k + 1` is assumed. The chosen vertices avoid the affine spans of
all incident adapted walls and active directed supports. -/
theorem exists_jointObstructionCochain (hk : D.LevelConsistent k)
    (hσ : ∀ J, (σ J).carrier = (J : Set V))
    (ε : (D.adaptedComplex (k + 1)).joints → ℝ) (hε : ∀ J, 0 < ε J)
    (P : D.LoopProjection (k + 1)) :
    ∃ (x : (D.adaptedComplex (k + 1)).joints →
        WallComplement (fun j : D.active (k + 1) => (D.wall j).support))
      (γ : ∀ J, AdmissiblePLPath (x J) (x J)),
      (∀ J, ∃ s : Affine.Triangle ℝ V,
        0 < (σ J).orientation.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
        s.centroid ∈ intrinsicInterior ℝ (J : Set V) ∧
        (γ J).vertices.map WallComplement.val =
          [s.points 0, s.points 1, s.points 2, s.points 0] ∧
        IsCompl (affineSpan ℝ (J : Set V)).direction (vectorSpan ℝ (range s.points)) ∧
        convexHull ℝ (range s.points) ⊆ Metric.ball s.centroid (ε J) ∧
        convexHull ℝ (range s.points) ∩
          ((D.adaptedComplex (k + 1)).codimensionGE 2).support = {s.centroid} ∧
        Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ (J : Set V)) ∧
        (∀ Q ∈ (D.adaptedComplex (k + 1)).joints, Q ≠ (J : Set V) →
          Disjoint (convexHull ℝ (range s.points)) Q) ∧
        (∀ j : D.active (k + 1),
          (convexHull ℝ (range s.points) ∩ (D.wall j).support).Nonempty →
            (J : Set V) ⊆ (D.wall j).support) ∧
        (∀ m Q, Q ∈ (D.adaptedComplex (k + 1)).walls → (J : Set V) ⊆ Q →
          s.points m ∉ affineSpan ℝ Q) ∧
        ∀ m (j : D.active (k + 1)), (J : Set V) ⊆ (D.wall j).support →
          s.points m ∉ affineSpan ℝ (D.wall j).support) ∧
      ∀ n : Γ, d.degree n = (k : ℤ) + 1 →
        let π := (DirectSum.component R Γ (fun m => d.truncatedGrading ℒ (k + 1) m) n) ∘ₗ
          (DirectSum.decomposeLinearEquiv (d.truncatedGrading ℒ (k + 1))).toLinearMap ∘ₗ
          (d.truncationMap ℒ (Nat.le_succ k)).ker.subtype
        PolyhedralCochain.map π (D.jointObstructionCochain σ x γ hσ hk) ∈
          PolyhedralCochain.transverseSubmodule (i (ρ n)) := by
  classical
  have := h.finiteDimensional
  let C := D.adaptedComplex (k + 1)
  let := Fintype.ofFinite C.joints
  have hpoint (J : C.joints) : (intrinsicInterior ℝ (J : Set V)).Nonempty := by
    have hJC := (mem_cellsOfCodimension.mp J.property).1
    exact Set.Nonempty.intrinsicInterior (C.isConvexPolyhedron hJC).convex (C.nonempty J hJC)
  -- Choose a center and a radius where the local obstruction theorem applies.
  choose q hq using hpoint
  choose r hr hlocal using fun J =>
    P.exists_pos_joint_loop_obstruction J.property (hq J)
  have ho (J : C.joints) : (σ J).orientation.IsConormal (affineSpan ℝ (J : Set V)).direction := by
    rw [← hσ J]
    exact (σ J).isConormal
  -- The smaller of the requested radius and the obstruction radius works for all degrees.
  choose s x γ hpos hcenter hvertices hcompl hball hskeleton hfrontier hother hcontains
    hspans hsupports using
    fun J : C.joints => D.exists_positive_isolating_joint_triangle J.property (hq J)
      (σ J).orientation (ho J) (lt_min (hε J) (hr J))
  refine ⟨x, γ, ?_, ?_⟩
  · intro J
    refine ⟨s J, hpos J, ?_, hvertices J, hcompl J, ?_, ?_, hfrontier J, hother J,
      hcontains J, hspans J, hsupports J⟩
    · rw [hcenter J]
      exact hq J
    · rw [hcenter J]
      exact (hball J).trans (Metric.ball_subset_ball (min_le_left _ _))
    · rw [hcenter J]
      exact hskeleton J
  -- Tangent coefficients vanish; all remaining generators are transverse.
  · intro n hn
    dsimp only
    rw [jointObstructionCochain_def, map_sum]
    apply Submodule.sum_mem
    intro J _
    rw [PolyhedralCochain.map_mk]
    by_cases ht : i (ρ n) ∈ (affineSpan ℝ (σ J).carrier).direction
    · have hvertices_ball : ∀ z ∈ (γ J).vertices, z.val ∈ Metric.ball (q J) (r J) := by
        intro z hz
        have hm : z.val ∈ [((s J).points 0), (s J).points 1, (s J).points 2, (s J).points 0] := by
          rw [← hvertices J]
          exact List.mem_map.mpr ⟨z, hz, rfl⟩
        have hp : z.val ∈ range (s J).points := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with he | he | he | he
          all_goals rw [he]; exact mem_range_self _
        exact Metric.ball_subset_ball (min_le_right _ _) (hball J (subset_convexHull ℝ _ hp))
      have hz := (hlocal J (x J) (γ J) hvertices_ball n (by exact_mod_cast hn)).1
        (by simpa only [hσ J] using ht)
      have hz' : DirectSum.decompose (d.truncatedGrading ℒ (k + 1))
          (log (L := d.truncatedLie ℒ (k + 1))
            (D.levelPathProduct (k + 1) (γ J))) n = 0 := Subtype.ext hz
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_loopObstruction,
        LinearEquiv.coe_toLinearMap]
      rw [← DirectSum.apply_eq_component (R := R),
        DirectSum.decomposeLinearEquiv_apply, hz', map_zero]
      exact Submodule.zero_mem _
    · exact PolyhedralCochain.mk_mem_transverseSubmodule (i (ρ n)) (σ J) ht _

end Mei.DirectedDiagram
