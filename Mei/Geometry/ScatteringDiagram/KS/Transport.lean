/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mei.Geometry.ScatteringDiagram.KS.Equivalence
public import Mei.Algebra.Lie.BCH.Sign.Basic
public import TauCeti.Geometry.ScatteringDiagram.KS.Transport

/-!
# Consistent completed KS diagrams are classified by their transport

For an arbitrary KS space, two consistent completed KS diagrams are equivalent exactly
when their transports from the positive degree point to the negative one agree. More
precisely, every finite path product of a consistent completed diagram is the quotient
of the negative sign factors of this transport at its endpoints.

At each cutoff the path product of the underlying finite wall diagram agrees
with the KS path product. This lets us apply Tau Ceti's transport formulas
to diagrams indexed by a fixed sequence of complexes.

This is the classification of consistent diagrams by their chamber transport in
Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416). It uses
`PositiveDegrees.signFactorizationEquiv`, the orthogonal wall labels of `KSComplex`, and
Tau Ceti’s common-apex construction `TauCeti.exists_mem_open_transverse_lineMaps`.
No finite generation of the positive monoid is needed. For the continuous-dual KS space,
`Mei.Geometry.ScatteringDiagram.KS.Reconstruction.Classification` identifies each
consistent diagram with a reconstruction.
-/

public section

open TauCeti (KSComplex)

open TauCeti (KSSpace)

open TauCeti (FinitePolyhedralComplex)

open TauCeti.CompletedGroup (projection)

open TauCeti (signSubalgebra)

open TauCeti (WallComplement AdmissiblePLPath exists_mem_open_transverse_lineMaps)

open TauCeti (PositiveDegrees IsPositiveGrading)

noncomputable section

open Set Mei.Convex

open Mei

namespace TauCeti.KSComplex

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k : ℕ} (D : KSComplex s d ℒ C k)

/-- A wall label lies in the sign subgroup of `σ` for `φ` as soon as every retained
nonzero degree vanishing at one point of the wall has sign `σ` under `φ`. -/
theorem label_mem_bchSubgroup_signSubalgebra (P : C.walls) {θ : V}
    (hθ : θ ∈ (P : Set V)) {φ : N →+ ℝ} {σ : SignType}
    (hφ : ∀ n ∈ d.cutoff k \ {0}, s.evaluation θ n = 0 → SignType.sign (φ n) = σ) :
    D.label P ∈ (signSubalgebra (d.truncatedGrading ℒ k) φ σ).bchSubgroupOver := by
  rw [← PositiveDegrees.truncatedSignSubgroup_eq_bchSubgroupOver]
  exact s.labelSubgroup_le_truncatedSignSubgroup hθ hφ (D.label_mem P)

/-- Starting where every retained nonzero degree has the nonzero sign `σ`, every
allowed point `y` is reached by an admissible path whose product lies in the sign
subgroup of `-σ` at `y`. -/
theorem exists_pathProduct_mem_bchSubgroup_signSubalgebra {σ : SignType} (hσ : σ ≠ 0)
    {x : WallComplement (fun P : C.walls => (P : Set V))}
    (hx : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (s.evaluation x.val n) = σ)
    (y : WallComplement (fun P : C.walls => (P : Set V))) :
    ∃ p : AdmissiblePLPath x y, D.toFiniteWallDiagram.pathProduct p ∈
      (signSubalgebra (d.truncatedGrading ℒ k) (s.evaluation y.val) (-σ)).bchSubgroupOver := by
  let := h.finiteDimensional
  have heval (u v : V) (t : ℝ) (n : N) : s.evaluation (AffineMap.lineMap u v t) n =
      (1 - t) * s.evaluation u n + t * s.evaluation v n := by
    simp [AffineMap.lineMap_apply_module]
  -- The open convex region where every retained degree has sign `σ`.
  let U : Set V := {θ | ∀ n ∈ d.cutoff k \ {0}, SignType.sign (s.evaluation θ n) = σ}
  have hU : IsOpen U := s.isOpen_setOf_forall_sign_evaluation_eq (d.finite_cutoff k).sdiff hσ
  have hUc : Convex ℝ U := s.convex_setOf_forall_sign_evaluation_eq _ σ
  obtain ⟨v, hvU, hv, htrans, hreg⟩ := exists_mem_open_transverse_lineMaps
    (fun P : C.walls => (P : Set V))
    (fun P => C.isConvexPolyhedron (C.mem_cells_of_mem_walls P.property))
    (fun P => C.finrank_direction_add_one_of_mem_walls P.property) (![x.val, y.val] : Fin 2 → V)
    (by intro j; fin_cases j <;> first | exact x.notMem | exact y.notMem) hU ⟨x.val, hx⟩
  let z : WallComplement (fun P : C.walls => (P : Set V)) := ⟨v, hv⟩
  have hxz : WallComplement.AdmissibleSegment x z :=
    ⟨fun P _ => htrans 0 P, fun t _ => hreg 0 t⟩
  have hyz : WallComplement.AdmissibleSegment y z :=
    ⟨fun P _ => htrans 1 P, fun t _ => hreg 1 t⟩
  refine ⟨((Quiver.Path.nil : AdmissiblePLPath x x).cons (PLift.up hxz)).cons
    (PLift.up hyz.symm), D.toFiniteWallDiagram.pathProduct_mem _ ?_⟩
  rintro ⟨j, P, t⟩ hj
  simp only [Quiver.Path.mem_crossingEvents_cons, Quiver.Path.crossingEvents_nil,
    Set.mem_empty_iff_false, false_or, WallComplement.mem_crossings] at hj
  rw [toFiniteWallDiagram_label]
  rcases hj with ⟨-, ht, hP⟩ | ⟨-, ht, hP⟩
  · -- On the first segment no retained degree vanishes, since `U` is convex.
    refine D.label_mem_bchSubgroup_signSubalgebra P hP fun n hn h0 => ?_
    have hs := hUc.lineMap_mem (hx : x.val ∈ U) hvU ht n hn
    rw [h0, sign_zero] at hs
    exact (hσ hs.symm).elim
  · -- On the second segment a vanishing retained degree has sign `-σ` at `y`.
    refine D.label_mem_bchSubgroup_signSubalgebra P hP fun n hn h0 => ?_
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact y.notMem P (by simpa using hP)
    exact sign_eq_neg_of_convexCombination_eq_zero hσ (hvU n hn) ht.1
      (lt_of_le_of_ne ht.2 ht1) ((heval _ _ _ _).symm.trans h0)

/-- In a consistent KS complex, the product from a point positive on every retained
nonzero degree to an allowed point `y` is the negative sign factor at `y` of the
product to any point negative on every retained nonzero degree. -/
theorem pathProduct_eq_signFactorizationEquiv_symm_neg
    (hD : D.toFiniteWallDiagram.Consistent)
    {x y z : WallComplement (fun P : C.walls => (P : Set V))}
    (hx : ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation x.val n)
    (hz : ∀ n ∈ d.cutoff k \ {0}, s.evaluation z.val n < 0)
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x z) :
    D.toFiniteWallDiagram.pathProduct p =
      ((PositiveDegrees.signFactorizationEquiv d ℒ (s.evaluation y.val) k).symm
        (D.toFiniteWallDiagram.pathProduct q) .neg : d.truncatedGroup ℒ k) := by
  have hc := D.consistent_toFiniteWallDiagram_iff.mp hD
  rw [toFiniteWallDiagram_pathProduct, toFiniteWallDiagram_pathProduct,
    hc.pathProduct_eq_transport p, hc.pathProduct_eq_transport q]
  exact hc.transport_eq_negative_sign_factor hx hz

end TauCeti.KSComplex

namespace Mei.CompletedDiagram

open TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq N]
  {i : (N →+ ℤ) →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C E : ℕ → FinitePolyhedralComplex h} (D : CompletedDiagram s d ℒ C)

/-- Every finite path product of a consistent completed diagram is the quotient of the
negative sign factors at its endpoints of the transport from the positive degree point
to the negative one, with the target factor on the left. -/
theorem pathProduct_eq_signFactorizationEquiv_symm_neg_mul_inv (hD : D.Consistent) (k : ℕ)
    {x y : WallComplement (fun P : (C k).walls => (P : Set V))}
    (p : AdmissiblePLPath x y) :
    (D.diagram k).toFiniteWallDiagram.pathProduct p =
      ((signFactorizationEquiv d ℒ (s.evaluation y.val) k).symm
          (projection k (D.transport hD D.degreePoint D.negDegreePoint)) .neg :
        d.truncatedGroup ℒ k) *
      ((signFactorizationEquiv d ℒ (s.evaluation x.val) k).symm
          (projection k (D.transport hD D.degreePoint D.negDegreePoint)) .neg :
        d.truncatedGroup ℒ k)⁻¹ := by
  rw [TauCeti.KSComplex.toFiniteWallDiagram_pathProduct]
  exact ((D.diagram k).consistent_toFiniteWallDiagram_iff.mp
    ((consistent_iff D).mp hD k) |>.pathProduct_eq_transport p).trans
      (hD.toTauCeti.level_transport_eq_negative_sign_factors (k := k) x y)

/-- Two consistent completed diagrams are equivalent exactly when their transports
from the positive degree point to the negative one agree. -/
theorem equivalent_iff_transport_eq (F : CompletedDiagram s d ℒ E)
    (hD : D.Consistent) (hF : F.Consistent) :
    D.Equivalent F ↔ D.transport hD D.degreePoint D.negDegreePoint =
      F.transport hF F.degreePoint F.negDegreePoint := by
  refine Iff.trans ?_ (hD.toTauCeti.equivalent_iff_transport_degreePoint_eq hF.toTauCeti)
  rw [equivalent_iff, TauCeti.CompletedDiagram.equivalent_iff]
  apply forall_congr'
  intro k
  simp only [TauCeti.KSComplex.toFiniteWallDiagram_pathProduct]
  exact ⟨TauCeti.KSComplex.Equivalent.of_pathProduct_eq,
    fun he _ _ _ _ p q => he.pathProduct_eq p q⟩

end Mei.CompletedDiagram
