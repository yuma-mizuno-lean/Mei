/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Rational.SemilinearFamily.Basic
public import Mei.Geometry.Convex.Polyhedron.Rational.Map

/-!
# Finite semilinear families and finite branches

A finite semilinear family is a finite collection of charts. Each chart has a rational
semilinear domain in a real vector space `V` with an integral lattice and an evaluation map
to a real vector space `W` with its own integral lattice. The evaluation is piecewise
affine: finitely many rational semilinear pieces cover the domain, and on each piece the
evaluation is an affine map whose linear part is rational. Charts need not be proper and
fibers need not be finite. The fiber over a point of `W` records the chart together with
the preimage point, so overlapping images in different charts are not identified.

The evaluation of a chart is a map on its domain, so families with the same domains and the same
values are equal. A family consists of finite branches when on every chart the domain is a finite
union of locally closed rational-normal polyhedra, and the evaluation restricts to an injective
affine map on each of them. Such domains need not be closed, and a finite branch has finite
fibers.

## Main definitions

* `IsRationalPiecewiseAffine`: a map on a rational semilinear domain that is piecewise affine
  with rational linear parts.
* `IsFiniteBranchOn`: a map on a domain that restricts to affine embeddings, with rational
  linear parts, of finitely many locally closed polyhedra covering the domain.
* `FiniteSemilinearFamily`: finitely many charts with rational piecewise-affine evaluation.
* `FiniteSemilinearFamily.fiber`: the fiber over a point, indexed by chart and preimage.
* `FiniteSemilinearFamily.IsFiniteBranch`: every chart is a finite branch.

## Main results

* `FiniteSemilinearFamily.sum`, `FiniteSemilinearFamily.restrict` and
  `FiniteSemilinearFamily.postcomp`: disjoint union, restriction of the charts to a rational
  semilinear set and post-composition of the evaluation with a rational affine map, with their
  fibers (`fiberSumEquiv`, `fiberRestrictEquiv`, `fiberPostcompEquiv`).
* `FiniteSemilinearFamily.isFiniteBranch_sum_iff`, `FiniteSemilinearFamily.IsFiniteBranch.restrict`:
  finite branches are stable under disjoint union and restriction to rational semilinear sets.
* `FiniteSemilinearFamily.IsFiniteBranch.finite_fiber`: a family of finite branches has finite
  fibers.
* `isFiniteBranchOn_id_Ioo`: the inclusion `(0,1) → ℝ` is a finite branch with a domain that is
  not closed.
* `nat_card_fiber_sum_id`: the disjoint union of two copies of `id : ℝ → ℝ` has fibers of
  cardinality two.
-/

public section

open TauCeti (IsLocallyClosedPolyhedron IsRationalSemilinear
  isLocallyClosedPolyhedron_setOf_forall_neg)

namespace TauCeti

variable {N V N' W : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup N'] [AddCommGroup W] [Module ℝ W] {i : N →+ V} {i' : N' →+ W}
  {h : TauCeti.Toric.IsIntegralLattice i} {h' : TauCeti.Toric.IsIntegralLattice i'}

namespace FiniteSemilinearFamily

variable {ι κ : Type*} [Finite ι] [Finite κ] (F : FiniteSemilinearFamily h h' ι)
  (G : FiniteSemilinearFamily h h' κ)

/-- The fiber of a family over `w`: a chart together with a point of its domain evaluating to
`w`. Points of different charts are never identified. -/
@[expose] def fiber (w : W) : Type _ := Σ c, {x : F.domain c // F.eval c x = w}

/-- Transporting a fiber point along equality of families preserves its chart label. -/
theorem fiber_cast_fst {F G : FiniteSemilinearFamily h h' ι} (e : F = G)
    (w : W) (z : F.fiber w) :
    (cast (congrArg (fun F : FiniteSemilinearFamily h h' ι => F.fiber w) e) z).1 = z.1 := by
  subst G
  rfl

/-- The sigma presentation of a finite-branch fiber is finite. -/
theorem IsFiniteBranch.finite_sigmaFiber {F : FiniteSemilinearFamily h h' ι}
    (hF : F.IsFiniteBranch) (w : W) : Finite (F.fiber w) :=
  have := hF.finite_fiber w
  Finite.of_equiv _ (F.fiberSigmaEquiv w)

/-- The fiber of a disjoint union is the disjoint union of the fibers. -/
def sigmaFiberSumEquiv (w : W) : (F.sum G).fiber w ≃ F.fiber w ⊕ G.fiber w :=
  ((F.sum G).fiberSigmaEquiv w).symm.trans <|
    (F.fiberSumEquiv G w).trans <| Equiv.sumCongr (F.fiberSigmaEquiv w) (G.fiberSigmaEquiv w)

/-- The inverse fiber comparison preserves the chart label on each summand. -/
@[simp]
theorem sigmaFiberSumEquiv_symm_apply_fst (w : W) (z : F.fiber w ⊕ G.fiber w) :
    ((F.sigmaFiberSumEquiv G w).symm z).1 = Sum.map Sigma.fst Sigma.fst z := by
  cases z with
  | inl z =>
    change ((F.sum G).fiberSigmaEquiv w
      ((F.fiberSumEquiv G w).symm (.inl ((F.fiberSigmaEquiv w).symm z)))).1 = .inl z.1
    rw [fiberSigmaEquiv_apply_chart, fiberSumEquiv_symm_apply_inl_chart]
    exact congrArg Sum.inl (F.fiberSigmaEquiv_symm_apply_chart w z)
  | inr z =>
    change ((F.sum G).fiberSigmaEquiv w
      ((F.fiberSumEquiv G w).symm (.inr ((G.fiberSigmaEquiv w).symm z)))).1 = .inr z.1
    rw [fiberSigmaEquiv_apply_chart, fiberSumEquiv_symm_apply_inr_chart]
    exact congrArg Sum.inr (G.fiberSigmaEquiv_symm_apply_chart w z)

/-- A disjoint union of families with finite fibers has finite fibers. -/
instance (w : W) [Finite (F.fiber w)] [Finite (G.fiber w)] :
    Finite ((F.sum G).fiber w) :=
  Finite.of_equiv _ (F.sigmaFiberSumEquiv G w).symm

/-- Fiber cardinalities add under disjoint union. -/
theorem nat_card_fiber_sum (w : W) [Finite (F.fiber w)] [Finite (G.fiber w)] :
    Nat.card ((F.sum G).fiber w) = Nat.card (F.fiber w) + Nat.card (G.fiber w) := by
  rw [Nat.card_congr (F.sigmaFiberSumEquiv G w), Nat.card_sum]

/-- Restriction of all charts to a rational semilinear set. -/
@[expose] def restrictTo {P : Set V} (hP : IsRationalSemilinear h P) :
    FiniteSemilinearFamily h h' ι :=
  F.restrict (fun _ => P) (fun c => (F.isRationalPiecewiseAffine c).isRationalSemilinear.inter hP)

/-- A restricted sigma fiber consists of the original fiber points lying in the cut. -/
def sigmaFiberRestrictEquiv {P : Set V} (hP : IsRationalSemilinear h P) (w : W) :
    (F.restrictTo hP).fiber w ≃ {p : F.fiber w // (p.2.val : V) ∈ P} :=
  ((F.restrictTo hP).fiberSigmaEquiv w).symm.trans <|
    (F.fiberRestrictEquiv (fun _ => P) _ w).trans <|
      (F.fiberSigmaEquiv w).subtypeEquiv (by intro p; simp)

@[simp]
theorem sigmaFiberRestrictEquiv_apply_val_fst {P : Set V} (hP : IsRationalSemilinear h P)
    (w : W) (z : (F.restrictTo hP).fiber w) :
    (F.sigmaFiberRestrictEquiv hP w z).val.1 = z.1 := by
  change (F.fiberSigmaEquiv w ((F.fiberRestrictEquiv _ _ w)
    (((F.restrictTo hP).fiberSigmaEquiv w).symm z)).val).1 = z.1
  rw [fiberSigmaEquiv_apply_chart]
  exact (F.fiberRestrictEquiv_apply_chart (fun _ => P) _ w
    (((F.restrictTo hP).fiberSigmaEquiv w).symm z)).trans
    ((F.restrictTo hP).fiberSigmaEquiv_symm_apply_chart w z)

instance {P : Set V} (hP : IsRationalSemilinear h P) (w : W) [Finite (F.fiber w)] :
    Finite ((F.restrictTo hP).fiber w) :=
  Finite.of_equiv _ (F.sigmaFiberRestrictEquiv hP w).symm

end FiniteSemilinearFamily

/-! ### Checks -/

section Checks

variable (h : TauCeti.Toric.IsIntegralLattice (Int.castAddHom ℝ))

/-- The inclusion `(0,1) → ℝ` is a finite branch although its domain is not closed. -/
theorem isFiniteBranchOn_id_Ioo :
    IsFiniteBranchOn h h (Set.Ioo 0 1 : Set ℝ) (Subtype.val : ↥(Set.Ioo 0 1 : Set ℝ) → ℝ) := by
  apply isFiniteBranchOn_iff.mpr
  refine ⟨Unit, inferInstance, fun _ => Set.Ioo 0 1, fun _ => AffineMap.id ℝ ℝ,
    Set.iUnion_const _, fun _ =>
      ⟨?_, TauCeti.Toric.IsRationalLinearMap.id h, Function.injective_id.injOn,
      fun _ _ => rfl⟩⟩
  have hid : TauCeti.Toric.IsRationalFunctional h (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    convert TauCeti.Toric.IsRationalFunctional.realCharacter h (LinearMap.id : ℤ →ₗ[ℤ] ℤ) using 1
    exact h.eq_realCharacter (by intro x; simp)
  let r₀ : ℝ →ᴬ[ℝ] ℝ := (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
  let r₁ : ℝ →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ (-1)
  have hr₀ : TauCeti.Toric.IsRationalFunctional h r₀.toAffineMap.linear := by
    have e : r₀.toAffineMap.linear = -LinearMap.id := LinearMap.ext fun x => by
      rw [ContinuousAffineMap.coe_linear_eq_coe_contLinear]
      simp [r₀]
    rw [e]
    exact hid.neg
  have hr₁ : TauCeti.Toric.IsRationalFunctional h r₁.toAffineMap.linear := by
    have e : r₁.toAffineMap.linear = LinearMap.id := LinearMap.ext fun x => by
      rw [ContinuousAffineMap.coe_linear_eq_coe_contLinear]
      simp [r₁]
    rw [e]
    exact hid
  have := isLocallyClosedPolyhedron_setOf_forall_neg (h := h) (κ := Fin 2) ![r₀, r₁]
    (fun k => by fin_cases k <;> assumption)
  have hset : Set.Ioo (0 : ℝ) 1 = {x | ∀ k : Fin 2, (![r₀, r₁] k) x < 0} := by
    ext x
    simp [Fin.forall_fin_two, r₀, r₁]
  rw [hset]
  exact this

/-- The domain `(0,1)` of the inclusion is not closed in `ℝ`. -/
example : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by simp

variable {h}

/-- A one-chart family evaluating by the identity on the whole line has a single point in each
fiber. -/
private theorem nat_card_fiber_eq_one {F : FiniteSemilinearFamily h h Unit}
    (hd : F.domain () = Set.univ) (he : ∀ x, F.eval () x = x.val) (w : ℝ) :
    Nat.card (F.fiber w) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨(), ⟨w, by simp [hd]⟩, by rw [he]⟩⟩⟩
  rintro ⟨⟨⟩, x, hx⟩ ⟨⟨⟩, y, hy⟩
  rw [he] at hx hy
  obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
  rfl

/-- The disjoint union of two copies of `id : ℝ → ℝ` has fibers of cardinality two: the
coinciding images of the two charts are not identified. -/
theorem nat_card_fiber_sum_id (F G : FiniteSemilinearFamily h h Unit)
    (hFd : F.domain () = Set.univ) (hFe : ∀ x, F.eval () x = x.val)
    (hGd : G.domain () = Set.univ) (hGe : ∀ x, G.eval () x = x.val) (w : ℝ) :
    Nat.card ((F.sum G).fiber w) = 2 := by
  have hF := nat_card_fiber_eq_one hFd hFe w
  have hG := nat_card_fiber_eq_one hGd hGe w
  have := Nat.finite_of_card_ne_zero (hF ▸ one_ne_zero)
  have := Nat.finite_of_card_ne_zero (hG ▸ one_ne_zero)
  rw [F.nat_card_fiber_sum G, hF, hG]

end Checks

end TauCeti
