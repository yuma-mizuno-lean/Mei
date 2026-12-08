/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Rational.SemilinearFamily.Basic
public import Mei.Geometry.Convex.Polyhedron.Rational.Map

/-!
# Examples of finite semilinear families

The inclusion of the open unit interval is a finite branch. A disjoint union
of two identity charts counts each chart separately.
-/

public section

open TauCeti (IsLocallyClosedPolyhedron IsRationalSemilinear
  isLocallyClosedPolyhedron_setOf_forall_neg)

namespace TauCeti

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
    Nat.card (F.Fiber w) = 1 := by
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
    Nat.card ((F.sum G).Fiber w) = 2 := by
  have hF := nat_card_fiber_eq_one hFd hFe w
  have hG := nat_card_fiber_eq_one hGd hGe w
  have := Nat.finite_of_card_ne_zero (hF ▸ one_ne_zero)
  have := Nat.finite_of_card_ne_zero (hG ▸ one_ne_zero)
  rw [F.natCard_fiber_sum G, hF, hG]

end Checks

end TauCeti
