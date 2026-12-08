/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Group
public import Mei.Algebra.Lie.InnerAutomorphism

/-!
# Conjugation in algebraic BCH groups

Conjugation by `exp x` in a nilpotent rational Lie algebra's BCH group acts on
logarithms by `exp (ad x)`.

The rational statement comes from Tau Ceti. The comparison of exponential
adjoint actions under change of scalars gives the form over other coefficient rings.
-/

public section

namespace Mei

open LieModule

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

variable [LieRing.IsNilpotent L] {R : Type*} [CommRing R] [LieAlgebra R L]

/-- BCH conjugation is the exponential adjoint action. -/
theorem bch_conj (x y : L) (hx : IsNilpotent (LieAlgebra.ad R L x)) :
    TauCeti.bch (TauCeti.bch x y) (-x) = TauCeti.expAd x hx.exists_pow_apply_eq_zero y := by
  have hx' : IsNilpotent (LieAlgebra.ad ℚ L x) :=
    isNilpotent_toEnd_of_isNilpotent ℚ L L x
  exact (TauCeti.bch_bch_neg_eq_expAd x y).trans
    (expAd_apply_eq_expAd ℚ R x y hx'.exists_pow_apply_eq_zero hx.exists_pow_apply_eq_zero)

end Mei

namespace TauCeti.BCHGroup

open LieModule

variable {L R : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [CommRing R] [LieAlgebra R L]

/-- Conjugation in the BCH group exponentiates the adjoint action. -/
@[simp]
theorem exp_expAd (x y : L) (hx : ∀ z : L, ∃ n : ℕ, (LieAlgebra.ad R L x ^ n) z = 0) :
    exp (TauCeti.expAd x hx y) = exp x * exp y * (exp x)⁻¹ := by
  have hn := isNilpotent_toEnd_of_isNilpotent R L L x
  rw [← Mei.bch_conj x y hn, ← exp_mul_exp, ← exp_mul_exp, exp_neg]

end TauCeti.BCHGroup
