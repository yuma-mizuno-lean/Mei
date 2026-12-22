/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Dual.FiniteIndex
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Algebra.Rat

/-!
# Rational characters along finite-index embeddings

An injective additive map with finite-index image induces an equivalence on
characters valued in a rational algebra. The forward map extends a
character across the embedding; the inverse restricts it. No freeness or finite
rank assumption on the additive groups is needed.

Use `AddMonoidHom.rationalDualExtendEquiv` for extension and restriction.
Here we compare this extension with integral characters after a rational rescaling.
-/

public section

noncomputable section

namespace AddMonoidHom

variable {M N R : Type*} [AddCommGroup M] [AddCommGroup N]
  [Ring R] [Algebra ℚ R]

/-- Composing a character with the index inverse multiplies its values on the image by
the index. For integral characters this is the integral index multiple of the inverse dual. -/
theorem comp_indexInverse_apply_map {A : Type*} [AddCommGroup A] (f : M →+ N)
    (hf : Function.Injective f) (m : M →+ A) (x : M) :
    m.comp (f.indexInverse hf) (f x) = f.range.index • m x := by
  rw [comp_apply, indexInverse_apply_apply, map_nsmul]

/-- The extension of an integral character `m` is `q⁻¹` times any integral character `m'` of
the target with `m' ∘ f = q • m`. -/
theorem rationalDualEquiv_intCast_comp (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] {m : M →+ ℤ} {m' : N →+ ℤ} {q : ℚ} (hq : q ≠ 0)
    (h : ∀ x, (m' (f x) : ℚ) = q * m x) :
    f.rationalDualExtendEquiv R hf ((Int.castAddHom R).comp m) =
      q⁻¹ • (Int.castAddHom R).comp m' := by
  rw [rationalDualExtendEquiv_eq_iff]
  ext x
  have hx : ((m' (f x) : ℤ) : R) = algebraMap ℚ R (q * m x) := by
    rw [← h, map_intCast]
  simp only [comp_apply, smul_apply, Int.coe_castAddHom, hx,
    Algebra.smul_def, ← map_mul, inv_mul_cancel_left₀ hq, map_intCast]

end AddMonoidHom
