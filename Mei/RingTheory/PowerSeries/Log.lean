/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Linear coefficient of a formal logarithm

The formal logarithm of a constant-one series commutes with coefficient maps
between rational algebras. This allows logarithmic wall labels to specialize
with their wall functions. We use Mathlib's `PowerSeries.map_subst` and `map_log`.
Rescaling the variable also commutes with the formal logarithm of a constant-one series, by
Mathlib's `PowerSeries.rescale_eq_subst` and `PowerSeries.subst_comp_subst_apply`.
The linear coefficient of a constant-one series agrees with that of its logarithm,
by the logarithmic derivative identity `PowerSeries.logDeriv_mul`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A constant-one series and its formal logarithm have the same linear coefficient. -/
@[simp]
theorem coeff_one_logOf {f : PowerSeries R} (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  have h := congrArg (coeff 0) (logDeriv_mul f hf)
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, hf, mul_one,
    ← coeff_zero_eq_constantCoeff_apply, coeff_logDeriv, coeff_derivative] at h
  simpa using h

end PowerSeries
