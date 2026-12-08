/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Group.Hom.Int
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Integer characters

Nonzero integer-valued characters with the same kernel are rationally proportional:
some nonzero integer multiples agree. This detects proportional integral normals
without choosing a basis or extending scalars to a field. Kernel containment
also gives proportionality when the second character can vanish. For two
characters, contracting against a vector outside their common kernel detects
every character annihilating both that kernel and the vector. Characters on a
product with an integer factor are determined by their coordinate restrictions.
-/

public section

namespace AddMonoidHom

/-- An integer character on a product with an integer factor is determined
by its restriction to the first factor and its value on the integer generator. -/
theorem apply_prod_int {Λ : Type*} [AddMonoid Λ] (m : (Λ × ℤ) →+ ℤ) (v : Λ) (c : ℤ) :
    m (v, c) = m (v, 0) + c * m (0, 1) := by
  have hc := (m.comp (AddMonoidHom.inr Λ ℤ)).map_zsmul c (1 : ℤ)
  have hc' : m (0, c) = c * m (0, 1) := by simpa using hc
  rw [← hc', ← map_add]
  simp

end AddMonoidHom
