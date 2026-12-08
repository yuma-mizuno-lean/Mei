/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mei.Algebra.PositiveDegrees.Ray.Basic
public import TauCeti.Algebra.PositiveDegrees.Ray.Commensurable

/-!
# Commensurable degrees on supported rays

Two allowed degrees `n`, `n'` are commensurable when `p • n' = q • n` for some nonzero natural
numbers `p`, `q`. In a free integer module, commensurable nonzero allowed degrees lie on a common
supported ray: an allowed degree commensurable with an actual degree of a supported ray is an
actual degree of that ray. In particular, for `m ≠ 0` and nonzero `p`, `q` with `p • m` and
`q • m` allowed, both lie on one supported ray, and `m` is a positive multiple of its generator.

For instance, if `2 • m` and `3 • m` are allowed while `m` is not, then `2 • m` and `3 • m` lie on
a common supported ray of which `m` is not an actual degree.

As background, supported rays index the walls of the abelian-ray description of scattering
diagrams in Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, §1.1
(arXiv:1411.1394v2). This file concerns only degrees and rays.
-/

public section

open TauCeti (PositiveDegrees SupportedRay)

namespace TauCeti


variable {N : Type*} [AddCommGroup N] {d : PositiveDegrees N}

namespace SupportedRay

/-- A vector that is not an allowed degree is not an actual degree of any supported ray. -/
theorem notMem_rayDegrees_of_notMem (w : SupportedRay d) {m : N} (hm : m ∉ d.monoid) :
    m ∉ w.rayDegrees :=
  fun h => hm (w.rayDegrees_subset h)

end SupportedRay

namespace PositiveDegrees

variable (d)

/-- In a free integer module, if `2 • m` and `3 • m` are allowed degrees but `m` is not, then
`2 • m` and `3 • m` are actual degrees of one supported ray, `m` is a positive multiple of its
generator, and `m` is not an actual degree of this ray. -/
theorem exists_supportedRay_two_nsmul_three_nsmul [Module.Free ℤ N] {m : N}
    (h2 : 2 • m ∈ d.monoid) (h3 : 3 • m ∈ d.monoid) (hm : m ∉ d.monoid) :
    ∃ w : SupportedRay d, 2 • m ∈ w.rayDegrees ∧ 3 • m ∈ w.rayDegrees ∧
      m ∉ w.rayDegrees ∧ ∃ a : ℤ, 0 < a ∧ m = a • w.generator := by
  let : HasUniqueDiv N := .of_isTorsionFree ℤ N
  obtain ⟨w, ⟨hw2, hw3⟩, _⟩ := d.existsUnique_supportedRay_nsmul_mem_rayDegrees
    (by rintro rfl; exact hm d.monoid.zero_mem) (by decide) (by decide) h2 h3
  exact ⟨w, hw2, hw3, w.notMem_rayDegrees_of_notMem hm,
    SupportedRay.exists_pos_zsmul_generator_of_nsmul_mem_rayDegrees hw2⟩

end PositiveDegrees

end TauCeti
