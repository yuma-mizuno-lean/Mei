/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.Skew.Basic
public import TauCeti.Algebra.PositiveDegrees.Ray.Graph
public import Mei.Algebra.PositiveDegrees.Ray.Basic
public import TauCeti.Algebra.PositiveDegrees.FinitelyGenerated
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Principal exponents of a skew lattice datum

The integral restriction of the skew form gives `p₁* : N_uf → M°`, where
`M°` is the integer dual of `N°`. The principal exponent map
`r(n) = (p₁*(n), n)` is injective even for a degenerate or zero form.
Any positive degree data on `N_uf` induce positive degree data on its image,
with exactly the same finite cutoffs and no saturation assumption.

The normalized principal normal evaluates a character at the normalized vector
in `N°`. For a nonzero unfrozen exponent it is primitive in the principal dual lattice.
It annihilates the principal exponent of its own degree. The projected normal on
the character lattice pulls back to this principal normal.
These are the lattice data for the principal coefficient realization of
Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, §1 and
Appendix B, arXiv:1411.1394v2. The integral lift uses Mathlib's
`LinearMap.codRestrict₂`; positivity and supported rays use the graph construction.
-/

public section

open TauCeti (PositiveDegrees)

noncomputable section

namespace Mei.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] (D : Mei.SkewLatticeDatum N)

/-- The integral restriction `p₁*(n) = {n,-}|N°` of the skew form to an
unfrozen exponent. -/
def principalCharacter : D.unfrozen →ₗ[ℤ] Module.Dual ℤ D.sublattice :=
  (D.form.domRestrict₁₂ D.unfrozen D.sublattice).codRestrict₂
    (Algebra.linearMap ℤ ℚ) Int.cast_injective (fun n m => by
      obtain ⟨a, ha⟩ := D.integral_unfrozen_sublattice n n.property m m.property
      exact ⟨a, ha.symm⟩)

/-- The integral character has the prescribed rational value of the skew form. -/
@[simp]
theorem cast_principalCharacter_apply (n : D.unfrozen) (m : D.sublattice) :
    (D.principalCharacter n m : ℚ) = D.form n m := by
  unfold principalCharacter
  simpa [LinearMap.domRestrict₁₂_apply] using (LinearMap.codRestrict₂_apply
    (D.form.domRestrict₁₂ D.unfrozen D.sublattice)
    (Algebra.linearMap ℤ ℚ) Int.cast_injective _ n m)

/-- The principal exponent map, retaining the unfrozen degree as a second coordinate. -/
def principalEmbedding : D.unfrozen →ₗ[ℤ] (Module.Dual ℤ D.sublattice × D.unfrozen) :=
  D.principalCharacter.prod LinearMap.id

@[simp]
theorem principalEmbedding_apply (n : D.unfrozen) :
    D.principalEmbedding n = (D.principalCharacter n, n) := (rfl)

/-- The principal character `p₁*(n) = {n,-}|_{N°}` vanishes exactly when `n` lies in the
radical of the form, `{-, n} = 0`. The sublattice `N°` has finite index, so it detects the
radical. -/
theorem principalCharacter_eq_zero_iff (n : D.unfrozen) :
    D.principalCharacter n = 0 ↔ D.form.flip n = 0 := by
  constructor
  · intro h
    ext a
    have hc := D.sublattice.toAddSubgroup.nsmul_index_mem a
    have he := D.cast_principalCharacter_apply n ⟨_, hc⟩
    rw [h, LinearMap.zero_apply, Int.cast_zero, map_nsmul, nsmul_eq_mul, eq_comm,
      mul_eq_zero] at he
    have ha := he.resolve_left (Nat.cast_ne_zero.mpr AddSubgroup.FiniteIndex.index_ne_zero)
    rw [LinearMap.flip_apply, LinearMap.zero_apply, D.form_swap (n : N) a, ha, neg_zero]
  · intro h
    ext m
    apply Int.cast_injective (α := ℚ)
    rw [D.cast_principalCharacter_apply, D.form_swap, ← LinearMap.flip_apply, h]
    simp

/-- For the zero form the principal character vanishes. -/
theorem principalCharacter_eq_zero_of_form_eq_zero (hform : D.form = 0) :
    D.principalCharacter = 0 :=
  LinearMap.ext fun n => (D.principalCharacter_eq_zero_iff n).mpr (by ext; simp [hform])

/-- For the zero form the principal lift is `r(n) = (0, n)`: its projection
`ρ(r(n)) = p₁*(n)` to the character lattice is zero. -/
theorem principalEmbedding_eq_of_form_eq_zero (hform : D.form = 0) (n : D.unfrozen) :
    D.principalEmbedding n = (0, n) := by
  rw [principalEmbedding_apply, D.principalCharacter_eq_zero_of_form_eq_zero hform,
    LinearMap.zero_apply]

/-- The principal lift loses no exponents, including degrees in the radical. -/
theorem principalEmbedding_injective : Function.Injective D.principalEmbedding :=
  fun _ _ h => congrArg Prod.snd h

/-- The principal positive monoid is the image of the original positive monoid;
its degree is read from the retained unfrozen exponent. -/
abbrev principalPositiveDegrees (d : PositiveDegrees D.unfrozen) :
    PositiveDegrees (Module.Dual ℤ D.sublattice × D.unfrozen) :=
  d.swappedGraph D.principalCharacter.toAddMonoidHom

variable [Module.Free ℤ N]

/-- The integral normal `κ(n)ν_n` on the principal exponent lattice. It evaluates
the character coordinate on the normalized vector `κ(n)n ∈ N°`. -/
def principalNormal (n : D.unfrozen) :
    Module.Dual ℤ (Module.Dual ℤ D.sublattice × D.unfrozen) :=
  (Module.Dual.eval ℤ D.sublattice (D.sublattice.toAddSubgroup.rayVector n)).comp
    (LinearMap.fst ℤ _ _)

@[simp]
theorem principalNormal_apply (n : D.unfrozen)
    (x : Module.Dual ℤ D.sublattice × D.unfrozen) :
    D.principalNormal n x = x.1 (D.sublattice.toAddSubgroup.rayVector n) := (rfl)

/-- Positive multiples have the same normalized principal normal. -/
theorem principalNormal_zsmul {a : ℤ} (ha : 0 < a) (n : D.unfrozen) :
    D.principalNormal (a • n) = D.principalNormal n := by
  apply LinearMap.ext
  intro x
  simp only [principalNormal_apply, Submodule.coe_smul,
    AddSubgroup.rayVector_zsmul _ ha]

/-- The integral principal normal is primitive for each nonzero unfrozen exponent.
The sublattice freeness assumption follows automatically from finite ambient rank. -/
theorem isPrimitive_principalNormal [Module.Free ℤ D.sublattice]
    {n : D.unfrozen} (hn : n ≠ 0) : TauCeti.IsPrimitive (D.principalNormal n) := by
  let : Module.Free ℤ D.sublattice.toAddSubgroup :=
    inferInstanceAs (Module.Free ℤ D.sublattice)
  have hnN : (n : N) ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp
    (D.sublattice.toAddSubgroup.isPrimitive_rayVector
      (D.sublattice.toAddSubgroup.rayIndex_pos hnN))
  refine TauCeti.isPrimitive_def.mpr
    ⟨Module.Dual.eval ℤ _ (f, (0 : D.unfrozen)), ?_⟩
  simpa only [Module.Dual.eval_apply, principalNormal_apply] using hf

/-- Every nonzero unfrozen exponent has a nonzero principal normal, even if
the skew form vanishes on that exponent. -/
@[simp]
theorem principalNormal_eq_zero_iff (n : D.unfrozen) :
    D.principalNormal n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hv : (D.sublattice.toAddSubgroup.rayVector n : N) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
      intro φ
      have he := LinearMap.congr_fun h (φ.comp D.sublattice.subtype, 0)
      simpa only [principalNormal_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.zero_apply] using he
    by_contra hn
    have hnN : (n : N) ≠ 0 := fun h => hn (Subtype.ext h)
    have hnum := Rat.num_ne_zero.mpr
      (D.sublattice.toAddSubgroup.rayIndex_pos hnN).ne'
    have he := D.sublattice.toAddSubgroup.den_rayIndex_zsmul_rayVector (n : N)
    rw [hv, smul_zero] at he
    exact (smul_ne_zero hnum hnN) he.symm
  · rintro rfl
    apply LinearMap.ext
    intro x
    simp

/-- The normalized integral normal on the projected character lattice. It evaluates
a character at `κ(n)n` and is defined even for a radical degree. -/
def projectedPrincipalNormal (n : D.unfrozen) : Module.Dual ℤ (Module.Dual ℤ D.sublattice) :=
  Module.Dual.eval ℤ D.sublattice (D.sublattice.toAddSubgroup.rayVector n)

/-- Evaluation of the projected normal on a character. -/
@[simp]
theorem projectedPrincipalNormal_apply (n : D.unfrozen) (φ : Module.Dual ℤ D.sublattice) :
    D.projectedPrincipalNormal n φ =
      φ (D.sublattice.toAddSubgroup.rayVector n) := (rfl)

/-- The projected normal pulls back to the principal cylinder normal. -/
@[simp]
theorem projectedPrincipalNormal_comp_fst (n : D.unfrozen) :
    (D.projectedPrincipalNormal n).toAddMonoidHom.comp
        (AddMonoidHom.fst (Module.Dual ℤ D.sublattice) D.unfrozen) =
      (D.principalNormal n).toAddMonoidHom := by
  ext x
  simp

/-- A nonzero degree has a nonzero projected normal, independently of degeneracy
of the skew form. -/
@[simp]
theorem projectedPrincipalNormal_eq_zero_iff (n : D.unfrozen) :
    D.projectedPrincipalNormal n = 0 ↔ n = 0 := by
  constructor
  · intro h
    apply (D.principalNormal_eq_zero_iff n).mp
    apply LinearMap.ext
    intro x
    simpa using LinearMap.congr_fun h x.1
  · rintro rfl
    ext φ
    simp

/-- Normal evaluation on a lifted exponent is the normalized skew pairing. -/
theorem cast_principalNormal_principalEmbedding (n m : D.unfrozen) :
    (D.principalNormal n (D.principalEmbedding m) : ℚ) =
      D.sublattice.toAddSubgroup.rayIndex n * D.form m n := by
  rw [principalNormal_apply, principalEmbedding_apply, cast_principalCharacter_apply,
    D.form_rayVector]

/-- The normalized principal normal `s κ(n) νₙ` evaluates to `c {m, n}` on the principal
exponent of `m`, when `s κ(n) = c`. -/
theorem zsmul_principalNormal_principalEmbedding {n m : D.unfrozen} {c : ℚ} {s k : ℤ}
    (h : s * D.sublattice.toAddSubgroup.rayIndex n = c) (hk : c * D.form m n = k) :
    s * D.principalNormal n (D.principalEmbedding m) = k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, cast_principalNormal_principalEmbedding, ← hk, ← h, mul_assoc]

/-- The integral skew character kills its own normalized ray vector. In
particular, the principal normal annihilates the corresponding principal exponent. -/
@[simp]
theorem principalCharacter_rayVector_self (n : D.unfrozen) :
    D.principalCharacter n (D.sublattice.toAddSubgroup.rayVector n) = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_principalCharacter_apply, D.form_rayVector]
  simp

end Mei.SkewLatticeDatum
