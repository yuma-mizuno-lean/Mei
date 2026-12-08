/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Toric.Algebraic.IntegralAffine
public import Mei.Geometry.Toric.Algebraic.Lattice
public import Mei.Analysis.Convex.Exposed

/-!
# Lattice lifts and translations of integral affine equivalences

Scalar extension lifts integral linear automorphisms to zero-translation affine
automorphisms. Translations form the kernel of the projection to the lattice
automorphism group. Integral affine transport also preserves exposed subsets.
-/

public section

namespace TauCeti.Toric

/-! ### The integral affine symmetry group -/

namespace IntegralAffineEquiv

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'}

/-- The underlying affine equivalence is the zero-translation real extension. -/
@[simp] theorem ofLatticeEquiv_toAffineEquiv (h : IsIntegralLattice i)
    (h' : IsIntegralLattice i') (σ : N ≃+ N') :
    (ofLatticeEquiv h h' σ).toAffineEquiv = (h.extendEquiv h' σ).toAffineEquiv := by
  ext x
  -- Both coercions to functions evaluate the corresponding affine equivalence.
  change ofLatticeEquiv h h' σ x = h.extendEquiv h' σ x
  rw [ofLatticeEquiv_apply, ← LinearEquiv.coe_toLinearMap, h.extendEquiv_toLinearMap]

variable (h : IsIntegralLattice i)

/-- Group inversion agrees with the existing inverse equivalence. -/
@[simp↓]
theorem inv_apply (e : IntegralAffineEquiv h h) (x : V) :
    e⁻¹ x = e.symm x := by rw [inv_def]

/-- Forgetting the integral data respects composition. -/
def toAffineEquivHom : IntegralAffineEquiv h h →* (V ≃ᵃ[ℝ] V) where
  toFun := toAffineEquiv
  map_one' := one_toAffineEquiv
  map_mul' := mul_toAffineEquiv

/-- The affine homomorphism keeps the given real affine equivalence. -/
@[simp] theorem toAffineEquivHom_apply (e : IntegralAffineEquiv h h) :
    toAffineEquivHom h e = e.toAffineEquiv := by rfl

/-- The lattice part of an integral affine symmetry, as a group homomorphism.
Mathlib uses an additive group for `AddAut`, so its multiplicative tag records composition. -/
def latticeHom : IntegralAffineEquiv h h →* Multiplicative (AddAut N) where
  toFun e := Multiplicative.ofAdd e.latticeEquiv
  map_one' := congrArg Multiplicative.ofAdd (one_latticeEquiv (h := h))
  map_mul' e f := congrArg Multiplicative.ofAdd (mul_latticeEquiv e f)

/-- The lattice homomorphism returns the specified integral lattice map. -/
@[simp] theorem latticeHom_apply (e : IntegralAffineEquiv h h) :
    latticeHom h e = Multiplicative.ofAdd e.latticeEquiv := by rfl

/-- The zero-translation lift is compatible with composition of lattice automorphisms. -/
noncomputable def latticeLift : Multiplicative (AddAut N) →* IntegralAffineEquiv h h where
  toFun σ := ofLatticeEquiv h h σ.toAdd
  map_one' := by
    exact ofLatticeEquiv_refl h
  map_mul' σ τ := by
    rw [mul_def]
    exact ofLatticeEquiv_trans h h h τ.toAdd σ.toAdd

/-- The lifted lattice action evaluates by scalar extension. -/
@[simp↓] theorem latticeLift_apply (σ : Multiplicative (AddAut N)) (x : V) :
    latticeLift h σ x = h.extend i σ.toAdd.toAddMonoidHom x :=
  ofLatticeEquiv_apply σ.toAdd x

/-- The affine projection of a lifted lattice automorphism is its zero-translation extension. -/
@[simp] theorem latticeLift_toAffineEquiv (σ : Multiplicative (AddAut N)) :
    (latticeLift h σ).toAffineEquiv = (h.extendEquiv h σ.toAdd).toAffineEquiv :=
  ofLatticeEquiv_toAffineEquiv h h σ.toAdd

/-- The lift retains its input lattice automorphism. -/
@[simp] theorem latticeLift_latticeEquiv (σ : Multiplicative (AddAut N)) :
    (latticeLift h σ).latticeEquiv = σ.toAdd :=
  ofLatticeEquiv_latticeEquiv σ.toAdd

/-- The zero-translation lift is a section of the lattice homomorphism. -/
theorem latticeHom_latticeLift (σ : Multiplicative (AddAut N)) :
    latticeHom h (latticeLift h σ) = σ := by
  rw [latticeHom_apply, latticeLift_latticeEquiv]
  rfl

/-- Every integral lattice automorphism is realized by a global integral affine symmetry. -/
theorem latticeHom_surjective : Function.Surjective (latticeHom h) :=
  fun σ => ⟨latticeLift h σ, latticeHom_latticeLift h σ⟩

/-- The underlying affine equivalence is translation by the given real vector. -/
@[simp] theorem constVAddHom_toAffineEquiv (v : Multiplicative V) :
    (constVAddHom h v).toAffineEquiv = AffineEquiv.constVAdd ℝ V v.toAdd := by
  rw [constVAddHom_apply, constVAdd_toAffineEquiv]

/-- A real translation has the identity integral linear part. -/
@[simp] theorem constVAddHom_latticeEquiv (v : Multiplicative V) :
    (constVAddHom h v).latticeEquiv = AddEquiv.refl N := by
  rw [constVAddHom_apply, constVAdd_latticeEquiv]

/-- Translations act trivially on the integral tangent lattice. -/
theorem latticeHom_constVAddHom (v : Multiplicative V) :
    latticeHom h (constVAddHom h v) = 1 := by
  rw [latticeHom_apply, constVAddHom_latticeEquiv]
  rfl

/-- Every integral affine symmetry is its canonical zero-translation lattice lift
followed by translation by its value at the origin. -/
theorem eq_constVAddHom_mul_latticeLift (e : IntegralAffineEquiv h h) :
    e = constVAddHom h (Multiplicative.ofAdd (e 0)) * latticeLift h (latticeHom h e) := by
  ext x
  rw [mul_apply, constVAddHom_apply, constVAdd_apply, latticeLift_apply, latticeHom_apply]
  have he := congrFun e.toAffineEquiv.toAffineMap.decomp x
  simp only [Pi.add_apply, AffineEquiv.linear_toAffineMap] at he
  rw [e.linear_eq_extend] at he
  exact he.trans (add_comm _ _)

/-- The kernel of the lattice homomorphism consists exactly of real translations. -/
theorem ker_latticeHom : (latticeHom h).ker = (constVAddHom h).range := by
  ext e
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro he
    refine ⟨Multiplicative.ofAdd (e 0), ?_⟩
    simpa only [he, map_one, mul_one] using (eq_constVAddHom_mul_latticeLift h e).symm
  · rintro ⟨v, rfl⟩
    exact latticeHom_constVAddHom h v

end IntegralAffineEquiv

namespace IntegralAffineEquiv

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedAddCommGroup V'] [NormedSpace ℝ V] [NormedSpace ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  {h : IsIntegralLattice i} {h' : IsIntegralLattice i'}

/-- The bundled continuous affine equivalence evaluates as the original map. -/
@[simp]
theorem toContinuousAffineEquiv_apply (e : IntegralAffineEquiv h h') (x : V) :
    e.toContinuousAffineEquiv x = e x :=
  congrFun e.coe_toContinuousAffineEquiv x

/-- Forgetting continuity recovers the underlying affine equivalence. -/
@[simp]
theorem toContinuousAffineEquiv_toAffineEquiv (e : IntegralAffineEquiv h h') :
    e.toContinuousAffineEquiv.toAffineEquiv = e.toAffineEquiv := by
  ext x
  exact e.toContinuousAffineEquiv_apply x

end IntegralAffineEquiv

end TauCeti.Toric
