/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mei.Algebra.Lie.BCH.Completion
public import TauCeti.Algebra.PositiveDegrees.Scale.Grading

/-!
# Independence of the positive degree function

Two positive degree functions on the same allowed monoid define canonically
isomorphic completed BCH groups. The comparison is induced by the identity Lie
homomorphism, using the finite-maximum cutoff modulus of
`TauCeti.PositiveDegreeMap.changeDegree` in each direction.

The equivalence preserves exponentials of original Lie elements and convergent
ordered products, and is natural for graded Lie homomorphisms, even when their
cutoff moduli differ. Reflexivity, symmetry and transitivity make successive
changes of degree coherent.

For the multiple `c δ` of a positive degree `δ`, the order-`k` truncation for `c δ` is the
order-`⌊k / c⌋` truncation for `δ`. The order-`k` projection of the change from `δ` to `c δ`
is the identity of Lie algebras applied at order `⌊k / c⌋`, an isomorphism of truncations,
and the reverse change is computed at order `c k`.

The construction uses `TauCeti.GradedLieHom.completedMap`, its composition law and
its independence from the degree map and modulus. In particular, the two cutoff
moduli need not be mutually inverse functions.
-/

public section

open TauCeti.CompletedGroup (projection)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

noncomputable section

universe u

namespace Mei

namespace PositiveDegrees

open TauCeti.PositiveDegrees

variable {N R : Type*} {L : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] (d e p : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [IsPositiveGrading e ℒ]
  [IsPositiveGrading p ℒ]

private theorem changeDegree_completedMap_self (hP : d.monoid = e.monoid) :
    (GradedLieHom.changeDegree e d hP.symm ℒ).completedMap.comp
      (GradedLieHom.changeDegree d e hP ℒ).completedMap =
        MonoidHom.id (d.completedBCHGroup ℒ) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_eq_of_toLieHom_eq _ (GradedLieHom.id ℒ)
    (by simp)).trans GradedLieHom.completedMap_id

/-- Changing a positive degree function on a fixed allowed monoid gives a canonical
isomorphism of completed BCH groups. Its inverse uses the reverse cutoff comparison. -/
def _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver (hP : d.monoid = e.monoid) :
    d.completedBCHGroup ℒ ≃* e.completedBCHGroup ℒ :=
  (GradedLieHom.changeDegree d e hP ℒ).completedMap.toMulEquiv
    (GradedLieHom.changeDegree e d hP.symm ℒ).completedMap
    (changeDegree_completedMap_self d e ℒ hP)
    (changeDegree_completedMap_self e d ℒ hP.symm)

/-- The forward comparison is the completed map of the identity Lie homomorphism. -/
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_apply
    (hP : d.monoid = e.monoid) (x : d.completedBCHGroup ℒ) :
    d.changeDegreeEquivOver e ℒ hP x = (GradedLieHom.changeDegree d e hP ℒ).completedMap x :=
  (rfl)

/-- Reversing the change of degree gives the inverse comparison. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_symm (hP : d.monoid = e.monoid) :
    (d.changeDegreeEquivOver e ℒ hP).symm = e.changeDegreeEquivOver d ℒ hP.symm := by
  apply MulEquiv.ext
  intro x
  rfl

/-- Projection computes the comparison at the canonical finite-maximum source cutoff. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.projection_changeDegreeEquivOver
    (hP : d.monoid = e.monoid) (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    projection k (d.changeDegreeEquivOver e ℒ hP x) =
      ((GradedLieHom.changeDegree d e hP ℒ).truncatedMap k le_rfl).bchGroupMap
        (projection ((PositiveDegreeMap.changeDegree d e hP).modulus k) x) :=
  GradedLieHom.projection_completedMap_bchGroupMap _ k x

/-- Changing to the same degree function is the identity. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_refl :
    d.changeDegreeEquivOver d ℒ rfl = MulEquiv.refl (d.completedBCHGroup ℒ) := by
  apply MulEquiv.ext
  intro x
  exact DFunLike.congr_fun
    ((GradedLieHom.completedMap_eq_of_toLieHom_eq
      (GradedLieHom.changeDegree d d rfl ℒ) (GradedLieHom.id ℒ)
      (by simp)).trans GradedLieHom.completedMap_id) x

/-- Successive changes of degree agree with the direct change. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_trans
    (hde : d.monoid = e.monoid) (hep : e.monoid = p.monoid) :
    (d.changeDegreeEquivOver e ℒ hde).trans (e.changeDegreeEquivOver p ℒ hep) =
      d.changeDegreeEquivOver p ℒ (hde.trans hep) := by
  apply MulEquiv.ext
  intro x
  exact DFunLike.congr_fun
    ((GradedLieHom.completedMap_comp (GradedLieHom.changeDegree e p hep ℒ)
      (GradedLieHom.changeDegree d e hde ℒ)).symm.trans
        (GradedLieHom.completedMap_eq_of_toLieHom_eq _
          (GradedLieHom.changeDegree d p (hde.trans hep) ℒ) (by simp))) x

/-- The comparison commutes with the canonical exponential map from the Lie algebra. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_expToCompletion
    (hP : d.monoid = e.monoid) (x : L) :
    d.changeDegreeEquivOver e ℒ hP (d.expToCompletion ℒ x) = e.expToCompletion ℒ x := by
  rw [changeDegreeEquivOver_apply, GradedLieHom.completedMap_expToCompletion]
  simp

/-- The canonical cutoff modulus controls the change in the completed filtrations.
Applying this also in reverse proves that the two filtrations are cofinal. -/
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_mem_degreeFiltration
    (hP : d.monoid = e.monoid) (k : ℕ)
    {x : d.completedBCHGroup ℒ}
    (hx : x ∈ TauCeti.CompletedGroup.degreeFiltration (d.bchTower ℒ)
      ((PositiveDegreeMap.changeDegree d e hP).modulus k + 1)) :
    d.changeDegreeEquivOver e ℒ hP x ∈
      TauCeti.CompletedGroup.degreeFiltration (e.bchTower ℒ) (k + 1) :=
  (GradedLieHom.changeDegree d e hP ℒ).completedMap_mem_degreeFiltration k hx

variable {ι : Type*}

/-- Finite support at each order is independent of the positive degree function. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.hasFiniteSupport_changeDegreeEquivOver_iff
    (hP : d.monoid = e.monoid)
    (x : ι → d.completedBCHGroup ℒ) :
    TauCeti.CompletedGroup.HasFiniteSupport (fun i => d.changeDegreeEquivOver e ℒ hP (x i)) ↔
      TauCeti.CompletedGroup.HasFiniteSupport x := by
  constructor
  · intro hx
    have h : TauCeti.CompletedGroup.HasFiniteSupport
        (fun i => e.changeDegreeEquivOver d ℒ hP.symm (d.changeDegreeEquivOver e ℒ hP (x i))) := by
      simpa only [changeDegreeEquivOver_apply] using
        (GradedLieHom.changeDegree e d hP.symm ℒ).hasFiniteSupport_completedMap hx
    simpa only [(d.changeDegreeEquivOver_symm e ℒ hP).symm, MulEquiv.symm_apply_apply] using h
  · intro hx
    simpa only [changeDegreeEquivOver_apply] using
      (GradedLieHom.changeDegree d e hP ℒ).hasFiniteSupport_completedMap hx

/-- The canonical comparison preserves convergent products with the smallest index leftmost. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.changeDegreeEquivOver_orderedProd [LinearOrder ι]
    (hP : d.monoid = e.monoid)
    (x : ι → d.completedBCHGroup ℒ) (hx : TauCeti.CompletedGroup.HasFiniteSupport x) :
    d.changeDegreeEquivOver e ℒ hP (TauCeti.CompletedGroup.orderedProd x hx) =
      TauCeti.CompletedGroup.orderedProd (fun i => d.changeDegreeEquivOver e ℒ hP (x i))
        ((d.hasFiniteSupport_changeDegreeEquivOver_iff e ℒ hP x).mpr hx) :=
  GradedLieHom.completedMap_orderedProd _ x hx

section Scale

variable (c : ℕ) [NeZero c]

omit [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
/-- The identity of Lie algebras from the order-`⌊k / c⌋` truncation for `δ` to the order-`k`
truncation for `c δ` is bijective. -/
theorem _root_.TauCeti.PositiveDegrees.bijective_truncatedMap_changeDegree_scale (k : ℕ) :
    Function.Bijective
      ((GradedLieHom.changeDegree d (d.scale c) (d.scale_monoid c).symm ℒ).truncatedMap k
        (PositiveDegreeMap.changeDegree_self_scale_modulus_le d c k)) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rw [GradedLieHom.truncatedMap_mk, GradedLieHom.truncatedMap_mk,
      Submodule.Quotient.eq] at hxy
    rw [Submodule.Quotient.eq]
    simpa only [degreeIdeal_scale, GradedLieHom.changeDegree_apply] using hxy
  · induction y using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, by simp⟩

/-- At order `k`, the change of degree from `δ` to `c δ` is computed from the order-`⌊k / c⌋`
projection. -/
theorem _root_.TauCeti.PositiveDegrees.projection_changeDegreeEquivOver_scale
    (k : ℕ) (x : d.completedBCHGroup ℒ) :
    projection k (d.changeDegreeEquivOver (d.scale c) ℒ (d.scale_monoid c).symm x) =
      ((GradedLieHom.changeDegree d (d.scale c) (d.scale_monoid c).symm ℒ).truncatedMap k
        (PositiveDegreeMap.changeDegree_self_scale_modulus_le d c k)).bchGroupMap
          (projection (k / c) x) :=
  GradedLieHom.projection_completedMap_of_le_bchGroupMap _ k _ x

/-- At order `k`, the change of degree from `c δ` back to `δ` is computed from the order-`c k`
projection. -/
theorem _root_.TauCeti.PositiveDegrees.projection_changeDegreeEquivOver_scale_symm
    (k : ℕ) (x : (d.scale c).completedBCHGroup ℒ) :
    projection k ((d.scale c).changeDegreeEquivOver d ℒ (d.scale_monoid c) x) =
      ((GradedLieHom.changeDegree (d.scale c) d (d.scale_monoid c) ℒ).truncatedMap k
        (PositiveDegreeMap.changeDegree_scale_self_modulus_le d c k)).bchGroupMap
          (projection (c * k) x) :=
  GradedLieHom.projection_completedMap_of_le_bchGroupMap _ k _ x

end Scale

end PositiveDegrees

end Mei

namespace TauCeti.GradedLieHom

open Mei

variable {N M R : Type*} {L L' : Type u}
  [AddCommMonoid N] [AddCommMonoid M] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [DecidableEq N] [DecidableEq M]
  {d e : PositiveDegrees N} {d' e' : PositiveDegrees M}
  {ℒ : N → Submodule R L} {ℳ : M → Submodule R L'}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℒ]
  [IsPositiveGrading d' ℳ] [IsPositiveGrading e' ℳ]
  {T : PositiveDegreeMap d d'} {U : PositiveDegreeMap e e'}

/-- Changes of degree commute with graded completed maps. Only the underlying Lie
homomorphisms must agree; the degree maps and their moduli may differ. -/
theorem changeDegreeEquivOver_naturality (hP : d.monoid = e.monoid)
    (hP' : d'.monoid = e'.monoid) (f : GradedLieHom T ℒ ℳ) (g : GradedLieHom U ℒ ℳ)
    (hfg : f.toLieHom = g.toLieHom) (x : d.completedBCHGroup ℒ) :
    d'.changeDegreeEquivOver e' ℳ hP' (f.completedMap x) =
      g.completedMap (d.changeDegreeEquivOver e ℒ hP x) := by
  have h := completedMap_eq_of_toLieHom_eq
    ((changeDegree d' e' hP' ℳ).comp f) (g.comp (changeDegree d e hP ℒ))
    (by simpa using hfg)
  simpa only [completedMap_comp, MonoidHom.comp_apply,
      ← PositiveDegrees.changeDegreeEquivOver_apply]
    using DFunLike.congr_fun h x

end TauCeti.GradedLieHom
