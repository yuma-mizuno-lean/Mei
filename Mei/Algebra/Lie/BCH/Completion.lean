/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Group
public import Mei.Algebra.Lie.Graded.PositiveDegreeHom
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup

/-!
# Completed BCH groups and graded homomorphisms

The nilpotent degree truncations of a positively graded Lie algebra give a
surjective tower of BCH groups. Its inverse limit is the completed BCH group.
A graded Lie homomorphism induces a homomorphism of these completions, using
its positive degree map's cutoff modulus. Projections compute this map at finite
order. Identity, composition, filtration estimates and convergent ordered products
are preserved, and the result depends only on the underlying Lie homomorphism,
not on the choice of cutoff modulus.
The canonical exponential of an original Lie element is computed in each finite
quotient and is natural for these completed maps.
For a nilpotent Lie algebra, `PositiveDegrees.bchToCompletion` bundles this map
as a group homomorphism. It is an equivalence when some degree ideal vanishes.

The finite maps use `LieHom.bchGroupMap` and `GradedLieHom.truncatedMap`.
The inverse-limit construction, cutoff comparison and ordered-product law use
`TauCeti.CompletedGroup.map`, `TauCeti.CompletedGroup.map_eq` and
`TauCeti.CompletedGroup.map_orderedProd`, on the compatible-family carrier obtained
from Mathlib's `GrpCat.sectionsSubgroup`.
The canonical BCH homomorphism uses `TauCeti.CompletedGroup.lift`.
-/

public section

open TauCeti (completedGroup)

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

noncomputable section

open CategoryTheory Opposite

universe u

namespace Mei

namespace PositiveDegrees

open TauCeti.PositiveDegrees

variable {N R L : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The BCH group of the order-`k` nilpotent Lie quotient. -/
abbrev _root_.TauCeti.PositiveDegrees.truncatedGroup (k : ℕ) :=
  TauCeti.BCHGroup (d.truncatedLie ℒ k)

/-- The identity in a categorical tower object is the identity of the concrete
BCH quotient at the same cutoff. -/
theorem _root_.TauCeti.PositiveDegrees.groupTower_obj_one (k : ℕ) :
    (1 : (d.bchTower ℒ).obj (op k)) = (1 : d.truncatedGroup ℒ k) := (rfl)

/-- Tower transitions are induced by the Lie quotient transitions. -/
theorem _root_.TauCeti.PositiveDegrees.groupTower_map_hom {k l : ℕᵒᵖ} (f : k ⟶ l) :
    ((d.bchTower ℒ).map f).hom =
      (d.truncationMap ℒ (leOfHom f.unop)).bchGroupMap := by
  simp only [bchTower_map, TauCeti.BCHGroup.truncationMap_eq_map,
    LieHom.bchGroupMap_eq_map]
  rfl

/-- The transition of the BCH tower expressed over the original coefficient ring. -/
theorem _root_.TauCeti.PositiveDegrees.bchTower_map_bchGroupMap {k l : ℕ} (h : k ≤ l)
    (g : d.truncatedGroup ℒ l) :
    (d.bchTower ℒ).map (homOfLE h).op g = (d.truncationMap ℒ h).bchGroupMap g :=
  DFunLike.congr_fun (d.groupTower_map_hom ℒ (homOfLE h).op) g

/-- Quotient projection from a larger cutoff computes the lower BCH coordinate. -/
theorem _root_.TauCeti.PositiveDegrees.bchGroupMap_projection {k l : ℕ} (h : k ≤ l)
    (x : d.completedBCHGroup ℒ) :
    (d.truncationMap ℒ h).bchGroupMap (TauCeti.CompletedGroup.projection l x) =
      TauCeti.CompletedGroup.projection k x := by
  simpa only [TauCeti.BCHGroup.truncationMap_eq_map, LieHom.bchGroupMap_eq_map] using
    TauCeti.BCHGroup.truncationMap_projection d ℒ h x

/-- For a homogeneous element, the finite exponential is invisible precisely when its
coefficient is zero or its degree is above the cutoff. -/
theorem _root_.TauCeti.PositiveDegrees.projection_expToCompletion_eq_one_iff_of_mem
    {n : N} {x : L} (hx : x ∈ ℒ n) (k : ℕ) :
    TauCeti.CompletedGroup.projection k (d.expToCompletion ℒ x) = 1 ↔
      x = 0 ∨ (k : ℤ) < d.degree n := by
  by_cases h : x = 0
  · simp [h]
  · simpa only [h, false_or] using d.projection_expToCompletion_eq_one_iff ℒ (k := k) hx h

/-- Lie elements with zero bracket have commuting completed exponentials. -/
theorem _root_.TauCeti.PositiveDegrees.commute_expToCompletion_of_lie_eq_zero
    {x y : L} (h : ⁅x, y⁆ = 0) :
    Commute (d.expToCompletion ℒ x) (d.expToCompletion ℒ y) := by
  apply TauCeti.CompletedGroup.ext
  intro k
  rw [map_mul, map_mul, projection_expToCompletion, projection_expToCompletion]
  apply TauCeti.BCHGroup.commute_exp_of_lie_eq_zero
  rw [← LieHom.map_lie, h, map_zero]

section Nilpotent

variable [LieRing.IsNilpotent L]

/-- The canonical homomorphism from a nilpotent BCH group to its degree completion. -/
def _root_.TauCeti.PositiveDegrees.bchToCompletion : TauCeti.BCHGroup L →* d.completedBCHGroup ℒ :=
  TauCeti.CompletedGroup.lift (fun k => (d.degreeIdeal ℒ k).mkQ.bchGroupMap) (by
    intro k l h
    -- The lift uses categorical tower objects; state its law on the concrete BCH groups.
    rw [d.groupTower_map_hom]
    change (d.truncationMap ℒ h).bchGroupMap.comp
      (d.degreeIdeal ℒ l).mkQ.bchGroupMap = (d.degreeIdeal ℒ k).mkQ.bchGroupMap
    rw [← LieHom.bchGroupMap_comp]
    congr 1
    ext x
    simp [LieIdeal.mkQ_apply])

/-- The canonical BCH homomorphism is computed by the Lie quotient at each order. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.projection_bchToCompletion (k : ℕ) (g : TauCeti.BCHGroup L) :
    TauCeti.CompletedGroup.projection k (d.bchToCompletion ℒ g) =
      (d.degreeIdeal ℒ k).mkQ.bchGroupMap g := by
  unfold bchToCompletion
  exact TauCeti.CompletedGroup.projection_lift _ _ k g

/-- The canonical homomorphism sends an exponential to its completed exponential. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.bchToCompletion_exp (x : L) :
    d.bchToCompletion ℒ (TauCeti.BCHGroup.exp x) = d.expToCompletion ℒ x := by
  apply TauCeti.CompletedGroup.ext
  intro k
  rw [projection_bchToCompletion, LieHom.bchGroupMap_exp, projection_expToCompletion]

/-- A positive grading with a vanishing cutoff ideal is already complete as a BCH group. -/
theorem _root_.TauCeti.PositiveDegrees.bchToCompletion_bijective
    {k : ℕ} (hk : d.degreeIdeal ℒ k = ⊥) :
    Function.Bijective (d.bchToCompletion ℒ) := by
  have hinj : Function.Injective (d.degreeIdeal ℒ k).mkQ := by
    rw [← LieHom.ker_eq_bot, LieIdeal.mkQ_ker, hk]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply TauCeti.BCHGroup.log.injective
    apply hinj
    have hp := congrArg (fun z => TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)
      (TauCeti.CompletedGroup.projection k z)) hxy
    simpa only [projection_bchToCompletion, LieHom.log_bchGroupMap] using hp
  · intro g
    obtain ⟨x, hx⟩ := LieHom.bchGroupMap_surjective
      (d.degreeIdeal ℒ k).surjective_mkQ (TauCeti.CompletedGroup.projection k g)
    refine ⟨x, TauCeti.CompletedGroup.ext fun l => ?_⟩
    -- Compare at a common upper cutoff, where a representative also determines
    -- the order-k component and hence, by injectivity, the original BCH element.
    obtain ⟨y, hy⟩ := LieHom.bchGroupMap_surjective
      (d.degreeIdeal ℒ (max k l)).surjective_mkQ
      (TauCeti.CompletedGroup.projection (max k l) g)
    have hrep (a : ℕ) (ha : a ≤ max k l) :
        (d.degreeIdeal ℒ a).mkQ.bchGroupMap y = TauCeti.CompletedGroup.projection a g := by
      have he : (d.truncationMap ℒ ha).bchGroupMap
          (TauCeti.CompletedGroup.projection (max k l) g) = TauCeti.CompletedGroup.projection a g :=
        by simpa only [TauCeti.BCHGroup.truncationMap_eq_map, LieHom.bchGroupMap_eq_map] using
          TauCeti.BCHGroup.truncationMap_projection d ℒ ha g
      have hsquare : (d.truncationMap ℒ ha).comp
          (d.degreeIdeal ℒ (max k l)).mkQ = (d.degreeIdeal ℒ a).mkQ := by
        ext z
        simp only [LieHom.comp_apply, LieIdeal.mkQ_apply, truncationMap_mk]
      have hs := congrArg (fun f => f.bchGroupMap y) hsquare
      rw [LieHom.bchGroupMap_comp, MonoidHom.comp_apply] at hs
      exact hs.symm.trans ((congrArg (d.truncationMap ℒ ha).bchGroupMap hy).trans he)
    have hyx : y = x := LieHom.bchGroupMap_injective hinj
      ((hrep k (le_max_left _ _)).trans hx.symm)
    rw [projection_bchToCompletion, ← hyx]
    exact hrep l (le_max_right _ _)

/-- For a bounded positive grading, the BCH group equals its degree completion. -/
def _root_.TauCeti.PositiveDegrees.bchCompletionEquiv {k : ℕ} (hk : d.degreeIdeal ℒ k = ⊥) :
    TauCeti.BCHGroup L ≃* d.completedBCHGroup ℒ :=
  MulEquiv.ofBijective (d.bchToCompletion ℒ) (d.bchToCompletion_bijective ℒ hk)

/-- The bounded-completion equivalence is the canonical BCH homomorphism. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.bchCompletionEquiv_apply
    {k : ℕ} (hk : d.degreeIdeal ℒ k = ⊥) (g : TauCeti.BCHGroup L) :
    d.bchCompletionEquiv ℒ hk g = d.bchToCompletion ℒ g := (rfl)

/-- The inverse bounded-completion equivalence recovers the original exponential. -/
@[simp]
theorem _root_.TauCeti.PositiveDegrees.bchCompletionEquiv_symm_expToCompletion
    {k : ℕ} (hk : d.degreeIdeal ℒ k = ⊥)
    (x : L) :
    (d.bchCompletionEquiv ℒ hk).symm (d.expToCompletion ℒ x) = TauCeti.BCHGroup.exp x := by
  rw [← bchToCompletion_exp, ← bchCompletionEquiv_apply d ℒ hk, MulEquiv.symm_apply_apply]

end Nilpotent

end PositiveDegrees

end Mei

namespace TauCeti.GradedLieHom

open Mei

variable {N M P R : Type*} {L L' L'' : Type u}
  [AddCommMonoid N] [AddCommMonoid M] [AddCommMonoid P]
  [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [DecidableEq N] [DecidableEq M] [DecidableEq P]
  {d : PositiveDegrees N} {e : PositiveDegrees M} {p : PositiveDegrees P}
  {ℒ : N → Submodule R L} {ℳ : M → Submodule R L'} {ℋ : P → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ] [IsPositiveGrading p ℋ]
  {T : PositiveDegreeMap d e} {U : PositiveDegreeMap e p}

/-- A graded Lie homomorphism gives a map of group towers reindexed by any
monotone cutoff at least as large as its modulus. -/
def groupTowerMap (f : GradedLieHom T ℒ ℳ) (μ : ℕ →o ℕ)
    (hT : ∀ k, T.modulus k ≤ μ k) :
    μ.toFunctor.op ⋙ d.bchTower ℒ ⟶ e.bchTower ℳ where
  app k := GrpCat.ofHom (f.truncatedMap k.unop (hT k.unop)).bchGroupMap
  naturality {k l} h := by
    apply GrpCat.hom_ext
    -- Pass from the reindexed categorical arrows to their BCH truncation homomorphisms.
    change (f.truncatedMap l.unop (hT l.unop)).bchGroupMap.comp
        (BCHGroup.truncationMap d ℒ (μ.monotone (leOfHom h.unop))) =
      (BCHGroup.truncationMap e ℳ (leOfHom h.unop)).comp
        (f.truncatedMap k.unop (hT k.unop)).bchGroupMap
    simp only [BCHGroup.truncationMap_eq_map, ← LieHom.bchGroupMap_eq_map,
      ← LieHom.bchGroupMap_comp]
    exact congrArg (fun h => h.bchGroupMap)
      (f.truncationMap_comp_truncatedMap_of_le (μ.monotone (leOfHom h.unop))
        (leOfHom h.unop) (hT l.unop) (hT k.unop)).symm

/-- The order-`k` tower map is the BCH map of the corresponding Lie truncation map. -/
@[simp]
theorem groupTowerMap_app_hom (f : GradedLieHom T ℒ ℳ) (μ : ℕ →o ℕ)
    (hT : ∀ k, T.modulus k ≤ μ k) (k : ℕᵒᵖ) :
    ((f.groupTowerMap μ hT).app k).hom =
      (f.truncatedMap k.unop (hT k.unop)).bchGroupMap := (rfl)

/-- The projected completed map written using the BCH map of an \`R\`-linear Lie homomorphism. -/
theorem projection_completedMap_bchGroupMap (f : GradedLieHom T ℒ ℳ) (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    TauCeti.CompletedGroup.projection k (f.completedMap x) =
      (f.truncatedMap k le_rfl).bchGroupMap
        (TauCeti.CompletedGroup.projection (T.modulus k) x) := by
  simpa only [LieHom.bchGroupMap_eq_map] using f.projection_completedMap k x

/-- At a larger source cutoff, use the BCH map of the corresponding \`R\`-linear Lie map. -/
theorem projection_completedMap_of_le_bchGroupMap (f : GradedLieHom T ℒ ℳ) (k : ℕ)
    {a : ℕ} (ha : T.modulus k ≤ a) (x : d.completedBCHGroup ℒ) :
    TauCeti.CompletedGroup.projection k (f.completedMap x) =
      (f.truncatedMap k ha).bchGroupMap (TauCeti.CompletedGroup.projection a x) := by
  simpa only [LieHom.bchGroupMap_eq_map] using f.projection_completedMap_of_le ha x

/-- The finite projection formula uniquely characterizes the completed homomorphism. -/
theorem completedMap_unique (f : GradedLieHom T ℒ ℳ)
    (g : d.completedBCHGroup ℒ →* e.completedBCHGroup ℳ)
    (hg : ∀ k, (TauCeti.CompletedGroup.projection k).comp g =
      (f.truncatedMap k le_rfl).bchGroupMap.comp
        (TauCeti.CompletedGroup.projection (T.modulus k))) : g = f.completedMap := by
  ext x : 1
  refine TauCeti.CompletedGroup.ext fun k => ?_
  exact (DFunLike.congr_fun (hg k) x).trans (f.projection_completedMap_bchGroupMap k x).symm

/-- Graded homomorphisms with the same underlying Lie map induce the same completed
homomorphism, even when their degree maps or cutoff moduli differ. -/
theorem completedMap_eq_of_toLieHom_eq {T' : PositiveDegreeMap d e}
    (f : GradedLieHom T ℒ ℳ) (g : GradedLieHom T' ℒ ℳ)
    (hfg : f.toLieHom = g.toLieHom) : f.completedMap = g.completedMap :=
  f.completedMap_congr g (DFunLike.congr_fun hfg)

/-- Completed maps respect composition at the fixed identity degree map. -/
@[simp]
theorem completedMap_compId {ℳ : N → Submodule R L'} {ℋ : N → Submodule R L''}
    [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
    [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (g.compId f).completedMap = g.completedMap.comp f.completedMap :=
  (completedMap_eq_of_toLieHom_eq (g.compId f) (g.comp f) (by simp)).trans
    (completedMap_comp g f)

variable {ι : Type*}

/-- A completed coefficient map can only remove projected nonidentity labels,
using any source cutoff large enough for the target order. -/
theorem mulSupport_projection_completedMap_subset (f : GradedLieHom T ℒ ℳ)
    (c : ι → d.completedBCHGroup ℒ) (k : ℕ) {a : ℕ} (ha : T.modulus k ≤ a) :
    Function.mulSupport (fun j => TauCeti.CompletedGroup.projection k (f.completedMap (c j))) ⊆
      Function.mulSupport (fun j => TauCeti.CompletedGroup.projection a (c j)) := by
  simp only [f.projection_completedMap_of_le_bchGroupMap k ha]
  -- Identify categorical tower identities with the concrete BCH quotient identities.
  convert Function.mulSupport_comp_subset (f.truncatedMap k ha).bchGroupMap.map_one
    (fun j => TauCeti.CompletedGroup.projection a (c j)) using 1 <;> rfl

attribute [simp] completedMap_comp completedMap_orderedProd

end TauCeti.GradedLieHom
