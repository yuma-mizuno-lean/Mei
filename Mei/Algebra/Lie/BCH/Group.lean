/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import Mathlib.Data.Finset.NoncommProd

/-!
# Products in BCH groups and change of scalars

The group is `TauCeti.BCHGroup`. Pairwise commuting finite families exponentiate their
sum to the unordered product of their exponentials. A Lie map over a commutative
rational algebra acts on the BCH group by restricting the map to rational scalars.
-/

public section

noncomputable section

namespace TauCeti.BCHGroup

variable {L : Type*}

/-- A trivial Lie algebra has a trivial BCH group. -/
instance [Subsingleton L] : Subsingleton (BCHGroup L) :=
  log.subsingleton

variable [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]

/-- Group elements whose logarithms have zero Lie bracket commute. -/
theorem commute_of_lie_log_eq_zero (g h : BCHGroup L) (hgh : ⁅log g, log h⁆ = 0) :
    Commute g h := by
  simpa only [exp_log] using commute_exp_of_lie_eq_zero hgh

/-- A finite family of pairwise commuting Lie algebra elements has additive exponential
coordinates: the exponential of the sum is the unordered product of the exponentials. -/
theorem exp_sum_of_lie_eq_zero {ι : Type*} (s : Finset ι) (x : ι → L)
    (h : (s : Set ι).Pairwise fun i j => ⁅x i, x j⁆ = 0) :
    exp (∑ i ∈ s, x i) = s.noncommProd (fun i => exp (x i))
      (h.imp fun _ _ hij => commute_exp_of_lie_eq_zero hij) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.noncommProd_empty, exp_zero]
  | cons a s ha ih =>
    have hs : (s : Set ι).Pairwise fun i j => ⁅x i, x j⁆ = 0 :=
      h.mono (Finset.coe_subset.mpr (Finset.subset_cons ha))
    have ha' : ⁅x a, ∑ i ∈ s, x i⁆ = 0 := by
      rw [lie_sum]
      exact Finset.sum_eq_zero fun j hj => h (Finset.mem_cons_self a s)
        (Finset.mem_cons_of_mem hj) (ne_of_mem_of_not_mem hj ha).symm
    rw [Finset.sum_cons, Finset.noncommProd_cons, exp_add_of_lie_eq_zero ha', ih hs]

end TauCeti.BCHGroup

namespace LieHom

open TauCeti.BCHGroup

variable {R L L' L'' : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra R L] [IsScalarTower ℚ R L]
  [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra ℚ L'] [LieAlgebra R L'] [IsScalarTower ℚ R L']
  [LieRing.IsNilpotent L']
  [LieRing L''] [LieAlgebra ℚ L''] [LieAlgebra R L''] [IsScalarTower ℚ R L'']
  [LieRing.IsNilpotent L'']

/-- A Lie homomorphism induces a homomorphism of algebraic BCH groups. -/
def bchGroupMap (f : L →ₗ⁅R⁆ L') : TauCeti.BCHGroup L →* TauCeti.BCHGroup L' :=
  map (f.restrictScalars ℚ)

/-- The induced group homomorphism agrees with the Lie homomorphism in exponential
coordinates. -/
@[simp]
theorem bchGroupMap_exp (f : L →ₗ⁅R⁆ L') (x : L) :
    f.bchGroupMap (exp x) = exp (f x) := by simp [bchGroupMap]

@[simp]
theorem log_bchGroupMap (f : L →ₗ⁅R⁆ L') (g : TauCeti.BCHGroup L) :
    log (f.bchGroupMap g) = f (log g) := by simp [bchGroupMap]

/-- An injective Lie homomorphism induces an injective homomorphism of BCH groups. -/
theorem bchGroupMap_injective {f : L →ₗ⁅R⁆ L'} (hf : Function.Injective f) :
    Function.Injective f.bchGroupMap := fun g g' hgg' =>
  log.injective (hf (by simpa only [log_bchGroupMap] using congrArg log hgg'))

/-- A surjective Lie homomorphism induces a surjective homomorphism of BCH groups. -/
theorem bchGroupMap_surjective {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) :
    Function.Surjective f.bchGroupMap := fun g => by
  obtain ⟨x, hx⟩ := hf (log g)
  exact ⟨exp x, by rw [bchGroupMap_exp, hx, exp_log]⟩

/-- The identity Lie homomorphism induces the identity group homomorphism. -/
@[simp]
theorem bchGroupMap_id :
    (LieHom.id : L →ₗ⁅R⁆ L).bchGroupMap = MonoidHom.id (TauCeti.BCHGroup L) := by
  ext g
  simp [bchGroupMap]

/-- Composition of Lie homomorphisms induces composition of group homomorphisms. -/
@[simp]
theorem bchGroupMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    (g.comp f).bchGroupMap = g.bchGroupMap.comp f.bchGroupMap := by
  rw [bchGroupMap, restrictScalars_comp, map_comp]
  rfl

end LieHom

namespace LieHom

variable {R S L L' : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  [SMul R S]
  [LieRing L] [LieAlgebra R L] [LieAlgebra S L] [LieAlgebra ℚ L]
  [IsScalarTower R S L] [IsScalarTower ℚ R L] [IsScalarTower ℚ S L]
  [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra S L'] [LieAlgebra ℚ L']
  [IsScalarTower R S L'] [IsScalarTower ℚ R L'] [IsScalarTower ℚ S L']
  [LieRing.IsNilpotent L']

/-- Restricting scalars leaves the induced BCH homomorphism unchanged. -/
@[simp]
theorem bchGroupMap_restrictScalars (f : L →ₗ⁅S⁆ L') :
    (f.restrictScalars R).bchGroupMap = f.bchGroupMap := by
  ext g
  apply TauCeti.BCHGroup.log.injective
  simp

end LieHom

namespace LieEquiv

open TauCeti.BCHGroup

variable {R L L' : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing.IsNilpotent L']

/-- A Lie equivalence induces an equivalence of BCH groups. -/
def bchGroupEquiv (e : L ≃ₗ⁅R⁆ L') : TauCeti.BCHGroup L ≃* TauCeti.BCHGroup L' :=
  mapEquiv { e.toLinearEquiv.restrictScalars ℚ with map_lie' := fun {x y} => e.map_lie x y }

/-- The induced equivalence has the group homomorphism induced by the Lie map. -/
@[simp]
theorem coe_bchGroupEquiv (e : L ≃ₗ⁅R⁆ L') :
    (e.bchGroupEquiv : TauCeti.BCHGroup L →* TauCeti.BCHGroup L') = e.toLieHom.bchGroupMap := by
  ext g
  -- Coercing the equivalence to a monoid hom preserves its function definitionally.
  change e.bchGroupEquiv g = e.toLieHom.bchGroupMap g
  rw [bchGroupEquiv, LieHom.bchGroupMap, mapEquiv_apply,
    ← log.injective.eq_iff, log_map, log_map, LieHom.restrictScalars_apply]
  -- Both restricted maps have the underlying linear equivalence of e.
  change e.toLinearEquiv.restrictScalars ℚ (log g) = e (log g)
  exact LinearEquiv.restrictScalars_apply _ _ _

/-- The induced equivalence acts by the Lie equivalence in exponential coordinates. -/
@[simp]
theorem bchGroupEquiv_exp (e : L ≃ₗ⁅R⁆ L') (x : L) :
    e.bchGroupEquiv (exp x) = exp (e x) := by
  rw [bchGroupEquiv, mapEquiv_apply, map_exp, LieEquiv.coe_toLieHom]
  congr 1

/-- Logarithm intertwines the induced equivalence with the original Lie equivalence. -/
@[simp]
theorem log_bchGroupEquiv (e : L ≃ₗ⁅R⁆ L') (g : TauCeti.BCHGroup L) :
    log (e.bchGroupEquiv g) = e (log g) := by
  rw [bchGroupEquiv, mapEquiv_apply, log_map, LieEquiv.coe_toLieHom]
  exact LinearEquiv.restrictScalars_apply _ _ _

/-- The inverse induced equivalence acts by the inverse Lie equivalence. -/
@[simp]
theorem bchGroupEquiv_symm_exp (e : L ≃ₗ⁅R⁆ L') (x : L') :
    e.bchGroupEquiv.symm (exp x) = exp (e.symm x) := by
  apply e.bchGroupEquiv.injective
  simp

end LieEquiv

end
