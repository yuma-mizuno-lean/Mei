/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.LinearAlgebra.GradedModule.Shifted.Map
public import Mei.Algebra.Lie.Graded.Shifted.Basic
public import Mei.Algebra.Lie.Filtered.Map

/-!
# Naturality of shifted coefficient actions

A homogeneous coefficient map equivariant along a graded Lie homomorphism
extends to shifted coefficient completions and remains equivariant for their
completed BCH actions. The coefficient shift follows the positive degree map,
and its cutoff modulus permits different truncation orders.

No injectivity or faithfulness of the maps or actions is assumed. This uses the
existing filtered-action naturality theorem on the restricted shifted modules,
in the coefficient setting of Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, §2.1 (arXiv:1503.06183).
-/

public section

open TauCeti (PositiveDegrees PositiveDegreeMap IsPositiveGrading GradedLieHom)

noncomputable section

namespace TauCeti.PositiveDegreeMap

open Mei

variable {Γ Γ' R M M' : Type*} {L L' : Type u}
  [AddCommGroup Γ] [AddCommGroup Γ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
  [DecidableEq Γ] [DecidableEq Γ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} (T : PositiveDegreeMap d e)
  {ℒ : Γ → Submodule R L} {ℒ' : Γ' → Submodule R L'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [GradedLieAlgebra ℒ'] [IsPositiveGrading e ℒ']
  (ℳ : Γ → Submodule R M) (𝓝 : Γ' → Submodule R M')
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
  [SetLike.GradedBracket ℒ ℳ] [SetLike.GradedBracket ℒ' 𝓝]
  (p : Γ) (φ : GradedLieHom T ℒ ℒ') (f : M →ₗ[R] M')
  (hf : ∀ q, ℳ q ≤ (𝓝 (T q)).comap f)
  (hequiv : ∀ (x : L) (a : M), f ⁅x, a⁆ = ⁅φ x, f a⁆)

include hequiv

/-- Homogeneous equivariant coefficient maps intertwine finite shifted BCH
actions at the source cutoff prescribed by the positive degree map. -/
theorem shiftedQuotientMap_truncatedBCHAction
    (k : ℕ) (g : d.truncatedGroup ℒ (T.modulus k))
    (a : (d.shiftedLieFiltrationM ℒ ℳ p).quotient (T.modulus k)) :
    T.shiftedQuotientMap ℳ 𝓝 p f hf k
        ((d.shiftedLieFiltrationM ℒ ℳ p).truncatedBCHAction d ℒ (T.modulus k) g a) =
      (e.shiftedLieFiltrationM ℒ' 𝓝 (T p)).truncatedBCHAction e ℒ' k
        ((φ.truncatedMap k le_rfl).bchGroupMap g)
        (T.shiftedQuotientMap ℳ 𝓝 p f hf k a) := by
  have hcoe (z : d.shiftedLieSubmodule ℒ ℳ p) :
      (T.shiftedMap ℳ 𝓝 p f hf z : M') = f z := T.coe_shiftedMap ℳ 𝓝 p f hf z
  rw [shiftedQuotientMap_def]
  apply (d.shiftedLieFiltrationM ℒ ℳ p).mapQ_truncatedBCHAction_of_gradedLieHom
    (e.shiftedLieFiltrationM ℒ' 𝓝 (T p)) φ
  intro x z
  apply Subtype.ext
  simp only [hcoe, LieSubmodule.coe_bracket, hequiv]

/-- Shifted coefficient maps intertwine completed BCH actions along the existing
completed map of the graded Lie homomorphism, on arbitrary completed inputs. -/
theorem shiftedCompletionMap_completedBCHAction
    (g : d.completedBCHGroup ℒ) (a : d.ShiftedCompletion ℳ p) :
    T.shiftedCompletionMap ℳ 𝓝 p f hf
        ((d.shiftedLieFiltrationM ℒ ℳ p).completedBCHAction d ℒ g a) =
      (e.shiftedLieFiltrationM ℒ' 𝓝 (T p)).completedBCHAction e ℒ' (φ.completedMap g)
        (T.shiftedCompletionMap ℳ 𝓝 p f hf a) := by
  let ψ : d.shiftedLieSubmodule ℒ ℳ p →ₗ[R] e.shiftedLieSubmodule ℒ' 𝓝 (T p) :=
    T.shiftedMap ℳ 𝓝 p f hf
  have hψ_coe (z : d.shiftedLieSubmodule ℒ ℳ p) : (ψ z : M') = f z :=
    T.coe_shiftedMap ℳ 𝓝 p f hf z
  have hrestricted (x : L) (z : d.shiftedLieSubmodule ℒ ℳ p) :
      ψ ⁅x, z⁆ = ⁅φ x, ψ z⁆ := by
    apply Subtype.ext
    simp only [hψ_coe, LieSubmodule.coe_bracket, hequiv]
  rw [shiftedCompletionMap_def]
  exact (d.shiftedLieFiltrationM ℒ ℳ p).completionMap_completedBCHAction_of_gradedLieHom
    (e.shiftedLieFiltrationM ℒ' 𝓝 (T p)) φ ψ
    T.modulus T.monotone_modulus
    (fun k _ hx => T.shiftedMap_mem_shiftedFiltration ℳ 𝓝 p f hf k hx) hrestricted g a

end TauCeti.PositiveDegreeMap

namespace TauCeti.PositiveDegrees

open Mei

variable {Γ R M N L : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRingModule L M] [LieModule R L M] [LieRingModule L N] [LieModule R L N]
  (d : PositiveDegrees Γ) (ℳ : Γ → Submodule R M) (𝓝 : Γ → Submodule R N) (p : Γ)
  (ℒ : Γ → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [SetLike.GradedBracket ℒ ℳ] [SetLike.GradedBracket ℒ 𝓝]
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
  (f : M →ₗ[R] N) (hf : ∀ q, ℳ q ≤ (𝓝 q).comap f)
  (hequiv : ∀ (x : L) (a : M), f ⁅x, a⁆ = ⁅x, f a⁆)

include hequiv in
/-- Finite fixed-degree coefficient maps intertwine the BCH action on the
existing shifted quotients. The coefficient map need not be injective. -/
theorem quotientCoefficientMap_truncatedBCHAction (k : ℕ) (g : d.truncatedGroup ℒ k)
    (a : (d.shiftedFiltrationM ℳ p).quotient k) :
    d.quotientCoefficientMap ℳ 𝓝 p f hf k
        ((d.shiftedLieFiltrationM ℒ ℳ p).truncatedBCHAction d ℒ k g a) =
      (d.shiftedLieFiltrationM ℒ 𝓝 p).truncatedBCHAction d ℒ k g
        (d.quotientCoefficientMap ℳ 𝓝 p f hf k a) := by
  let ψ : d.shiftedLieSubmodule ℒ ℳ p →ₗ[R] d.shiftedLieSubmodule ℒ 𝓝 p :=
    d.shiftedCoefficientMap ℳ 𝓝 p f hf
  have hcoe (z : d.shiftedLieSubmodule ℒ ℳ p) : (ψ z : N) = f z :=
    d.coe_shiftedCoefficientMap ℳ 𝓝 p f hf z
  have ht := (d.shiftedLieFiltrationM ℒ ℳ p).mapQ_truncatedBCHAction_of_gradedLieHom
    (d.shiftedLieFiltrationM ℒ 𝓝 p) (GradedLieHom.id ℒ) ψ
    (fun x a => by
      apply Subtype.ext
      simp only [hcoe, LieSubmodule.coe_bracket, GradedLieHom.id_apply, hequiv]) k (by simp)
    (fun _ ha => d.shiftedCoefficientMap_mem_filtration ℳ 𝓝 p f hf k ha) g a
  simpa only [quotientCoefficientMap_def, GradedLieHom.truncatedMap_id,
    LieHom.bchGroupMap_id, MonoidHom.id_apply] using ht


include hequiv in
/-- Fixed-degree completed coefficient maps intertwine BCH actions by specialization
of shifted naturality along the identity degree map. -/
@[simp]
theorem completionCoefficientMap_completedBCHAction (g : d.completedBCHGroup ℒ)
    (a : d.ShiftedCompletion ℳ p) :
    d.completionCoefficientMap ℳ 𝓝 p f hf
        ((d.shiftedLieFiltrationM ℒ ℳ p).completedBCHAction d ℒ g a) =
      (d.shiftedLieFiltrationM ℒ 𝓝 p).completedBCHAction d ℒ g
        (d.completionCoefficientMap ℳ 𝓝 p f hf a) := by
  have hf' : ∀ q, ℳ q ≤ (𝓝 (PositiveDegreeMap.id d q)).comap f :=
    fun q => by simpa only [PositiveDegreeMap.id_apply] using hf q
  have h := (PositiveDegreeMap.id d).shiftedCompletionMap_completedBCHAction ℳ 𝓝 p
    (GradedLieHom.id ℒ) f hf'
    (fun x z => by simpa only [GradedLieHom.id_apply] using hequiv x z) g a
  simp only [GradedLieHom.completedMap_id, MonoidHom.id_apply] at h
  -- Transport the action across the opaque identity target origin; coefficient-map
  -- coherence and equivariance are already supplied by the two general theorems.
  have haction {q : Γ} (hq : q = p) {u : d.ShiftedCompletion 𝓝 q}
      {v : d.ShiftedCompletion 𝓝 p} (huv : HEq u v) :
      HEq ((d.shiftedLieFiltrationM ℒ 𝓝 q).completedBCHAction d ℒ g u)
        ((d.shiftedLieFiltrationM ℒ 𝓝 p).completedBCHAction d ℒ g v) := by
    subst q
    cases huv
    rfl
  exact eq_of_heq
    ((d.completionCoefficientMap_heq_shiftedCompletionMap_id ℳ 𝓝 f hf p hf' _).trans
      ((heq_of_eq h).trans (haction (PositiveDegreeMap.id_apply p)
        (d.completionCoefficientMap_heq_shiftedCompletionMap_id ℳ 𝓝 f hf p hf' a).symm)))

end TauCeti.PositiveDegrees
