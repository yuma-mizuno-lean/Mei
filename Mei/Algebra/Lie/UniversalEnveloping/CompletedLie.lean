/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.Graded.Completion
public import Mei.Algebra.Lie.Filtered.Inner.Map
public import Mei.Algebra.Lie.UniversalEnveloping.GradedEmbedding
public import Mei.Algebra.Lie.UniversalEnveloping.Coproduct
public import TauCeti.Algebra.Lie.UniversalEnveloping.Completed.Lie

/-!
# The canonical map into a completed enveloping algebra

For a positively graded Lie algebra, the canonical enveloping map descends at
every degree cutoff and extends to a Lie homomorphism from the compatible-family
Lie completion into the degree completion of its enveloping algebra. The finite
maps commute with transitions, and projections characterize the completed map.
This construction works over an arbitrary commutative ring, without a PBW or
freeness hypothesis. Over a commutative rational algebra, it is injective: the
Euler derivation supplies an enveloping embedding that reflects the degree tails.
Its image consists of primitive elements in the first completed filtration ideal.
A compatible enveloping family lies in this image exactly when all its finite
projections have Lie representatives. The quotient-tower comparison transports
Tau Ceti's construction to the module filtration used by the inner action.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (degreeFiltration degreeFiltration_ideal
  homogeneousSubmodule ι_mem_degreeFiltration)

open TauCeti (PositiveDegrees IsPositiveGrading)

namespace Mei.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N R L : Type*} [AddCommMonoid N] [CommRing R]
  [LieRing L] [LieAlgebra R L] [DecidableEq N]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

local notation "F" => degreeFiltration ℒ d.degree
  (fun n hn => d.eq_bot_of_degree_nonpos ℒ n (le_of_lt hn))
local notation "π" =>
  Mei.LieIdeal.completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

/-- The canonical enveloping map sends Lie degree tails into the corresponding ideal. -/
theorem degreeSubmodule_le_comap_ι (k : ℕ) :
    d.degreeSubmodule ℒ k ≤
      (((F).ideal (k + 1)).restrictScalars R).comap (ι R).toLinearMap := by
  rw [d.degreeSubmodule_def ℒ]
  refine iSup_le fun n x hx => ?_
  exact ι_mem_degreeFiltration ℒ d.degree
    (fun n hn => d.eq_bot_of_degree_nonpos ℒ n (le_of_lt hn)) hx
    (by have := n.property; omega)

export TauCeti.UniversalEnvelopingAlgebra
  (ι_mem_degreeFiltration_of_mem_degreeIdeal truncatedLieToU truncatedLieToU_mk
   truncatedLieToU_pow_eq_zero factor_truncatedLieToU)

local notation "E" =>
  Mei.LieIdeal.completionLieEquivLimit (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

/-- The canonical enveloping map in module filtration coordinates. -/
noncomputable def completedLieToU : d.filtrationCompletedLie ℒ →ₗ⁅R⁆ (F).completion :=
  (TauCeti.UniversalEnvelopingAlgebra.completedLieToU d ℒ).comp (E).toLieHom

/-- Projection of the completed Lie map is the canonical map of finite quotients. -/
@[simp]
theorem projection_completedLieToU (k : ℕ) (x : d.filtrationCompletedLie ℒ) :
    (F).projection k (completedLieToU d ℒ x) = truncatedLieToU d ℒ k (π k x) := by
  change (F).projection k (TauCeti.UniversalEnvelopingAlgebra.completedLieToU d ℒ ((E) x)) = _
  rw [TauCeti.UniversalEnvelopingAlgebra.projection_completedLieToU,
    Mei.LieIdeal.projection_limit, Mei.LieIdeal.completionProjection_apply]

/-- The completed canonical Lie map is injective over a commutative rational algebra,
with arbitrary homogeneous modules. -/
theorem completedLieToU_injective [Algebra ℚ R] :
    Function.Injective (completedLieToU d ℒ) := by
  exact (TauCeti.UniversalEnvelopingAlgebra.completedLieToU_injective d ℒ
    (ι_injective_of_nonzero_grading ℒ d.degree
      (fun n hn => d.eq_bot_of_degree_nonpos ℒ n hn.le))).comp (E).injective

/-- The completed map extends the original canonical enveloping map. -/
@[simp]
theorem completedLieToU_toCompletion (x : L) :
    completedLieToU d ℒ
        (Mei.LieIdeal.toCompletion (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) x) =
      (F).toCompletion (ι R x) := by
  apply (F).completion_ext
  intro k
  rw [projection_completedLieToU, Mei.LieIdeal.completionProjection_toCompletion,
    LieIdeal.mkQ_apply, truncatedLieToU_mk, TauCeti.AlgFiltration.projection_toCompletion]

/-- Finite-order compatibility uniquely characterizes the completed canonical map. -/
theorem completedLieToU_unique (f : d.filtrationCompletedLie ℒ →ₗ⁅R⁆ (F).completion)
    (hf : ∀ k x, (F).projection k (f x) = truncatedLieToU d ℒ k (π k x)) :
    f = completedLieToU d ℒ := by
  apply LieHom.ext
  intro x
  exact (F).completion_ext fun k => (hf k x).trans (projection_completedLieToU d ℒ k x).symm

/-- The general truncated inner coefficient map at the canonical Lie map is the
existing finite enveloping Lie map, independently of its filtration witness. -/
@[simp]
theorem truncatedInnerMap_eq_truncatedLieToU
    (hj : ∀ k, d.degreeSubmodule ℒ k ≤
      (((F).ideal (k + 1)).restrictScalars R).comap (ι R).toLinearMap) (k : ℕ) :
    (F).truncatedInnerMap d ℒ (ι R).toLinearMap hj k = (truncatedLieToU d ℒ k).toLinearMap := by
  ext x
  obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
  simp only [LieIdeal.mkQ_apply, TauCeti.AlgFiltration.truncatedInnerMap_mk,
    LieHom.coe_toLinearMap, truncatedLieToU_mk]

/-- The general completed inner coefficient map at the canonical Lie map is the
existing completed enveloping Lie map, as a linear map. -/
@[simp]
theorem completedInnerMap_eq_completedLieToU
    (hj : ∀ k, d.degreeSubmodule ℒ k ≤
      (((F).ideal (k + 1)).restrictScalars R).comap (ι R).toLinearMap) :
    (F).completedInnerMap d ℒ (ι R).toLinearMap hj = (completedLieToU d ℒ).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (F).completion_ext
  intro k
  simp only [TauCeti.AlgFiltration.projection_completedInnerMap,
    truncatedInnerMap_eq_truncatedLieToU, LieHom.coe_toLinearMap,
    projection_completedLieToU]

/-- Every completed Lie coordinate maps into the first enveloping filtration ideal. -/
theorem completedLieToU_mem_completionIdeal_one (x : d.filtrationCompletedLie ℒ) :
    completedLieToU d ℒ x ∈ (F).completionIdeal 1 := by
  simpa only [completedInnerMap_eq_completedLieToU, LieHom.coe_toLinearMap] using
    (F).completedInnerMap_mem_one d ℒ (ι R).toLinearMap (degreeSubmodule_le_comap_ι d ℒ) x

/-- Finite Lie representatives characterize the image in either completion model. -/
theorem mem_range_completedLieToU_iff (u : (F).completion) :
    u ∈ Set.range (completedLieToU d ℒ) ↔
      ∀ k, (F).projection k u ∈ Set.range (truncatedLieToU d ℒ k) := by
  rw [← TauCeti.UniversalEnvelopingAlgebra.mem_range_completedLieToU_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(E) x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (E).surjective x
    exact ⟨y, rfl⟩

end Mei.UniversalEnvelopingAlgebra
