/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.GradedComul
public import Mei.Algebra.Lie.UniversalEnveloping.DegreeFiltration
public import Mei.RingTheory.FilteredAlgebra.TensorProduct.Basic

/-!
# The coproduct preserves total degree

For a graded Lie algebra with nonnegative support relative to an integer-valued
degree map, the enveloping coproduct preserves the decreasing degree filtration
when the target carries the total-degree filtration `Ideal.tensorFiltration`.
On Lie generators, the coproduct is given by the primitive-generator formula
`TauCeti.UniversalEnvelopingAlgebra.comul_ι`.

Preservation induces algebra maps from finite-degree enveloping quotients to
tensor-product quotients by total degree, compatible with lowering the cutoff.
These maps supply the finite-order coproducts for passage to degree completions.
The results hold over every commutative ring without a basis or
bounded-generation assumption.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (degreeFiltration homogeneousSubmodule_le_iff
  ι_mem_degreeFiltration)

open scoped TensorProduct

namespace Mei.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ)
  [DecidableEq Γ] [GradedLieAlgebra ℒ]
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "F" => degreeFiltration ℒ d hneg
local notation "T" => Ideal.tensorFiltration R
  (TauCeti.AlgFiltration.ideal (degreeFiltration ℒ d hneg))
  (TauCeti.AlgFiltration.ideal (degreeFiltration ℒ d hneg))
local notation "Δ" => Bialgebra.comulAlgHom R U

/-- Express filteredness of comultiplication using the tensor ideal family. -/
theorem degreeFiltration_le_comap_comul (k : ℕ) :
    (F).ideal k ≤ (T k).comap (Δ).toRingHom := by
  have h := TauCeti.UniversalEnvelopingAlgebra.degreeFiltration_ideal_le_comap_comul_of_nonneg
    ℒ d hneg k
  rw [TauCeti.AlgFiltration.tensorProduct_ideal] at h
  exact h

/-- The coproduct induced on a finite degree quotient, with its tensor target
quotiented by total degree. -/
noncomputable def quotientCoproduct (k : ℕ) :
    U ⧸ (F).ideal k →ₐ[R] (U ⊗[R] U) ⧸ T k :=
  Ideal.quotientMapₐ (T k) Δ (degreeFiltration_le_comap_comul ℒ d hneg k)

/-- The quotient coproduct applies the ordinary coproduct to representatives. -/
@[simp]
theorem quotientCoproduct_mk (k : ℕ) (x : U) :
    quotientCoproduct ℒ d hneg k (Ideal.Quotient.mk ((F).ideal k) x) =
      Ideal.Quotient.mk (T k) (Coalgebra.comul (R := R) x) := by
  rw [quotientCoproduct]
  simpa only [Ideal.Quotient.mkₐ_eq_mk, Bialgebra.comulAlgHom_apply] using
    (Ideal.quotient_map_mkₐ (T k) Δ (degreeFiltration_le_comap_comul ℒ d hneg k) (x := x))

/-- Quotient coproducts commute with lowering the degree cutoff. -/
theorem factor_quotientCoproduct {k l : ℕ} (h : k ≤ l) (x : U ⧸ (F).ideal l) :
    Ideal.Quotient.factor (Ideal.tensorFiltration_antitone R (F).ideal (F).ideal h)
        (quotientCoproduct ℒ d hneg l x) =
      quotientCoproduct ℒ d hneg k (Ideal.Quotient.factor ((F).antitone h) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientCoproduct_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, quotientCoproduct_mk]

end Mei.UniversalEnvelopingAlgebra
