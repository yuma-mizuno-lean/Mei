/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.Separation
public import Mei.Geometry.Convex.PolyhedralCochain.Separation

/-!
# Signed coefficients on a finite polyhedral complex

A finite presentation supported on cells of a fixed complex may use both
orientations of each cell. Choosing one orientation per cell combines these
contributions by subtracting the coefficient of the reversed orientation.
These signed coefficients determine the cochain, and vanish exactly when it
represents zero. Transverse affine tests detect zero for these arbitrary
presentations, without requiring their orientations to agree in advance.

This supplies the orientation grouping needed after geometric common refinement.
It uses `OrientedCell.eq_or_eq_reverse_of_carrier_eq`,
`PolyhedralCochain.sum_mk_eq_zero_iff` and
`OrientedCell.exists_isolating_transverse_test`. The normal-quotient orientation
dichotomy ultimately comes from Mathlib's `Orientation.eq_or_eq_neg`.
-/

public section

open TauCeti.FinitePolyhedralComplex (mem_cellsOfCodimension)

open TauCeti (FinitePolyhedralComplex)

open TauCeti (OrientedCell)

noncomputable section

open Set Module

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  (C : FinitePolyhedralComplex h) [Fintype (C.cellsOfCodimension k)]
  (σ : C.cellsOfCodimension k → OrientedCell h k)
  (hσ : ∀ Q, (σ Q).carrier = (Q : Set V))

section

variable {E : Type*} [AddCommMonoid E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

/-- A presentation on a complex splits into its two oriented coefficients on
each geometric cell. In particular no incidence multiplicity is discarded. -/
theorem eq_sum_single_add_single_reverse :
    f = ∑ Q, (Finsupp.single (σ Q) (f (σ Q)) +
      Finsupp.single (σ Q).reverse (f (σ Q).reverse)) := by
  classical
  ext τ
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply]
  by_cases hτ : τ.carrier ∈ C.cells
  · let Q : C.cellsOfCodimension k :=
      ⟨τ.carrier, mem_cellsOfCodimension.mpr ⟨hτ, τ.finrank_direction_add⟩⟩
    rw [Finset.sum_eq_single Q]
    · rcases τ.eq_or_eq_reverse_of_carrier_eq (σ Q) (hσ Q).symm with he | he
      · rw [he]
        simp [OrientedCell.reverse_ne_self]
      · rw [he]
        simp [OrientedCell.reverse_ne_self]
    · intro P _ hPQ
      have hne : τ ≠ σ P := by
        intro he
        apply hPQ
        apply Subtype.ext
        exact (hσ P).symm.trans (congrArg OrientedCell.carrier he).symm
      have hnerev : τ ≠ (σ P).reverse := by
        intro he
        apply hPQ
        apply Subtype.ext
        exact (hσ P).symm.trans
          ((congrArg OrientedCell.carrier he).trans (σ P).reverse_carrier).symm
      simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnerev]
    · simp
  · have hz : f τ = 0 := by
      by_contra hne
      exact hτ (hf τ (Finsupp.mem_support_iff.mpr hne))
    rw [hz, eq_comm]
    apply Finset.sum_eq_zero
    intro Q _
    have hne : τ ≠ σ Q := fun he => hτ (he ▸ hσ Q ▸
      (mem_cellsOfCodimension.mp Q.property).1)
    have hnerev : τ ≠ (σ Q).reverse := fun he => hτ (by
      rw [he, OrientedCell.reverse_carrier, hσ Q]
      exact (mem_cellsOfCodimension.mp Q.property).1)
    simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnerev]

end

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

omit [Fintype (C.cellsOfCodimension k)] in
/-- A presentation on a fixed complex represents zero exactly when its two
oriented coefficients agree on every cell. -/
theorem ofFinsupp_eq_zero_iff_eq_reverse :
    ofFinsupp (R := R) f = 0 ↔ ∀ Q, f (σ Q) = f (σ Q).reverse := by
  let := Fintype.ofFinite (C.cellsOfCodimension k)
  have he : (C.cellsOfCodimension k).attach = (Finset.univ : Finset (C.cellsOfCodimension k)) := by
    ext q
    simp
  rw [ofFinsupp_eq_sum_sub_reverse C σ hσ f hf, he]
  exact (sum_mk_eq_zero_iff (R := R) C σ hσ
    (fun Q => f (σ Q) - f (σ Q).reverse)).trans (forall_congr' fun _ => sub_eq_zero)


end TauCeti.PolyhedralCochain
