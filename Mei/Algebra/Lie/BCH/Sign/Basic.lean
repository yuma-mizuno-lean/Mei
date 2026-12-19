/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.Graded.Sign.Basic
public import Mei.Algebra.Lie.BCH.Completion
public import Mei.Algebra.Lie.Graded.Truncation.Transition
public import Mei.Algebra.Lie.BCH.Subgroup
public import TauCeti.Algebra.Lie.Graded.Sign.Factorization

/-!
# Sign factors for equal sign subalgebras

Tau Ceti constructs the finite sign factorization. We relate its subgroups to
scalar restriction and show that the factors depend only on the sign subalgebras.
-/

public section

namespace TauCeti.PositiveDegrees

variable {N R L A : Type*} [AddCommMonoid N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [DecidableEq N] [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
  (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] (θ : N →+ A)
  (d : PositiveDegrees N) [IsPositiveGrading d ℒ]

/-- The order-k sign subgroup is the exponential of the corresponding sign algebra. -/
theorem truncatedSignSubgroup_eq_bchSubgroupOver (k : ℕ) (s : SignType) :
    d.truncatedSignSubgroup ℒ θ k s =
      (signSubalgebra (d.truncatedGrading ℒ k) θ s).bchSubgroupOver := by
  ext g
  rw [mem_truncatedSignSubgroup, LieSubalgebra.mem_bchSubgroupOver]

/-- Sign factors depend only on the three sign subalgebras, rather than on
which character presents them. -/
theorem signFactorizationEquiv_symm_eq_of_signSubalgebra_eq
    (φ : N →+ A) (k : ℕ)
    (h : ∀ s, signSubalgebra (d.truncatedGrading ℒ k) θ s =
      signSubalgebra (d.truncatedGrading ℒ k) φ s)
    (g : d.truncatedGroup ℒ k) (s : SignType) :
    ((signFactorizationEquiv d ℒ θ k).symm g s : d.truncatedGroup ℒ k) =
      ((signFactorizationEquiv d ℒ φ k).symm g s : d.truncatedGroup ℒ k) := by
  let a := (signFactorizationEquiv d ℒ θ k).symm g
  let b : ∀ t, d.truncatedSignSubgroup ℒ φ k t :=
    fun t => ⟨a t, by
      rw [mem_truncatedSignSubgroup, ← h t]
      exact (d.mem_truncatedSignSubgroup ℒ θ).mp (a t).property⟩
  have hb : signFactorizationEquiv d ℒ φ k b = g := by
    simpa only [signFactorizationEquiv_apply, b] using
      (signFactorizationEquiv d ℒ θ k).apply_symm_apply g
  exact congrArg (fun c => (c s : d.truncatedGroup ℒ k))
    ((signFactorizationEquiv d ℒ φ k).eq_symm_apply.mpr hb)

end TauCeti.PositiveDegrees
