/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Free.Enveloping
public import Mei.Algebra.Lie.Free.LowerCentral
public import Mei.Algebra.Lie.UniversalEnveloping.Cofinality
public import Mei.Algebra.Lie.UniversalEnveloping.GradedEmbedding
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Augmentation powers and the lower central series of a free Lie algebra

The degree-one free generators identify enveloping degree ideals with augmentation
powers. When the canonical enveloping map is injective, their preimages are exactly
the lower central series. The PBW embedding theorem supplies injectivity whenever
the underlying Lie module is free, in particular over every field.
The canonical map from the Lie quotient to the corresponding associative quotient exists
without that hypothesis; the kernel computation proves that it is injective under PBW.
-/

public section

open TauCeti.FreeLieAlgebra

namespace Mei.FreeLieAlgebra

variable (R : Type*) [CommRing R] (S : Type*)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "F" => _root_.FreeLieAlgebra R S
local notation "U" => _root_.UniversalEnvelopingAlgebra R F
local notation "ℒ" => homogeneousSubmodule R S
local notation "δ" => Nat.castAddMonoidHom ℤ
local notation "J" => TauCeti.HopfIdeal.toIdeal (TauCeti.HopfIdeal.augmentation R U)
local notation "𝓕" => TauCeti.UniversalEnvelopingAlgebra.degreeFiltration ℒ δ
  (fun n hn => False.elim (not_lt_of_ge (Int.natCast_nonneg n) hn))

/-- The canonical map from a free nilpotent Lie quotient to the corresponding
augmentation quotient of its enveloping algebra. Its construction needs no PBW hypothesis. -/
noncomputable abbrev quotientEnvelopingMap (c : ℕ) :
    (F ⧸ LieModule.lowerCentralSeries R F F c) →ₗ⁅R⁆ U ⧸ J ^ (c + 1) :=
  TauCeti.UniversalEnvelopingAlgebra.lowerCentralQuotientι R F c

/-- The quotient map sends the class of `x` to the class of its canonical enveloping image. -/
@[simp]
theorem quotientEnvelopingMap_mk (c : ℕ) (x : F) :
    quotientEnvelopingMap R S c (LieSubmodule.Quotient.mk x) =
      Ideal.Quotient.mk (J ^ (c + 1)) (_root_.UniversalEnvelopingAlgebra.ι R x) :=
  TauCeti.UniversalEnvelopingAlgebra.lowerCentralQuotientι_mk R F c x

/-- Every element of the canonical Lie image in the finite augmentation quotient is nilpotent. -/
theorem isNilpotent_quotientEnvelopingMap (c : ℕ)
    (z : F ⧸ LieModule.lowerCentralSeries R F F c) :
    IsNilpotent (quotientEnvelopingMap R S c z) :=
  TauCeti.UniversalEnvelopingAlgebra.isNilpotent_lowerCentralQuotientι R F c z

/-- The canonical enveloping maps commute with transitions to smaller nilpotency bounds. -/
theorem quotientEnvelopingMap_factor {c d : ℕ} (h : c ≤ d)
    (z : F ⧸ LieModule.lowerCentralSeries R F F d) :
    quotientEnvelopingMap R S c
        (LieIdeal.factor (LieModule.antitone_lowerCentralSeries R F F h) z) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
        (quotientEnvelopingMap R S d z) :=
  TauCeti.UniversalEnvelopingAlgebra.lowerCentralQuotientι_factor R F h z

/-- The free nilpotent Lie quotient embeds in the augmentation quotient whenever the
underlying free Lie module is free. In particular this applies over every field. -/
theorem quotientEnvelopingMap_injective [Module.Free R F] (c : ℕ) :
    Function.Injective (quotientEnvelopingMap R S c) :=
  TauCeti.FreeLieAlgebra.lowerCentralQuotientι_injective R S
    (TauCeti.UniversalEnvelopingAlgebra.ι_injective R F) c

end Mei.FreeLieAlgebra
