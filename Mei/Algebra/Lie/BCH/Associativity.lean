/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Basic
public import Mei.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import Mei.RingTheory.Ideal.Operations

/-!
# The BCH exponential in a Lie representation

A Lie representation with image in a nilpotent associative ideal sends finite BCH
evaluation to multiplication of exponentials. The augmentation quotient of the free
enveloping algebra allows the universal exponential identity to be transported along
the representation.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

namespace Mei

open LieModule
open Mei.FreeLieAlgebra
open TauCeti.FreeLieAlgebra (bchElement exp_lowerCentralQuotientι_bchElement)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L A : Type*} [LieRing L] [LieAlgebra ℚ L] [Ring A] [Algebra ℚ A]

/-- A representation into an associative ideal of nilpotency bound `c + 1` sends
the class-`c` BCH operation to the product of finite exponentials. -/
theorem exp_map_bchOfClass (c : ℕ) (hc : lowerCentralSeries ℚ L L c = ⊥)
    (f : L →ₗ⁅ℚ⁆ A) (I : Ideal A) (hI : I ^ (c + 1) = ⊥)
    (hf : ∀ x, f x ∈ I) (x y : L) :
    IsNilpotent.exp (f (bchOfClass c hc x y)) =
      IsNilpotent.exp (f x) * IsNilpotent.exp (f y) := by
  let F := _root_.FreeLieAlgebra ℚ (Fin 2)
  let J := (TauCeti.HopfIdeal.augmentation ℚ (UniversalEnvelopingAlgebra ℚ F)).toIdeal
  let l := liftLowerCentralQuotient ℚ c hc ![x, y]
  let u := UniversalEnvelopingAlgebra.lift ℚ
    (f.comp (_root_.FreeLieAlgebra.lift ℚ ![x, y]))
  have hu (a) (ha : a ∈ J ^ (c + 1)) : u a = 0 := by
    have h := u.map_mem_augmentation_pow I (by
      intro z
      simpa only [u, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply] using
        hf (_root_.FreeLieAlgebra.lift ℚ ![x, y] z)) (c + 1) ha
    simpa only [hI, Ideal.mem_bot] using h
  let q := Ideal.Quotient.liftₐ (J ^ (c + 1)) u hu
  have hq (a : UniversalEnvelopingAlgebra ℚ F) :
      q (Ideal.Quotient.mk (J ^ (c + 1)) a) = u a := by
    exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (J ^ (c + 1)) u hu) a
  have he : q.toLieHom.comp (lowerCentralQuotientι ℚ F c) = f.comp l := by
    apply LieIdeal.lieHom_qext (lowerCentralSeries ℚ F F c)
    intro z
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, LieIdeal.mkQ_apply]
    rw [lowerCentralQuotientι_mk ℚ F c z, hq]
    simp only [l, u, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
    rw [liftLowerCentralQuotient_mk]
  have h := congrArg q (exp_lowerCentralQuotientι_bchElement c)
  have hnil (z : F) : IsNilpotent (Ideal.Quotient.mk (J ^ (c + 1))
      (UniversalEnvelopingAlgebra.ι ℚ z)) := by
    simpa only [lowerCentralQuotientι_mk] using
      isNilpotent_lowerCentralQuotientι ℚ F c (LieSubmodule.Quotient.mk z)
  rw [IsNilpotent.map_exp (isNilpotent_lowerCentralQuotientι ℚ F c _),
    map_mul, IsNilpotent.map_exp (hnil _), IsNilpotent.map_exp (hnil _)] at h
  have he' := LieHom.congr_fun he (bchElement c)
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply] at he'
  rw [he'] at h
  have hl : bchOfClass c hc x y = l (bchElement c) := by
    simpa only [l, liftLowerCentralQuotient_mk, _root_.FreeLieAlgebra.lift_of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using bchOfClass_eq_of_hom c hc l
  rw [hl]
  simpa only [hq, u,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
    _root_.FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end Mei
