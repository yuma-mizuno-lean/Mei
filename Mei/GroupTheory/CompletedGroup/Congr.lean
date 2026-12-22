/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.CompletedGroup.OrderedProduct

/-!
# Ordered products under compatible equivalences of group towers
-/

public section

open CategoryTheory Opposite

namespace TauCeti.CompletedGroup

universe u v

variable {F : ℕᵒᵖ ⥤ GrpCat.{u}} {G : ℕᵒᵖ ⥤ GrpCat.{v}} {ι : Type*}
  (e : ∀ k, F.obj (op k) ≃* G.obj (op k))
  (he : IsCompatible F G OrderHom.id fun k => (e k).toMonoidHom)

/-- A compatible equivalence preserves and reflects finite support at each order. -/
theorem hasFiniteSupport_congr_iff (x : ι → completedGroup F) :
    HasFiniteSupport (fun i => congr e he (x i)) ↔ HasFiniteSupport x := by
  constructor
  · intro hx
    have h : HasFiniteSupport (fun i => (congr e he).symm (congr e he (x i))) := by
      simpa only [congr_symm_apply] using hx.map OrderHom.id _ he.symm
    simpa only [MulEquiv.symm_apply_apply] using h
  · intro hx
    simpa only [congr_apply] using hx.map OrderHom.id _ he

end TauCeti.CompletedGroup
