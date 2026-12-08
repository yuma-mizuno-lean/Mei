/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.RestrictScalars

/-! # Restriction of scalars for Lie subalgebras -/

public section

namespace LieSubalgebra

variable {S L : Type*} [CommRing S] [LieRing L] [LieAlgebra S L]
  (K : LieSubalgebra S L)

variable (R : Type*) [CommRing R] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]

/-- View the same Lie subalgebra over the smaller scalar ring. -/
def restrictScalars : LieSubalgebra R L :=
  ⟨K.toSubmodule.restrictScalars R, K.lie_mem⟩

@[simp]
theorem restrictScalars_toSubmodule :
    (K.restrictScalars R).toSubmodule = K.toSubmodule.restrictScalars R :=
  (rfl)

@[simp]
theorem mem_restrictScalars {x : L} : x ∈ K.restrictScalars R ↔ x ∈ K :=
  Iff.rfl

end LieSubalgebra
