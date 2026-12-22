/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.WallSpace.Hom
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.CoordinateChange

/-!
# Coordinate changes of directed wall spaces

An algebraic coordinate change identifies the degree groups and tangent monoids, the
positive monoids, the homogeneous Lie pieces and the wall submodules. Normals
transform by the inverse tangent map. The positive degree functions need not
agree: the finite-maximum cutoff modulus gives the maps at finite order.

Coordinate changes induce isomorphisms of completed wall groups, with identity
and composition laws. Supported primitive generators are transported in the
ambient degree group, including generators outside the positive monoid.

The construction uses `TauCeti.PositiveDegreeMap.ofInjectiveOn`,
`SupportedRay.congr` and the wall-preservation API of `TauCeti.GradedLieHom`.
The completed inverse laws use independence of the cutoff modulus for
`TauCeti.GradedLieHom.completedMap`; restriction uses Mathlib's `MulEquiv.subgroupMap`.
-/

public section

open TauCeti (SupportedRay)

open TauCeti (DirectedWallSpaces)

namespace TauCeti.DirectedWallSpaces

open Mei

universe u

variable {Γ Γ' Γ'' Λ Λ' Λ'' R : Type*} {L L' L'' : Type u}
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Γ'']
  [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid Λ'']
  [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'} {ℋ : Γ'' → Submodule R L''}
  {d : TauCeti.PositiveDegrees Γ} {e : TauCeti.PositiveDegrees Γ'} {p : TauCeti.PositiveDegrees Γ''}
  (H : DirectedWallSpaces ρ ℒ) (H' : DirectedWallSpaces ρ' ℳ)

namespace CoordinateChange

variable {H H'} {H'' : DirectedWallSpaces ρ'' ℋ}

variable [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Γ'']
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [TauCeti.IsPositiveGrading d ℒ] [TauCeti.IsPositiveGrading e ℳ] [TauCeti.IsPositiveGrading p ℋ]

/-- At finite order a coordinate change preserves the supported-ray Lie images,
using any source cutoff at least as large as its canonical modulus. -/
theorem truncatedMap_mem (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ) {a k : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ H.truncatedRayLieSubalgebra w m a) :
    E.gradedLieHom.truncatedMap k ha x ∈ H'.truncatedRayLieSubalgebra
      (E.rayEquiv w) (m.comp E.tangentEquiv.symm) k :=
  E.gradedLieHom.truncatedMap_mem_truncatedRayLieSubalgebra
    (fun n hn => by simpa using (E.mem_rayDegrees_rayEquiv w n).mpr hn)
    (fun n _ x hx => by simpa using (E.wall_mem_iff n m x).mpr hx) ha hx

variable [Algebra ℚ R]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']

/-- Coordinate changes preserve and reflect completed wall-group membership. -/
theorem completedMap_mem_wallGroupOver_iff (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ) (g : d.completedBCHGroup ℒ) :
    E.gradedLieHom.completedMap g ∈ H'.wallGroupOver (E.rayEquiv w)
      (m.comp E.tangentEquiv.symm) ↔ g ∈ H.wallGroupOver w m := by
  constructor
  · intro hg
    have h := E.symm.gradedLieHom.completedMap_mem_wallGroup
      (w := E.rayEquiv w) (v := w)
      (fun n hn => by
        simpa using (E.mem_rayDegrees_rayEquiv w (E.degreeEquiv.symm n)).mp
          (by simpa using hn))
      (fun n _ x hx => by
        simp only [gradedLieHom_apply, degreeMap_apply]
        simpa [AddMonoidHom.comp_assoc] using (E.symm.wall_mem_iff n _ x).mpr hx) hg
    have hinv : E.symm.gradedLieHom.completedMap (E.gradedLieHom.completedMap g) = g :=
      by simpa only [completedEquiv_apply, completedEquiv_symm_apply] using
        E.completedEquiv.symm_apply_apply g
    rw [hinv] at h
    simpa [AddMonoidHom.comp_assoc] using h
  · exact E.gradedLieHom.completedMap_mem_wallGroup
      (fun n hn => by simpa using (E.mem_rayDegrees_rayEquiv w n).mpr hn)
      (fun n _ x hx => by simpa using (E.wall_mem_iff n m x).mpr hx)

/-- A coordinate change carries a wall group onto the group of the transported
primitive ray and inverse-dual normal. -/
@[simp]
theorem map_wallGroupOver (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.wallGroupOver w m).map E.completedEquiv =
      H'.wallGroupOver (E.rayEquiv w) (m.comp E.tangentEquiv.symm) := by
  ext g
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv]
  simpa only [← completedEquiv_apply, MulEquiv.apply_symm_apply] using
    (E.completedMap_mem_wallGroupOver_iff w m (E.completedEquiv.symm g)).symm

/-- The induced isomorphism of completed wall groups, on their existing carriers. -/
noncomputable def wallGroupOverEquiv (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    H.wallGroupOver w m ≃*
      H'.wallGroupOver (E.rayEquiv w) (m.comp E.tangentEquiv.symm) :=
  (E.completedEquiv.subgroupMap (H.wallGroupOver w m)).trans
    (MulEquiv.subgroupCongr (E.map_wallGroupOver w m))

/-- The wall-group comparison is the restriction of the ambient completed map. -/
@[simp]
theorem coe_wallGroupOverEquiv_apply (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ) (g : H.wallGroupOver w m) :
    (E.wallGroupOverEquiv w m g : e.completedBCHGroup ℳ) = E.completedEquiv g := (rfl)

/-- The inverse wall-group comparison is the inverse ambient completed map. -/
@[simp]
theorem coe_wallGroupOverEquiv_symm_apply (E : CoordinateChange (d := d) (e := e) H H')
    (w : SupportedRay d) (m : Λ →+ ℤ)
    (g : H'.wallGroupOver (E.rayEquiv w) (m.comp E.tangentEquiv.symm)) :
    ((E.wallGroupOverEquiv w m).symm g : d.completedBCHGroup ℒ) = E.completedEquiv.symm g := by
  apply E.completedEquiv.injective
  rw [← coe_wallGroupOverEquiv_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Transporting a wall label successively agrees with the composite coordinate
change, in the ambient completed group. -/
theorem coe_wallGroupOverEquiv_trans (E : CoordinateChange (d := d) (e := e) H H')
    (F : CoordinateChange (d := e) (e := p) H' H'')
    (w : SupportedRay d) (m : Λ →+ ℤ) (g : H.wallGroupOver w m) :
    ((E.trans F).wallGroupOverEquiv w m g : p.completedBCHGroup ℋ) =
      (F.wallGroupOverEquiv (E.rayEquiv w) (m.comp E.tangentEquiv.symm)
        (E.wallGroupOverEquiv w m g) : p.completedBCHGroup ℋ) := by
  simp only [coe_wallGroupOverEquiv_apply, completedEquiv_trans, MulEquiv.trans_apply]

end CoordinateChange
end TauCeti.DirectedWallSpaces
