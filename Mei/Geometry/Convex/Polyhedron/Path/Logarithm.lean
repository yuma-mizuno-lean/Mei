/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath
public import Mei.Geometry.Convex.Polyhedron.Path.Sum
public import Mei.Algebra.Lie.BCH.Subgroup

/-!
# Logarithms of wall path products

If the crossed labels lie in the BCH subgroup of a Lie subalgebra, the logarithm
of transport differs from the signed sum of wall logarithms by a submodule
containing all brackets of that subalgebra. Only labels actually crossed by the
path need lie in the subgroup. Simultaneous walls retain their separate factors,
and repeated visits retain their separate contributions.

The result applies `LieSubalgebra.log_list_prod_sub_sum_mem` to the existing
signed-event expansion of transport. This allows the nonlinear part of joint
transport to be studied separately from geometric cancellation of its linear part.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath)

noncomputable section

open Mei TauCeti.WallComplement TauCeti.BCHGroup

namespace Quiver.Path

variable {V ι R L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [LieRing.IsNilpotent L]
  {W : ι → Set V} {x y : WallComplement W}

/-- Modulo a submodule containing the brackets of a Lie subalgebra, the logarithm
of wall transport is its signed linear crossing sum. Subgroup membership is
required only for wall indices appearing in the path's actual crossing events. -/
theorem log_wallPathProduct_sub_wallCrossingSum_mem (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → TauCeti.BCHGroup L)
    (hcomm : ∀ a b, affineSpan ℝ (W a) = affineSpan ℝ (W b) →
      Commute (label a) (label b))
    (K : LieSubalgebra R L) (J : Submodule R L)
    (hJ : ∀ u ∈ K, ∀ v ∈ K, ⁅u, v⁆ ∈ J)
    (hlabel : ∀ S ∈ p.signedCrossingEvents ν, ∀ a ∈ S, label a.1 ∈ K.bchSubgroupOver) :
    log (p.wallPathProduct ν label hcomm) -
      p.wallCrossingSum ν (fun j => log (label j)) ∈ J := by
  let l := ((p.signedCrossingEvents ν).reverse.flatMap Finset.toList).map
    (fun a => label a.1 ^ a.2)
  have hl : ∀ g ∈ l, g ∈ K.bchSubgroupOver := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨S, hS, ha⟩ := List.mem_flatMap.mp ha
    exact K.bchSubgroupOver.zpow_mem
      (hlabel S (List.mem_reverse.mp hS) a (Finset.mem_toList.mp ha)) _
  rw [wallPathProduct_eq_prod_flatMap, wallCrossingSum_eq_sum_flatMap]
  simpa only [l, List.map_map, Function.comp_def, log_zpow] using
    K.log_list_prod_sub_sum_mem J hJ hl

end Quiver.Path
