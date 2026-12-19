/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mei.Geometry.ScatteringDiagram.WallSpace.Group
public import Mei.Geometry.ScatteringDiagram.WallSpace.Truncation
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Joint

/-!
# Wall spaces at a joint

Fix a submonoid `W` of tangent vectors; at a joint of a scattering diagram it is the lattice
of tangent vectors along the joint. The walls through the joint have normals annihilating `W`,
so their labels lie in the exponential subgroup of the *joint subalgebra*: the sum of all wall
spaces whose normal annihilates `W`. By the contracted-bracket law this sum is a Lie
subalgebra, and every bracket of two of its elements lies in the *transverse* part, spanned
by the wall spaces of degrees `n` with `ρ n ∉ W`. Brackets landing in degrees with `ρ n ∈ W`
vanish.

Consequently, for a product of labels at a joint, the logarithm differs from the sum of the
logarithms of its factors only by transverse terms. In a degree `n` with `ρ n ∈ W` the two
components agree, and in particular they agree whenever `ρ n = 0`. In any other degree the
difference lies in the wall spaces whose normal annihilates both `W` and `ρ n`, and hence in a
single wall space if those normals are the integer multiples of one normal. For a rational
joint of codimension two and a degree whose geometric direction is transverse to it, these
normals form the integral points of a line.

Completed wall labels with normals annihilating `W` project at each finite order into the
exponential subgroup of the joint subalgebra of the truncated wall spaces.

The comparison with the sum of logarithms uses `LieSubalgebra.log_list_prod_sub_sum_mem`. The
vanishing in degrees along `W` is `TauCeti.DirectedWallSpaces.lie_eq_zero_of_normal_total_eq_zero`;
the corresponding statement for iterated brackets is
`TauCeti.DirectedWallSpaces.word_eq_zero_of_direction_mem`. The local analysis of joints follows
Gross, Hacking, Keel and Kontsevich, *Canonical bases for cluster algebras*, Appendix C.3,
in the directed setting of Mandel, *Scattering diagrams, theta functions, and refined tropical
curve counts*, Theorem 2.6.
-/

public section

open TauCeti (DirectedWallSpaces SupportedRay)

namespace TauCeti.DirectedWallSpaces

open Mei

open Mei TauCeti.BCHGroup

variable {Γ Λ R L : Type*} [AddCommMonoid Λ] [CommRing R] [LieRing L] [LieAlgebra R L]

section Joint

variable [AddCommMonoid Γ] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)
  (W : AddSubmonoid Λ)

variable {W} in
/-- If the normals annihilating `W` and the geometric direction of `n` are the integer
multiples of `μ`, then all wall spaces of degree `n` with normals annihilating `W` lie in the
wall space with normal `μ`. -/
theorem iSup_wall_le_wall_of_forall_mem_zmultiples {n : Γ} {μ : Λ →+ ℤ}
    (hμ : ∀ m : Λ →+ ℤ, (∀ v ∈ W, m v = 0) → m (ρ n) = 0 → m ∈ AddSubgroup.zmultiples μ) :
    ⨆ (m : Λ →+ ℤ) (_ : ∀ v ∈ W, m v = 0), H.wall n m ≤ H.wall n μ := by
  refine iSup_le fun m => iSup_le fun hm => ?_
  by_cases hmn : m (ρ n) = 0
  · obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hμ m hm hmn)
    by_cases hc : c = 0
    · simp [hc, H.zero_normal]
    · rw [H.rescale n μ c hc]
  · simp [H.nontangent n m hmn]

variable [DecidableEq Γ] [DirectSum.Decomposition ℒ]

/-- Every component of a transverse element lies in the wall spaces of its degree with
normals annihilating `W`. -/
theorem decompose_mem_of_mem_transverseJointSubmodule {x : L}
    (hx : x ∈ H.transverseJointSubmodule W) (n : Γ) :
    (DirectSum.decompose ℒ x n : L) ∈
      ⨆ (m : Λ →+ ℤ) (_ : ∀ v ∈ W, m v = 0), H.wall n m := by
  let S := ⨆ (m : Λ →+ ℤ) (_ : ∀ v ∈ W, m v = 0), H.wall n m
  rw [H.transverseJointSubmodule_eq_iSup] at hx
  refine Submodule.iSup_induction _ (motive := fun x => (DirectSum.decompose ℒ x n : L) ∈ S) hx
    (fun ⟨⟨n', ⟨m, hm⟩⟩, _⟩ x hx => ?_) (by simp [S])
    (fun x y hx hy => by simpa using S.add_mem hx hy)
  by_cases hn : n' = n
  · subst n'
    rw [DirectSum.decompose_of_mem_same ℒ (H.wall_le_piece n m hx)]
    exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm hx)
  · rw [DirectSum.decompose_of_mem_ne ℒ (H.wall_le_piece n' m hx) hn]
    exact S.zero_mem

end Joint

section Product

variable [AddCommMonoid Γ] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)
  {W : AddSubmonoid Λ} [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing.IsNilpotent L] {l : List (TauCeti.BCHGroup L)}

/-- The logarithm of a product of labels at a joint differs from the sum of the logarithms of
the factors by a transverse element. -/
theorem log_list_prod_sub_sum_mem_transverseJointSubmodule
    (hl : ∀ g ∈ l, g ∈ (H.jointSubalgebra W).bchSubgroupOver) :
    log l.prod - (l.map log).sum ∈ H.transverseJointSubmodule W :=
  (H.jointSubalgebra W).log_list_prod_sub_sum_mem _
    (fun _ hx _ hy => H.lie_mem_transverseJointSubmodule hx hy) hl

variable [DecidableEq Γ] [DirectSum.Decomposition ℒ]

/-- In a degree whose geometric direction lies along the joint, the logarithm of a product of
labels at the joint has the same component as the sum of the logarithms of its factors. In
particular this holds in every degree of zero geometric direction. -/
theorem decompose_log_list_prod_of_mem
    (hl : ∀ g ∈ l, g ∈ (H.jointSubalgebra W).bchSubgroupOver) {n : Γ} (hn : ρ n ∈ W) :
    (DirectSum.decompose ℒ (log l.prod) n : L) = DirectSum.decompose ℒ (l.map log).sum n := by
  have h := H.decompose_eq_zero_of_mem_transverseJointSubmodule
    (H.log_list_prod_sub_sum_mem_transverseJointSubmodule hl) hn
  rwa [DirectSum.decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub, sub_eq_zero] at h

/-- In a degree `n` whose geometric direction is transverse to the joint, the logarithm of a
product of labels at the joint differs from the sum of the logarithms of its factors by an
element of the wall space with normal `μ`, provided the normals annihilating `W` and `ρ n` are
the integer multiples of `μ`. -/
theorem decompose_log_list_prod_sub_mem_wall
    (hl : ∀ g ∈ l, g ∈ (H.jointSubalgebra W).bchSubgroupOver) {n : Γ} {μ : Λ →+ ℤ}
    (hμ : ∀ m : Λ →+ ℤ, (∀ v ∈ W, m v = 0) → m (ρ n) = 0 → m ∈ AddSubgroup.zmultiples μ) :
    (DirectSum.decompose ℒ (log l.prod - (l.map log).sum) n : L) ∈ H.wall n μ :=
  H.iSup_wall_le_wall_of_forall_mem_zmultiples hμ
    (H.decompose_mem_of_mem_transverseJointSubmodule W
      (H.log_list_prod_sub_sum_mem_transverseJointSubmodule hl) n)

end Product

section Completed

variable [AddCommGroup Γ] [DecidableEq Γ] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  {d : TauCeti.PositiveDegrees Γ} [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ) {W : AddSubmonoid Λ}

/-- The finite image of a supported-ray wall Lie algebra with normal annihilating `W` lies in
the joint subalgebra of the truncated wall spaces. -/
theorem truncatedRayLieSubalgebra_le_jointSubalgebra {m : Λ →+ ℤ} (hm : ∀ v ∈ W, m v = 0)
    (w : SupportedRay d) (k : ℕ) :
    H.truncatedRayLieSubalgebra w m k ≤ (H.truncated d k).jointSubalgebra W := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (H.mem_truncatedRayLieSubalgebra w m k x).mp hx
  have hle : (H.raySubmodule w m).map (d.degreeIdeal ℒ k).mkQ.toLinearMap ≤
      ((H.truncated d k).jointSubalgebra W).toSubmodule := by
    rw [raySubmodule_def, Submodule.map_iSup]
    exact iSup_le fun n => (H.truncated_wall d k n m).symm.le.trans
      ((H.truncated d k).wall_le_jointSubalgebra hm)
  exact hle (Submodule.mem_map_of_mem hy)

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- At every finite order, a completed wall label whose normal annihilates `W` lies in the
exponential subgroup of the truncated joint subalgebra. -/
theorem projection_mem_bchSubgroup_jointSubalgebra {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroupOver w m) (hm : ∀ v ∈ W, m v = 0) (k : ℕ) :
    TauCeti.CompletedGroup.projection k g ∈ ((H.truncated d k).jointSubalgebra W).bchSubgroupOver :=
  (LieSubalgebra.bchSubgroup_le_bchSubgroup.mpr
    (H.truncatedRayLieSubalgebra_le_jointSubalgebra hm w k))
    ((LieSubalgebra.mem_bchSubgroupOver _ _).mpr ((H.mem_wallGroup w m g).mp hg k))

end Completed

end TauCeti.DirectedWallSpaces
